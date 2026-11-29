//! `market::scan`'s reads, sooner: the same calls, answered from several
//! endpoints with up to three log ranges in flight at once. What `scan`
//! does with the answers is unchanged (proofs/commerce/Parties.lean,
//! `resume_sound`, is about that); this only changes when they arrive.
//!
//! `scan` reads the head (`eth_blockNumber`), then the logs in windows of
//! `range` blocks from its first block to the head. On its first
//! `eth_getLogs`, `Prefetch` fetches every later window of the same filter
//! with `WORKERS` threads and keeps the answers; `scan` then takes them in
//! its own order. A window no endpoint will serve whole is split in five
//! and its parts joined, as `Chain::logs` does in contracts/agents.
use crate::Res;
use crate::ledger;
use serde_json::{Value, json};
use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// At most this many requests in flight.
pub const WORKERS: usize = 3;

/// An endpoint saying it cannot serve the request as asked: the phrases of
/// `says_cannot` in contracts/agents/src/chain.rs, kept in step by hand.
pub fn says_cannot(message: &str) -> bool {
    let message = message.to_ascii_lowercase();
    [
        "personal token",
        "api key",
        "apikey",
        "archive request",
        "free plan",
        "block range",
        "range too large",
        "ranges over",
        "range is over",
        "is limited to a",
        "maximum allowed is",
        "are not supported",
        "is not supported",
        "discontinued",
    ]
    .iter()
    .any(|needle| message.contains(needle))
}

/// One call, to one endpoint: (url, method, params) → result.
pub type Send = dyn Fn(&str, &str, Value) -> Res<Value> + Sync;

pub struct Prefetch<'a> {
    urls: Vec<String>,
    range: u64,
    head: Option<u64>,
    cache: HashMap<(u64, u64), Value>,
    send: &'a Send,
    /// Requests sent, every endpoint and retry counted.
    pub sent: AtomicUsize,
    /// Seconds per unit of `patient`'s waits: 1, or 0 in tests.
    pub pace: u64,
}

fn quantity(v: &Value) -> Res<u64> {
    let s = v.as_str().ok_or("quantity is not a string")?;
    Ok(u64::from_str_radix(s.trim_start_matches("0x"), 16)?)
}

fn window_of(params: &Value) -> Res<(u64, u64)> {
    let f = &params[0];
    Ok((quantity(&f["fromBlock"])?, quantity(&f["toBlock"])?))
}

fn with_window(params: &Value, from: u64, to: u64) -> Value {
    let mut p = params.clone();
    p[0]["fromBlock"] = json!(format!("0x{from:x}"));
    p[0]["toBlock"] = json!(format!("0x{to:x}"));
    p
}

impl<'a> Prefetch<'a> {
    pub fn new(urls: Vec<String>, range: u64, send: &'a Send) -> Prefetch<'a> {
        Prefetch {
            urls,
            range: range.max(1),
            head: None,
            cache: HashMap::new(),
            send,
            sent: AtomicUsize::new(0),
            pace: 1,
        }
    }

    /// The real endpoints: one attempt each (`ledger::rpc_once`), since the
    /// next endpoint is asked rather than waiting out this one's backoff.
    /// When every endpoint fails, `scan`'s own call is retried (`patient`).
    pub fn send_http(url: &str, method: &str, params: Value) -> Res<Value> {
        ledger::rpc_once(url, method, params)
    }

    /// One call, to each endpoint in turn from `first` until one answers.
    fn any(&self, first: usize, method: &str, params: &Value) -> Res<Value> {
        let mut last: Option<Box<dyn std::error::Error>> = None;
        for i in 0..self.urls.len() {
            let url = &self.urls[(first + i) % self.urls.len()];
            self.sent.fetch_add(1, Ordering::Relaxed);
            match (self.send)(url, method, params.clone()) {
                Ok(v) => return Ok(v),
                Err(e) => last = Some(e),
            }
        }
        Err(last.unwrap_or_else(|| "no endpoint".into()))
    }

    /// The logs of one window: from any endpoint, or, when every endpoint
    /// says it cannot serve it whole, from its five parts.
    fn logs(&self, first: usize, params: &Value, from: u64, to: u64) -> Res<Value> {
        match self.any(first, "eth_getLogs", &with_window(params, from, to)) {
            Ok(v) => Ok(v),
            Err(e) if says_cannot(&e.to_string()) && to > from => {
                let span = to - from + 1;
                let step = span.div_ceil(5);
                let mut all = Vec::new();
                let mut start = from;
                while start <= to {
                    let end = to.min(start + step - 1);
                    let part = self.logs(first, params, start, end)?;
                    all.extend(part.as_array().cloned().unwrap_or_default());
                    start = end + 1;
                }
                Ok(Value::Array(all))
            }
            Err(e) => Err(e),
        }
    }

    /// Fetch every window of `params`' filter from `from` to the head, on
    /// `WORKERS` threads. A window that fails is left for `scan`'s own
    /// call, which reports the error.
    fn prefetch(&mut self, params: &Value, from: u64, head: u64) {
        let mut windows = Vec::new();
        let mut start = from;
        while start <= head {
            let end = head.min(start + self.range - 1);
            windows.push((start, end));
            start = end + 1;
        }
        let next = AtomicUsize::new(0);
        let got: Mutex<HashMap<(u64, u64), Value>> = Mutex::new(HashMap::new());
        let this: &Prefetch<'_> = self;
        std::thread::scope(|s| {
            for _ in 0..WORKERS.min(windows.len()) {
                s.spawn(|| {
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(&(a, b)) = windows.get(i) else { break };
                        if let Ok(v) = this.logs(i, params, a, b)
                            && let Ok(mut g) = got.lock()
                        {
                            g.insert((a, b), v);
                        }
                    }
                });
            }
        });
        if let Ok(g) = got.into_inner() {
            self.cache.extend(g);
        }
    }

    /// `market::Rpc`.
    pub fn call(&mut self, method: &str, params: Value) -> Res<Value> {
        match method {
            "eth_blockNumber" => {
                let v = self.any(0, method, &params)?;
                self.head = Some(quantity(&v)?);
                Ok(v)
            }
            "eth_getLogs" => {
                let (from, to) = window_of(&params)?;
                if let Some(v) = self.cache.remove(&(from, to)) {
                    return Ok(v);
                }
                if let Some(head) = self.head
                    && self.cache.is_empty()
                    && from <= head
                {
                    self.prefetch(&params, from, head);
                    if let Some(v) = self.cache.remove(&(from, to)) {
                        return Ok(v);
                    }
                }
                self.patient(|p| p.logs(0, &params, from, to))
            }
            _ => self.patient(|p| p.any(0, method, &params)),
        }
    }

    /// `scan`'s own call, when no prefetched answer serves it: asked of every
    /// endpoint once, then again after 5, 15 and 45 seconds while the
    /// failure is not a refusal (`says_cannot`, a JSON-RPC error that is not
    /// a rate limit).
    fn patient(&self, mut f: impl FnMut(&Self) -> Res<Value>) -> Res<Value> {
        let mut last = None;
        for wait in [0u64, 5, 15, 45] {
            if wait > 0 {
                std::thread::sleep(std::time::Duration::from_secs(wait * self.pace));
            }
            match f(self) {
                Ok(v) => return Ok(v),
                Err(e) if says_cannot(&e.to_string()) => return Err(e),
                Err(e) => last = Some(e),
            }
        }
        Err(last.unwrap_or_else(|| "no endpoint".into()))
    }
}
