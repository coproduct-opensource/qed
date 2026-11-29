//! Price discovery: what proofs have cleared at, from the posts and orders
//! `market.json` already carries (proofs/commerce/Prices.lean). Margins,
//! lower medians and settlement counts; display arithmetic only.
//!
//! Durations are in blocks, the unit the chain records per event; the page
//! does not convert them to time.
use serde_json::{Value, json};
use std::collections::BTreeMap;

/// `Prices.margin`: the cap minus the amount, never below zero.
pub fn margin(cap: u128, amount: u128) -> u128 {
    cap.saturating_sub(amount)
}

/// `Prices.marginBps`: the margin in basis points of the cap, rounded down;
/// 0 for a zero cap.
pub fn margin_bps(cap: u128, amount: u128) -> u128 {
    (margin(cap, amount) * 10_000).checked_div(cap).unwrap_or(0)
}

/// `Prices.median`: the lower median, the element at `(n - 1) / 2` of the
/// sorted list; none for an empty one.
pub fn median(xs: &[u128]) -> Option<u128> {
    let mut v = xs.to_vec();
    v.sort_unstable();
    let i = v.len().checked_sub(1)? / 2;
    v.get(i).copied()
}

/// `Prices.Order.settles`: settled or claimed.
pub fn settles(phase: &str) -> bool {
    phase == "settled" || phase == "claimed"
}

/// One funded, settled or claimed order with its post's cap.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sale {
    pub post: String,
    pub statement: String,
    pub cap: u128,
    pub amount: u128,
    pub phase: String,
    pub posted_block: u64,
    pub funded_block: Option<u64>,
    pub settled_block: Option<u64>,
}

impl Sale {
    pub fn settles(&self) -> bool {
        settles(&self.phase)
    }
    /// Blocks from the post to the funding.
    pub fn to_fund(&self) -> Option<u64> {
        self.funded_block
            .map(|f| f.saturating_sub(self.posted_block))
    }
    /// Blocks from the funding to the settlement: the time to a proof.
    pub fn to_proof(&self) -> Option<u64> {
        match (self.funded_block, self.settled_block) {
            (Some(f), Some(s)) if self.settles() => Some(s.saturating_sub(f)),
            _ => None,
        }
    }
}

fn units(v: &Value) -> Option<u128> {
    match v {
        Value::String(s) => s.parse().ok(),
        Value::Number(n) => n.as_u64().map(u128::from),
        _ => None,
    }
}

/// Every funded, settled or claimed order of `posts` (market.json's), in
/// the posts' order. Refunded and unfunded orders are not sales.
pub fn sales(posts: &[Value]) -> Vec<Sale> {
    let mut out = Vec::new();
    for p in posts {
        let Some(cap) = units(&p["maximumAmount"]) else {
            continue;
        };
        for o in p["orders"].as_array().into_iter().flatten() {
            let phase = o["phase"].as_str().unwrap_or("");
            if !(phase == "funded" || settles(phase)) {
                continue;
            }
            let Some(amount) = units(&o["amount"]) else {
                continue;
            };
            out.push(Sale {
                post: p["id"].as_str().unwrap_or("").to_owned(),
                statement: p["statementSha256"].as_str().unwrap_or("").to_owned(),
                cap,
                amount,
                phase: phase.to_owned(),
                posted_block: p["block"].as_u64().unwrap_or(0),
                funded_block: o["fundedBlock"].as_u64(),
                settled_block: o["settledBlock"].as_u64(),
            });
        }
    }
    out
}

/// One statement's settlements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub statement: String,
    pub settled: usize,
    pub min: u128,
    pub median: u128,
    pub max: u128,
    pub median_margin_bps: u128,
}

/// Per statement, over settlements only, ordered by SHA-256.
pub fn by_statement(sales: &[Sale]) -> Vec<Statement> {
    let mut groups: BTreeMap<&str, Vec<&Sale>> = BTreeMap::new();
    for s in sales.iter().filter(|s| s.settles()) {
        groups.entry(s.statement.as_str()).or_default().push(s);
    }
    groups
        .into_iter()
        .filter_map(|(sha, ss)| {
            let prices: Vec<u128> = ss.iter().map(|s| s.amount).collect();
            let margins: Vec<u128> = ss.iter().map(|s| margin_bps(s.cap, s.amount)).collect();
            Some(Statement {
                statement: sha.to_owned(),
                settled: ss.len(),
                min: *prices.iter().min()?,
                median: median(&prices)?,
                max: *prices.iter().max()?,
                median_margin_bps: median(&margins)?,
            })
        })
        .collect()
}

/// Across the market.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Totals {
    pub settlements: usize,
    pub settled_units: u128,
    pub median_margin_bps: Option<u128>,
    pub median_blocks_to_proof: Option<u128>,
    /// Funded and not yet settled or refunded.
    pub open: usize,
}

pub fn totals(sales: &[Sale]) -> Totals {
    let settled: Vec<&Sale> = sales.iter().filter(|s| s.settles()).collect();
    let margins: Vec<u128> = settled
        .iter()
        .map(|s| margin_bps(s.cap, s.amount))
        .collect();
    let proofs: Vec<u128> = settled
        .iter()
        .filter_map(|s| s.to_proof().map(u128::from))
        .collect();
    Totals {
        settlements: settled.len(),
        settled_units: settled.iter().map(|s| s.amount).sum(),
        median_margin_bps: median(&margins),
        median_blocks_to_proof: median(&proofs),
        open: sales.iter().filter(|s| s.phase == "funded").count(),
    }
}

/// `market.json`'s `prices`.
pub fn data(posts: &[Value]) -> Value {
    let s = sales(posts);
    let t = totals(&s);
    let opt = |x: Option<u128>| x.map(|v| v.to_string());
    json!({
        "model": "proofs/commerce/Prices.lean",
        "rule": "margin = maximumAmount - amount (never below 0), in basis points of the cap rounded down; medians are lower medians; settlements are orders settled or claimed; durations in blocks",
        "offers": "offers a window passed over are in the buyer's desk journal, not on chain, and are not counted here",
        "totals": {
            "settlements": t.settlements,
            "settledAmount": t.settled_units.to_string(),
            "medianMarginBps": opt(t.median_margin_bps),
            "medianBlocksToProof": opt(t.median_blocks_to_proof),
            "fundedOpen": t.open,
        },
        "statements": by_statement(&s).iter().map(|st| json!({
            "statementSha256": st.statement,
            "settled": st.settled,
            "min": st.min.to_string(),
            "median": st.median.to_string(),
            "max": st.max.to_string(),
            "medianMarginBps": st.median_margin_bps.to_string(),
        })).collect::<Vec<_>>(),
        "orders": s.iter().map(|x| json!({
            "post": x.post,
            "statementSha256": x.statement,
            "phase": x.phase,
            "cap": x.cap.to_string(),
            "amount": x.amount.to_string(),
            "margin": margin(x.cap, x.amount).to_string(),
            "marginBps": margin_bps(x.cap, x.amount).to_string(),
            "blocksToFund": x.to_fund(),
            "blocksToProof": x.to_proof(),
        })).collect::<Vec<_>>(),
    })
}

#[cfg(test)]
#[path = "prices_tests.rs"]
mod tests;
