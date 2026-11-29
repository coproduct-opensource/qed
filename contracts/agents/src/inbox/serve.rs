//! The inbox's HTTP and iroh boundary (docs/rfcs/qed-outside-buyer-inbox-2026-11-29.md,
//! "The inbox's own boundary"): one [`Handler`], so it mounts on the same adapters as a
//! buyer's desk (`iroh_net::serve_with`, the HTTP adapter).
//!
//! Every request carries a fresh DPoP proof for its own method and URI
//! (`dpop::authenticate`, the desk's verifier: signature, `htm`, `htu`, `iat`
//! within 120 s, `jti` not seen before). The `jti` set is in memory: it, the
//! sessions and the posts are lost on restart, and a restarted inbox holds
//! nothing until each buyer signs in and registers again.
//!
//! **Buyers.** A session is opened by the buyer's wallet signing (EIP-191
//! `personal_sign`) a challenge that names this inbox's origin and the
//! thumbprint of the DPoP key asking for it. The session is that pair, wallet
//! and key: a request with another key has no session, whatever it copies.
//! There is no cookie and no token. A buyer registers a post it already sent
//! from its own wallet; the inbox reads the board's notice of it and holds
//! nothing unless the notice's poster is the session's wallet and the task
//! names this inbox's key. It shows the window and its winner, with the
//! winner's order and review, and the typed data the wallet signs; it takes
//! the buyer's signature and relays the payment header only as
//! [`Inbox::signature`] decides.
//!
//! **Sellers.** `POST /task/<id>/offer` and `GET /task/<id>/offer/<ticket>`, as
//! a desk collecting offers answers them (202 with a ticket, then the
//! signature, or the refusal), so a seller's agent needs no change.
//!
//! The inbox signs nothing, funds nothing, withdraws nothing and refunds
//! nothing: [`Service`] holds no wallet, and no route reaches one.
use super::{Ev, Inbox, Offer, Params, Phase};
use crate::desk::{Posted, Refused};
use crate::message::{Handler, Reply, Request, Via};
use crate::prelude::*;
use crate::support::{policy_from, policy_json};
use nucleus_board_reference::{Notice, PostedTask};
use nucleus_proof_commerce::{
    Hash,
    vault::wire as vault_wire,
    x402::{
        RECEIVE_TYPE, TokenDomain,
        wire::{REQUIRED_HEADER, SIGNATURE_HEADER},
    },
};
use std::collections::{HashMap, HashSet};

#[cfg(test)]
mod tests;

/// How long a sign-in challenge may be answered.
pub const CHALLENGE_SECONDS: u64 = 300;
/// How long a session lasts.
pub const SESSION_SECONDS: u64 = 12 * 3600;

/// Where the inbox reads a post: the board's notice of it.
pub trait Posts: Send {
    /// The board's notice of post `id`, read in block `block`, if there is one.
    fn posted(&self, id: &Hash, block: u64) -> Res<Option<PostedTask>>;
}

impl Posts for crate::board::Board {
    fn posted(&self, id: &Hash, block: u64) -> Res<Option<PostedTask>> {
        Ok(self
            .notices(block, block)?
            .into_iter()
            .find_map(|n| match n {
                Notice::Posted(p) if p.id == *id => Some(*p),
                _ => None,
            }))
    }
}

/// What the inbox is configured with.
pub struct Config {
    pub deployment: vault::Deployment,
    pub token: TokenDomain,
    /// The origin buyers' proofs and challenges name, e.g. `https://qed.coproduct.dev`.
    pub origin: String,
    /// The possession-key binding a post must name (`Task.buyer_key_binding`)
    /// for its orders' context to be this inbox's.
    pub key_binding: Hash,
    /// `W`, seconds.
    pub window: u64,
    /// How long an order must leave to relay `fund` when it is signed.
    pub lead: u64,
    /// What a drafted post names, besides the buyer's terms: the board it
    /// is sent to, the token, the verifier and order program, and this
    /// inbox's node and address (where sellers offer).
    pub board: Address,
    pub asset: Address,
    pub verifier: Address,
    pub program: Hash,
    pub node: Hash,
    pub address: String,
}

/// One registered post.
struct Entry {
    posted: Posted,
    inbox: Inbox,
    /// Each held offer's seller header and key, by ticket.
    held: Vec<(Hash, String, Hash)>,
    /// The payment header relayed, once.
    relayed: Option<String>,
}

/// The inbox service: sessions, posts, and the sellers' offer routes.
pub struct Service {
    config: Config,
    posts_reader: Box<dyn Posts>,
    clock: fn() -> u64,
    seen: HashSet<String>,
    /// Challenge nonce → the key it was issued to and when.
    challenges: HashMap<String, ([u8; 32], u64)>,
    /// Key thumbprint → wallet and expiry.
    sessions: HashMap<[u8; 32], (Address, u64)>,
    posts: HashMap<Hash, Entry>,
}

type Refusal = (u16, String);

fn refuse<T>(status: u16, why: &str) -> Result<T, Refusal> {
    Err((status, why.to_owned()))
}

fn body(request: &Request) -> Result<Value, Refusal> {
    serde_json::from_slice(&request.body).map_err(|_| (400, "the body is not JSON".to_owned()))
}

fn hash_of(text: &str) -> Option<Hash> {
    unhex(text).ok()?.try_into().ok()
}

/// The text the buyer's wallet signs to open a session.
pub fn challenge_text(origin: &str, thumbprint: &[u8; 32], nonce: &str, issued: u64) -> String {
    format!(
        "Sign in to the QED inbox\norigin: {origin}\nkey: {}\nnonce: {nonce}\nissued: {issued}",
        B64URL.encode(thumbprint)
    )
}

/// EIP-191 `personal_sign`: the address `signature` recovers to over `text`.
/// Wallets give v as 27/28 or 0/1; both are read.
pub fn personal_signer(text: &str, signature: &[u8]) -> Option<Address> {
    let mut sig = signature.to_vec();
    if let Some(v) = sig.last_mut()
        && *v < 27
    {
        *v += 27;
    }
    let digest = keccak(
        &[
            format!("\x19Ethereum Signed Message:\n{}", text.len()).as_bytes(),
            text.as_bytes(),
        ]
        .concat(),
    );
    super::recover(&digest, &sig)
}

/// The EIP-712 typed data (`eth_signTypedData_v4`) whose digest is
/// `vault::authorization_digest`: the token's `ReceiveWithAuthorization` of
/// the order's amount to the vault, with the order's digest as nonce.
pub fn typed_data(
    deployment: &vault::Deployment,
    token: &TokenDomain,
    order: &vault::Order,
) -> Res<Value> {
    let a = vault::authorization(deployment, order).map_err(|e| e.to_string())?;
    let (name, fields) = RECEIVE_TYPE
        .split_once('(')
        .ok_or("RECEIVE_TYPE has no fields")?;
    let fields: Vec<Value> = fields
        .trim_end_matches(')')
        .split(',')
        .map(|f| {
            let (ty, field) = f.split_once(' ').unwrap_or((f, ""));
            json!({"name": field, "type": ty})
        })
        .collect();
    Ok(json!({
        "types": {
            "EIP712Domain": [
                {"name": "name", "type": "string"},
                {"name": "version", "type": "string"},
                {"name": "chainId", "type": "uint256"},
                {"name": "verifyingContract", "type": "address"},
            ],
            name: fields,
        },
        "primaryType": name,
        "domain": {
            "name": token.name,
            "version": token.version,
            "chainId": deployment.chain_id,
            "verifyingContract": hex(&order.asset),
        },
        "message": {
            "from": hex(&a.from),
            "to": hex(&a.to),
            "value": U256::from_be_bytes(a.value).to_string(),
            "validAfter": a.valid_after.to_string(),
            "validBefore": a.valid_before.to_string(),
            "nonce": hex(&a.nonce),
        },
    }))
}

fn phase_name(p: Phase) -> &'static str {
    match p {
        Phase::Watching => "watching",
        Phase::Collecting => "collecting",
        Phase::Awaiting => "awaiting",
        Phase::Relayed => "relayed",
        Phase::Expired => "expired",
    }
}

impl Service {
    pub fn new(config: Config, posts_reader: Box<dyn Posts>, clock: fn() -> u64) -> Self {
        Self {
            config,
            posts_reader,
            clock,
            seen: HashSet::new(),
            challenges: HashMap::new(),
            sessions: HashMap::new(),
            posts: HashMap::new(),
        }
    }

    fn wallet(&self, key: &[u8; 32], now: u64) -> Result<Address, Refusal> {
        match self.sessions.get(key) {
            Some((wallet, until)) if now < *until => Ok(*wallet),
            _ => refuse(401, "no session for this key"),
        }
    }

    fn route(&mut self, via: &Via, request: &Request) -> Result<Reply, Refusal> {
        let now = (self.clock)();
        let key = crate::dpop::authenticate(via, request, now, &mut self.seen)?;
        for entry in self.posts.values_mut() {
            entry.inbox.step(Ev::Tick(now));
        }
        let path = request.path.as_str();
        let method = request.method.as_str();
        if let Some(rest) = path.strip_prefix("/task/") {
            return self.seller(method, rest, request, key, now);
        }
        match (method, path) {
            ("POST", "/inbox/challenge") => {
                let nonce = hex(&random32().map_err(|e| (500, e.to_string()))?);
                self.challenges
                    .retain(|_, (_, at)| now < at.saturating_add(CHALLENGE_SECONDS));
                self.challenges.insert(nonce.clone(), (key, now));
                let message = challenge_text(&self.config.origin, &key, &nonce, now);
                Ok(json_reply(
                    200,
                    json!({"nonce": nonce, "message": message, "expires": now + CHALLENGE_SECONDS}),
                ))
            }
            ("POST", "/inbox/session") => {
                let b = body(request)?;
                let nonce = b["nonce"].as_str().unwrap_or_default().to_owned();
                // Single use: taken out whether or not what follows passes.
                let Some((issued_to, issued)) = self.challenges.remove(&nonce) else {
                    return refuse(401, "no such challenge");
                };
                if issued_to != key || now >= issued.saturating_add(CHALLENGE_SECONDS) {
                    return refuse(401, "the challenge was issued to another key, or expired");
                }
                let text = challenge_text(&self.config.origin, &key, &nonce, issued);
                let signature = unhex(b["signature"].as_str().unwrap_or_default())
                    .map_err(|_| (400, "the signature is not hex".to_owned()))?;
                let Some(wallet) = personal_signer(&text, &signature) else {
                    return refuse(401, "the signature recovers to no address");
                };
                let until = now + SESSION_SECONDS;
                self.sessions.insert(key, (wallet, until));
                Ok(json_reply(
                    200,
                    json!({"wallet": hex(&wallet), "expires": until}),
                ))
            }
            ("POST", "/inbox/posts") => {
                let wallet = self.wallet(&key, now)?;
                let b = body(request)?;
                let id = b["id"]
                    .as_str()
                    .and_then(hash_of)
                    .ok_or((400, "id: 32 bytes of hex".to_owned()))?;
                let block = b["block"]
                    .as_u64()
                    .ok_or((400, "block: the block the post is in".to_owned()))?;
                let policy = policy_from(&b["policy"]).map_err(|e| (400, e.to_string()))?;
                if self.posts.contains_key(&id) {
                    return refuse(409, "this post is registered already");
                }
                let notice = self
                    .posts_reader
                    .posted(&id, block)
                    .map_err(|e| (502, format!("the board could not be read: {e}")))?
                    .ok_or((404, "the board has no such post in that block".to_owned()))?;
                if notice.poster != wallet {
                    return refuse(403, "the post's poster is not this session's wallet");
                }
                if notice.vault != self.config.deployment.vault {
                    return refuse(409, "the post names another vault");
                }
                if notice.task.buyer_key_binding != self.config.key_binding {
                    return refuse(409, "the post does not name this inbox's key");
                }
                let fund_by = notice.task.fund_by;
                let posted =
                    Posted::new(id, notice.task, policy).map_err(|why| (409, why.to_owned()))?;
                let params = Params {
                    window: self.config.window,
                    fund_by,
                    lead: self.config.lead,
                };
                let mut inbox = Inbox::new(params, wallet);
                inbox.step(Ev::Tick(now));
                self.posts.insert(
                    id,
                    Entry {
                        posted,
                        inbox,
                        held: Vec::new(),
                        relayed: None,
                    },
                );
                Ok(json_reply(
                    201,
                    json!({"id": hex(&id), "phase": "watching", "fundBy": fund_by}),
                ))
            }
            ("POST", "/inbox/draft") => {
                let wallet = self.wallet(&key, now)?;
                let b = body(request)?;
                self.draft(wallet, &b, now)
            }
            ("GET", p) if p.starts_with("/inbox/posts/") => {
                let wallet = self.wallet(&key, now)?;
                let id =
                    hash_of(&p["/inbox/posts/".len()..]).ok_or((404, "no such post".to_owned()))?;
                self.view(&id, wallet, now)
            }
            ("POST", p) if p.starts_with("/inbox/posts/") && p.ends_with("/signature") => {
                let wallet = self.wallet(&key, now)?;
                let inner = &p["/inbox/posts/".len()..p.len() - "/signature".len()];
                let id = hash_of(inner).ok_or((404, "no such post".to_owned()))?;
                let b = body(request)?;
                self.signature(&id, wallet, &b, now)
            }
            _ => refuse(404, "no such resource"),
        }
    }

    /// The board's `post` call for the buyer's terms, made by the Rust
    /// reference (`nucleus_board_reference::post_call`), so the page encodes
    /// nothing itself: the buyer's wallet sends it from the buyer's address.
    /// The task names this inbox's node, address and key, so sellers offer
    /// here and orders' context is this inbox's. Nothing is held until the
    /// buyer registers the post once it is on the board.
    fn draft(&self, wallet: Address, b: &Value, now: u64) -> Result<Reply, Refusal> {
        let policy = policy_from(&b["policy"]).map_err(|e| (400, e.to_string()))?;
        let blake3 = b["statementBlake3"]
            .as_str()
            .and_then(hash_of)
            .ok_or((400, "statementBlake3: 32 bytes of hex".to_owned()))?;
        let cap = b["cap"]
            .as_str()
            .and_then(|c| U256::from_str_radix(c, 10).ok())
            .filter(|c| !c.is_zero())
            .ok_or((
                400,
                "cap: a positive whole number of the token's units".to_owned(),
            ))?;
        let (fund_by, deliver_by) = (
            b["fundBy"].as_u64().unwrap_or(0),
            b["deliverBy"].as_u64().unwrap_or(0),
        );
        if fund_by <= now + self.config.window + self.config.lead || deliver_by <= fund_by {
            return refuse(
                400,
                "fundBy must leave room for the window and deliverBy must follow it",
            );
        }
        let task = nucleus_board_reference::Task {
            statement_sha256: policy.statement_sha256,
            statement_blake3: blake3,
            policy_hash: policy.hash(),
            asset: self.config.asset,
            maximum_amount: cap.to_be_bytes::<32>(),
            verifier: self.config.verifier,
            program: self.config.program,
            fund_by,
            deliver_by,
            buyer_node: self.config.node,
            buyer_key_binding: self.config.key_binding,
            salt: random32().map_err(|e| (500, e.to_string()))?,
            buyer_address: self.config.address.clone(),
        };
        let id = nucleus_board_reference::id(
            self.config.deployment.chain_id,
            self.config.board,
            wallet,
            &task,
        );
        Ok(json_reply(
            200,
            json!({
                "id": hex(&id),
                "to": hex(&self.config.board),
                "data": hex(&nucleus_board_reference::post_call(&task)),
                "chainId": self.config.deployment.chain_id,
                "salt": hex(&task.salt),
                "policy": policy_json(&policy),
            }),
        ))
    }

    /// The post as its buyer sees it.
    fn view(&self, id: &Hash, wallet: Address, now: u64) -> Result<Reply, Refusal> {
        let entry = self.posts.get(id).ok_or((404, "no such post".to_owned()))?;
        if entry.inbox.poster != wallet {
            return refuse(403, "this post is another wallet's");
        }
        let phase = entry.inbox.phase();
        let mut out = json!({
            "id": hex(id),
            "phase": phase_name(phase),
            "closesAt": entry.inbox.closes_at(),
            "offers": entry.held.len(),
            "fundBy": entry.posted.task().fund_by,
            "policy": policy_json(entry.posted.policy()),
        });
        if let Some(g) = entry.inbox.winner() {
            let winner = self.review(entry, &g.ticket, wallet, now);
            out["winner"] = match winner {
                Ok(offered) => {
                    let o = offered.order();
                    let typed = if phase == Phase::Awaiting {
                        typed_data(&self.config.deployment, &self.config.token, o)
                            .unwrap_or(Value::Null)
                    } else {
                        Value::Null
                    };
                    json!({
                        "ticket": hex(&g.ticket),
                        "seller": hex(&o.seller),
                        "amount": U256::from_be_bytes(o.amount).to_string(),
                        "fundBy": o.fund_by,
                        "deliverBy": o.deliver_by,
                        "verifier": hex(&o.verifier),
                        "program": hex(&o.program),
                        "salt": hex(&o.salt),
                        "review": "passes",
                        "typedData": typed,
                    })
                }
                Err(refused) => json!({
                    "ticket": hex(&g.ticket),
                    "review": refused.to_string(),
                }),
            };
        }
        Ok(json_reply(200, out))
    }

    /// The held offer `ticket` of `entry`, reviewed again now.
    fn review(
        &self,
        entry: &Entry,
        ticket: &Hash,
        wallet: Address,
        now: u64,
    ) -> Result<crate::desk::Offered, Refused> {
        let (_, header, _) = entry
            .held
            .iter()
            .find(|(t, _, _)| t == ticket)
            .ok_or(Refused::Unknown)?;
        entry.posted.review(
            &self.config.deployment,
            &self.config.token,
            wallet,
            header,
            now,
            &[],
        )
    }

    /// The buyer's signature over a held order (the winner, unless `ticket`
    /// names another): the payment header is built around it and relayed
    /// only if [`Inbox::signature`] relays it.
    fn signature(
        &mut self,
        id: &Hash,
        wallet: Address,
        b: &Value,
        now: u64,
    ) -> Result<Reply, Refusal> {
        let entry = self.posts.get(id).ok_or((404, "no such post".to_owned()))?;
        if entry.inbox.poster != wallet {
            return refuse(403, "this post is another wallet's");
        }
        let ticket = match b["ticket"].as_str() {
            Some(t) => hash_of(t).ok_or((400, "ticket: 32 bytes of hex".to_owned()))?,
            None => {
                entry
                    .inbox
                    .winner()
                    .ok_or((409, "the window has not closed with a winner".to_owned()))?
                    .ticket
            }
        };
        let raw = unhex(b["signature"].as_str().unwrap_or_default())
            .map_err(|_| (400, "the signature is not hex".to_owned()))?;
        let signature: [u8; 65] = raw
            .try_into()
            .map_err(|_| (400, "the signature is not 65 bytes".to_owned()))?;
        let offered = self
            .review(entry, &ticket, wallet, now)
            .map_err(|r| (r.status(), r.to_string()))?;
        let header = vault_wire::signature_header(
            &self.config.deployment,
            offered.into_reviewed(),
            &WalletSignature(signature),
        )
        .map_err(|e| (400, e.to_string()))?;
        let (deployment, token) = (&self.config.deployment, &self.config.token);
        let entry = self
            .posts
            .get_mut(id)
            .ok_or((404, "no such post".to_owned()))?;
        match entry.inbox.signature(deployment, token, &header, now) {
            Ok(Some(relayed)) => {
                entry.relayed = Some(relayed);
                Ok(json_reply(
                    200,
                    json!({"relayed": true, "ticket": hex(&ticket)}),
                ))
            }
            Ok(None) => {
                let why = match (entry.inbox.received().last(), entry.inbox.phase()) {
                    (Some(s), _) if s.signer != wallet => "the signature is not this wallet's",
                    (_, Phase::Collecting | Phase::Watching) => "the window has not closed",
                    (_, Phase::Relayed) => "a signature was relayed already",
                    (_, Phase::Expired) => "the order can no longer be funded in time",
                    (_, Phase::Awaiting) => "the signature is not over the window's winner",
                };
                refuse(409, why)
            }
            Err(why) => refuse(400, &why),
        }
    }

    /// The sellers' routes, as a desk collecting offers answers them.
    fn seller(
        &mut self,
        method: &str,
        rest: &str,
        request: &Request,
        seller: Hash,
        now: u64,
    ) -> Result<Reply, Refusal> {
        let unknown = || (404, Refused::Unknown.to_string());
        if let ("POST", Some(id)) = (method, rest.strip_suffix("/offer")) {
            let id = hash_of(id).ok_or_else(unknown)?;
            let header = request
                .headers
                .get(&REQUIRED_HEADER.to_ascii_lowercase())
                .cloned()
                .ok_or((400, "PAYMENT-REQUIRED missing".to_owned()))?;
            let deployment = &self.config.deployment;
            let entry = self.posts.get_mut(&id).ok_or_else(unknown)?;
            let offered = entry
                .posted
                .review(
                    deployment,
                    &self.config.token,
                    entry.inbox.poster,
                    &header,
                    now,
                    &[],
                )
                .map_err(|r| (r.status(), r.to_string()))?;
            let offer = Offer::of_order(deployment, offered.order(), now);
            let ticket = offer.ticket;
            if !entry.held.iter().any(|(t, _, _)| *t == ticket) {
                entry.held.push((ticket, header, seller));
            }
            entry.inbox.step(Ev::Offer(offer));
            return match entry.inbox.closes_at() {
                Some(closes) => Ok(json_reply(
                    202,
                    json!({"ticket": hex(&ticket), "closesAt": closes}),
                )),
                None => refuse(409, &Refused::NotOpen.to_string()),
            };
        }
        if let ("GET", Some((id, ticket))) = (method, rest.split_once("/offer/")) {
            let (Some(id), Some(ticket)) = (hash_of(id), hash_of(ticket)) else {
                return Err(unknown());
            };
            let entry = self.posts.get(&id).ok_or_else(unknown)?;
            // Only the key that made the offer is told anything about it.
            if !entry
                .held
                .iter()
                .any(|(t, _, k)| *t == ticket && *k == seller)
            {
                return Err(unknown());
            }
            let won = entry.inbox.winner().map(|g| g.ticket);
            return match (entry.inbox.phase(), won == Some(ticket)) {
                (Phase::Relayed, true) => Ok(Reply::new(200)
                    .with(SIGNATURE_HEADER, entry.relayed.clone().unwrap_or_default())),
                (Phase::Watching | Phase::Collecting, _) => Ok(json_reply(
                    202,
                    json!({"ticket": hex(&ticket), "closesAt": entry.inbox.closes_at()}),
                )),
                (Phase::Awaiting, true) => Ok(json_reply(
                    202,
                    json!({"ticket": hex(&ticket), "awaiting": "the buyer's signature"}),
                )),
                (Phase::Expired, true) => refuse(410, "the buyer did not sign in time"),
                (_, false) => refuse(409, &Refused::Outbid.to_string()),
            };
        }
        if method == "GET"
            && let Some(id) = hash_of(rest)
            && let Some(entry) = self.posts.get(&id)
        {
            return Ok(json_reply(
                200,
                json!({"policy": policy_json(entry.posted.policy())}),
            ));
        }
        Err(unknown())
    }
}

fn json_reply(status: u16, v: Value) -> Reply {
    Reply::text(status, &v.to_string()).with("content-type", "application/json".into())
}

impl Handler for Service {
    fn handle(&mut self, via: &Via, request: &Request) -> Reply {
        match self.route(via, request) {
            Ok(reply) => reply,
            Err((status, why)) => json_reply(status, json!({"refused": why})),
        }
    }
}
