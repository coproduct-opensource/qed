//! The buyer's side of a posted task, as states and the only moves between
//! them, and the desk that answers sellers.
//!
//! ```text
//! Posted ──a seller's offer passes review──▶ Offered ──sign once──▶ Signed(seller)
//!   │                                                                 │
//!   └─ withdrawn by the buyer ─▶ Withdrawn        vault shows settled ├─▶ Settled
//!                                    delivery deadline passed, funded ├─▶ Refundable
//!                                 funding deadline passed, not funded └─▶ Lapsed
//! ```
//!
//! Rules carried by types:
//!
//! - **Nothing is signed for an offer that was not reviewed against this
//!   post.** `Posted::sign` takes an `Offered`, and only `Posted::review`
//!   makes one, for that post's ID.
//! - **A post is signed for once.** `Posted::sign` takes the post by value;
//!   the desk replaces the state before signing, so a second offer finds no
//!   open post.
//! - **Which offer wins.** Without a window, the first that passes review
//!   (owner decision 6). With `collect_offers(W)` (`NUCLEUS_OFFER_WINDOW`),
//!   offers are held for `W` seconds after the first, or until the funding
//!   deadline if sooner; at the close each is reviewed again and the least
//!   amount is signed for, the earliest of equals, and the others refused
//!   as outbid (proofs/commerce/Window.lean; decision 6 superseded,
//!   docs/rfcs/qed-proof-carrying-savings-2026-11-28.md).
//!
//! What the desk does not decide: whether the seller funds, proves or
//! settles (the chain shows that), and whether the delivered artifact is
//! acceptable (the buyer runs the checker itself).
//!
//! A known cost of signing for the first passing offer: the authorization is
//! then in a stranger's hands. Anyone may relay `fund` with it, and if no
//! proof follows, the deposit is the buyer's again only after the delivery
//! deadline the buyer agreed to.
//!
//!   GET  /task/<id>           -> 200 {"policy": ...}
//!   POST /task/<id>/offer     PAYMENT-REQUIRED -> 200 PAYMENT-SIGNATURE | refusal
//!                             (in a window: 202 {"ticket", "closesAt"} | refusal)
//!   GET  /task/<id>/offer/<ticket>  -> 202 while open | 200 PAYMENT-SIGNATURE | refusal
//!
//!   GET  /deliveries          -> 200 the signed summary of delivery attempts
//!
//! Every request carries a fresh DPoP proof from the seller, bound to the
//! seller's node as iroh authenticated it.
//!
//! Every offer and review is a delivery attempt. A desk given a `Recorder`
//! reports each one, with its outcome and typed reason, before it answers
//! (`contracts/deliveries`; docs/rfcs/qed-deliveries-2026-11-14.md).
use crate::board::{self, Task};
use crate::message::{Handler, Reply, Request, Via};
use crate::prelude::*;
use crate::support::policy_json;
use nucleus_proof_commerce::{
    Hash,
    vault::wire::{self as vault_wire, OfferError, ReviewedOffer},
    x402::wire::{REQUIRED_HEADER, SIGNATURE_HEADER},
};
/// How the desk answered a delivery attempt (`qed_deliveries::Outcome`).
pub use qed_deliveries::{Outcome as Answer, Reason, Route};
use std::collections::{HashMap, HashSet};

/// A funding deadline must leave the seller at least this long to relay.
const MINIMUM_FUNDING_LEAD: u64 = 60;

/// Why an offer was not signed for.
#[derive(Debug, PartialEq, Eq)]
pub enum Refused {
    /// No task with this ID was posted from this desk.
    Unknown,
    /// The task was posted but is no longer open: signed for, withdrawn or over.
    NotOpen,
    /// The offer fails the review every vault offer gets: wrong buyer, token,
    /// policy or context; a judge the post did not name; over the cap; a
    /// delivery deadline later than posted; not admissible to the vault.
    Offer(OfferError),
    /// The order's funding deadline is later than the one posted.
    LateFunding,
    /// The offer passed review and its signature could not be recorded
    /// first, so none was released; the post is closed.
    NotRecorded,
    /// The offer was held in the window and another was signed for at the
    /// close: a lower amount, or an equal one that arrived first.
    Outbid,
    /// The offer's referral is malformed or does not open its order's salt
    /// (`referral::split`, `referral::opens`).
    BadReferral,
    /// The seller's address or key took a funded order and did not deliver,
    /// within the strike window (proofs/commerce/Strikes.lean). Refused
    /// until `until`, in unix seconds.
    Struck { until: u64 },
}
impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unknown => write!(f, "no such task"),
            Self::NotOpen => write!(f, "this task is no longer open"),
            Self::Offer(error) => write!(f, "offer refused: {error}"),
            Self::LateFunding => write!(f, "funding deadline is later than posted"),
            Self::NotRecorded => write!(
                f,
                "this task is no longer open: the authorization could not be recorded, so none was signed"
            ),
            Self::Outbid => write!(
                f,
                "another offer was signed for at the window's close: a lower amount, or an equal one that arrived first"
            ),
            Self::BadReferral => write!(f, "the offer's referral does not open its order's salt"),
            Self::Struck { until } => write!(
                f,
                "this seller's address or key took a funded order and did not deliver it; its offers are refused until {until} (unix seconds)"
            ),
        }
    }
}
impl Refused {
    /// The record's reason for this refusal. Exhaustive: a new refusal does
    /// not compile until it has one (ADR 0007 E-1).
    pub fn reason(&self) -> Reason {
        match self {
            Self::Unknown => Reason::UnknownTask,
            Self::NotOpen => Reason::NotOpen,
            Self::LateFunding => Reason::Deadline,
            Self::NotRecorded => Reason::NotRecorded,
            Self::Outbid => Reason::Outbid,
            Self::BadReferral => Reason::BadReferral,
            Self::Struck { .. } => Reason::Struck,
            Self::Offer(error) => match error {
                OfferError::Wire(_) | OfferError::NoSingleOffer => Reason::Malformed,
                OfferError::Vault(_) => Reason::Inadmissible,
                OfferError::NotMyOrder => Reason::TermsMismatch,
                OfferError::UntrustedJudge => Reason::UntrustedJudge,
                OfferError::OverBudget => Reason::OverLimit,
                OfferError::Deadline => Reason::Deadline,
                OfferError::UnsupportedBase => Reason::UnsupportedBase,
            },
        }
    }
    fn status(&self) -> u16 {
        match self {
            Self::Unknown => 404,
            Self::NotOpen | Self::NotRecorded | Self::Outbid => 409,
            Self::Offer(_) | Self::LateFunding | Self::BadReferral => 422,
            Self::Struck { .. } => 403,
        }
    }
}

/// One delivery attempt as the desk saw it, for a `Recorder`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Seen {
    pub at: u64,
    pub route: Route,
    /// The task the path named, when it is a well-formed ID.
    pub task: Option<Hash>,
    pub outcome: Answer,
    /// The thumbprint of the key the seller proved possession of.
    pub seller_key: Option<Hash>,
    /// The seller address the offer named, when one could be read. The
    /// recorder classifies it and does not keep it.
    pub named_seller: Option<Address>,
}

/// Where a desk reports delivery attempts, and what it serves at
/// `GET /deliveries`.
pub trait Recorder: Send {
    fn record(&mut self, seen: &Seen);
    /// Publish who authored the lemmas a settled order reused, in the
    /// signed record. A recorder that keeps no record ignores it.
    fn attribute(&mut self, _attribution: &qed_deliveries::Attribution) {}
    /// The current signed summary, or why there is none.
    fn signed_summary(&self) -> Result<String, String>;
}

/// The seller address a `PAYMENT-REQUIRED` header names, if it can be read.
/// Read for classification only; nothing here trusts it.
pub fn named_seller(header: &str) -> Option<Address> {
    let bytes = B64.decode(header.trim()).ok()?;
    let required: vault_wire::PaymentRequired = serde_json::from_slice(&bytes).ok()?;
    let mut offers = required
        .accepts
        .iter()
        .filter(|offer| offer.scheme == vault_wire::SCHEME);
    let (Some(offer), None) = (offers.next(), offers.next()) else {
        return None;
    };
    unhex(&offer.extra.order.seller).ok()?.try_into().ok()
}

fn task_of(id: &str) -> Option<Hash> {
    if id.len() != 66 || !id.starts_with("0x") {
        return None;
    }
    unhex(id).ok()?.try_into().ok()
}

/// A task this buyer posted and has not signed for.
#[derive(Clone, Debug)]
pub struct Posted {
    id: Hash,
    task: Task,
    policy: Policy,
}
impl Posted {
    /// `policy` must be the one the task's hash commits to, pinning the
    /// task's statement.
    pub fn new(id: Hash, task: Task, policy: Policy) -> Result<Self, &'static str> {
        if policy.hash() != task.policy_hash || policy.statement_sha256 != task.statement_sha256 {
            return Err("the policy is not the one the task commits to");
        }
        Ok(Self { id, task, policy })
    }
    pub fn id(&self) -> Hash {
        self.id
    }
    pub fn task(&self) -> &Task {
        &self.task
    }
    pub fn policy(&self) -> &Policy {
        &self.policy
    }
    /// Review a seller's x402 offer against this post. Everything the post
    /// said is enforced here, before anything is signed.
    /// `bases` are the base libraries this buyer accepts an order naming,
    /// with the registry entry it priced each from; an order naming any other
    /// base is refused.
    pub fn review(
        &self,
        deployment: &vault::Deployment,
        domain: &x402::TokenDomain,
        wallet: Address,
        header: &str,
        now: u64,
        bases: &[(Hash, vault::Entry)],
    ) -> Result<Offered, Refused> {
        let intent = vault_wire::Intent {
            wallet,
            asset: self.task.asset,
            policy_hash: self.task.policy_hash,
            context: board::context(self.id, self.task.buyer_key_binding),
            maximum_amount: self.task.maximum_amount,
            verifiers: vec![self.task.verifier],
            programs: vec![self.task.program],
            fund_no_earlier_than: now + MINIMUM_FUNDING_LEAD,
            deliver_no_later_than: self.task.deliver_by,
            bases: bases.to_vec(),
        };
        // The referral is taken out first, so the vault's review and the
        // payment are those of the plain requirements; then it must open
        // the reviewed order's salt.
        let (header, referral) =
            crate::referral::split(header).map_err(|_| Refused::BadReferral)?;
        let reviewed = vault_wire::review_offer(deployment, domain, &header, &intent, now)
            .map_err(Refused::Offer)?;
        if let Some(r) = &referral {
            crate::referral::opens(r, reviewed.order()).map_err(|_| Refused::BadReferral)?;
        }
        if reviewed.order().fund_by > self.task.fund_by {
            return Err(Refused::LateFunding);
        }
        Ok(Offered {
            id: self.id,
            reviewed,
            referral,
        })
    }
    /// Sign the token authorization for a reviewed offer. Consumes the post.
    /// An `Offered` made for another post is refused and the post comes back.
    pub fn sign(
        self,
        offered: Offered,
        deployment: &vault::Deployment,
        wallet: &SigningKey,
    ) -> Result<Signed, Box<Posted>> {
        if offered.id != self.id {
            return Err(Box::new(self));
        }
        let order = offered.reviewed.order().clone();
        let referral = offered.referral;
        let signature = crate::sign(wallet, offered.reviewed.signing_digest());
        match vault_wire::signature_header(deployment, offered.reviewed, &signature) {
            Ok(payment) => Ok(Signed {
                id: self.id,
                digest: vault::digest(deployment, &order),
                order,
                payment,
                policy: self.policy,
                referral,
                seller_key: None,
            }),
            Err(_) => Err(Box::new(self)),
        }
    }
}

/// An offer that passed review for one post. Private fields: the only way to
/// get one is `Posted::review`.
#[derive(Debug)]
pub struct Offered {
    id: Hash,
    reviewed: ReviewedOffer,
    referral: Option<(Address, Hash)>,
}
impl Offered {
    pub fn order(&self) -> &vault::Order {
        self.reviewed.order()
    }
}

/// A post the buyer has signed one authorization for.
#[derive(Clone, Debug)]
pub struct Signed {
    pub id: Hash,
    pub order: vault::Order,
    /// The order's digest under the vault: what the chain is asked about.
    pub digest: Hash,
    /// The x402 `PAYMENT-SIGNATURE` value given to the seller.
    pub payment: String,
    pub policy: Policy,
    /// The referrer the order's salt commits to and the nonce that opens
    /// it, checked at review (`referral::referral_salt`); `None`:
    /// unreferred.
    pub referral: Option<(Address, Hash)>,
    /// The key the offer came from, as its DPoP proof bound it; journaled
    /// with the order so that a refund strikes it (proofs/commerce/Strikes.lean).
    pub seller_key: Option<Hash>,
}

/// How a signed order ended, as the buyer read it from the chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Settled,
    /// Funded and past the delivery deadline: `refund` is open to anyone.
    Refundable,
    /// The funding deadline passed with no deposit: the authorization is dead.
    Lapsed,
}

#[derive(Debug)]
pub enum State {
    Posted(Box<Posted>),
    Signed(Box<Signed>),
    Over(Outcome),
    Withdrawn,
}

/// The buyer's posts and the key that signs for them. In memory: a restart
/// forgets them, and the replay set with them.
pub struct Desk {
    deployment: vault::Deployment,
    domain: x402::TokenDomain,
    wallet: SigningKey,
    tasks: HashMap<String, State>,
    seen: HashSet<String>,
    clock: fn() -> u64,
    /// Called with a signed order before its authorization is returned to
    /// the seller. If it fails, nothing is returned and the post is closed.
    on_sign: Option<Record>,
    /// Base libraries an order may name, each with the registry entry it was
    /// priced from (the deployment file's `bases`). Empty: no base accepted.
    bases: Vec<(Hash, vault::Entry)>,
    /// Told of every delivery attempt; serves `GET /deliveries`.
    recorder: Option<Box<dyn Recorder>>,
    /// `W`, in seconds, when offers are collected in a window
    /// (`collect_offers`); `None`: the first offer that passes review is
    /// signed for at once.
    window: Option<u64>,
    /// Each post's open window, by task ID.
    windows: HashMap<String, Window>,
    /// What each held offer got at its window's close, by task ID and
    /// ticket, with the key of the seller that made it.
    answers: HashMap<(String, Hash), (Hash, Answered)>,
    /// The strike rule and where the strikes are read from (the journals);
    /// `None`: no seller is refused for strikes.
    strikes: Option<Strikes>,
}

/// What `check_strikes` installs.
type StrikeSource = Box<dyn Fn() -> Vec<crate::strikes::Strike> + Send>;
struct Strikes {
    rule: crate::strikes::Rule,
    source: StrikeSource,
}

/// One offer held in a window (`Window.Offer`).
#[derive(Debug)]
struct Held {
    /// The offered order's digest: the seller fetches its answer by it.
    ticket: Hash,
    amount: Hash,
    header: String,
    seller_key: Hash,
    named_seller: Option<Address>,
}

/// How a held offer ended at the close.
#[derive(Clone, Debug)]
enum Answered {
    Signed(String),
    Refused(u16, String),
}

/// A post's open offer window (`Window.St`), from its first offer that
/// passed review. Held offers are in arrival order. A window is removed at
/// its close; what each held offer got is kept in `Desk::answers`.
#[derive(Debug)]
struct Window {
    first: u64,
    held: Vec<Held>,
}

/// `Window.closeAt`: `W` after the first offer, or the post's funding
/// deadline if that is sooner.
pub fn close_at(first: u64, window: u64, fund_by: u64) -> u64 {
    first.saturating_add(window).min(fund_by)
}

/// `Window.pick`: the index of the least amount, the earliest of equals.
/// Amounts are big-endian words of equal length, so byte order is numeric
/// order.
pub fn pick(amounts: &[Hash]) -> Option<usize> {
    let mut best: Option<usize> = None;
    for (i, a) in amounts.iter().enumerate() {
        match best {
            Some(b) if amounts.get(b).is_some_and(|x| x <= a) => {}
            _ => best = Some(i),
        }
    }
    best
}

/// What a seller's offer got from a desk collecting offers in a window.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ticket {
    pub ticket: Hash,
    pub closes_at: u64,
}

/// The environment variable a buyer's desk reads for `W`, in seconds.
/// Unset: the first offer that passes review is signed for at once.
pub const WINDOW_VARIABLE: &str = "NUCLEUS_OFFER_WINDOW";

/// What `NUCLEUS_OFFER_WINDOW` says: a whole number of seconds, or unset.
pub fn window_from_environment() -> Res<Option<u64>> {
    match std::env::var(WINDOW_VARIABLE) {
        Ok(text) => Ok(Some(text.trim().parse().map_err(|_| {
            format!("{WINDOW_VARIABLE}: a whole number of seconds expected, not {text:?}")
        })?)),
        Err(std::env::VarError::NotPresent) => Ok(None),
        Err(error) => Err(error.into()),
    }
}

/// What a desk calls before releasing a signature: somewhere durable to
/// write the order first.
pub type Record = Box<dyn FnMut(&Signed) -> Result<(), String> + Send>;

fn system_clock() -> u64 {
    crate::world::wall_clock().unwrap_or(0)
}

impl Desk {
    pub fn new(
        deployment: vault::Deployment,
        domain: x402::TokenDomain,
        wallet: SigningKey,
    ) -> Self {
        Self {
            deployment,
            domain,
            wallet,
            tasks: HashMap::new(),
            seen: HashSet::new(),
            clock: system_clock,
            on_sign: None,
            bases: Vec::new(),
            recorder: None,
            window: None,
            windows: HashMap::new(),
            answers: HashMap::new(),
            strikes: None,
        }
    }
    /// Refuse, at review, an offer whose seller address or key has `rule`'s
    /// strikes in the strikes `source` reads (proofs/commerce/Strikes.lean),
    /// before a window holds it.
    pub fn check_strikes(&mut self, rule: crate::strikes::Rule, source: StrikeSource) {
        self.strikes = Some(Strikes { rule, source });
    }
    /// `Strikes.refused`, as a refusal.
    fn struck(&self, seller: &Address, key: Option<&Hash>, now: u64) -> Result<(), Refused> {
        let Some(s) = self.strikes.as_ref() else {
            return Ok(());
        };
        match crate::strikes::refused(&s.rule, &(s.source)(), seller, key, now) {
            Some(until) => Err(Refused::Struck { until }),
            None => Ok(()),
        }
    }
    /// Collect offers for `seconds` after a post's first offer that passes
    /// review (or until its funding deadline, if sooner), then sign for the
    /// least (proofs/commerce/Window.lean). An offer is answered
    /// `202 {"ticket", "closesAt"}`, and the seller fetches the outcome at
    /// `GET /task/<id>/offer/<ticket>`.
    pub fn collect_offers(&mut self, seconds: u64) {
        self.window = Some(seconds);
    }
    /// Read the clock with `clock` (tests).
    pub fn set_clock(&mut self, clock: fn() -> u64) {
        self.clock = clock;
    }
    /// Close every window that is due at the desk's clock.
    pub fn tick(&mut self) {
        let now = (self.clock)();
        self.close_due(now);
    }
    /// Report every delivery attempt to `recorder` before it is answered,
    /// and serve its signed summary at `GET /deliveries`.
    pub fn record_attempts(&mut self, recorder: Box<dyn Recorder>) {
        self.recorder = Some(recorder);
    }
    /// Accept orders naming these base libraries, priced from these registry
    /// entries. Without this a desk refuses any order that names a base.
    pub fn accept_bases(&mut self, bases: Vec<(Hash, vault::Entry)>) {
        self.bases = bases;
    }
    /// Record every signed order with `record` before its authorization
    /// leaves this desk.
    pub fn record_signatures(&mut self, record: Record) {
        self.on_sign = Some(record);
    }
    /// Put a posted task on the desk.
    pub fn open(&mut self, posted: Posted) {
        self.tasks
            .insert(hex(&posted.id), State::Posted(Box::new(posted)));
    }
    /// The order this desk signed for a task, if it has.
    pub fn signed(&self, id: &Hash) -> Option<Signed> {
        match self.tasks.get(&hex(id)) {
            Some(State::Signed(signed)) => Some((**signed).clone()),
            _ => None,
        }
    }
    /// Whether the task is still open to offers.
    pub fn open_for_offers(&self, id: &Hash) -> bool {
        matches!(self.tasks.get(&hex(id)), Some(State::Posted(_)))
    }
    /// The buyer withdrew the task. Only an open post moves.
    pub fn withdraw(&mut self, id: &Hash) -> bool {
        match self.tasks.get_mut(&hex(id)) {
            Some(state @ State::Posted(_)) => {
                *state = State::Withdrawn;
                true
            }
            _ => false,
        }
    }
    /// The chain showed how a signed order ended. Only a signed post moves.
    pub fn finish(&mut self, id: &Hash, outcome: Outcome) {
        if let Some(state @ State::Signed(_)) = self.tasks.get_mut(&hex(id)) {
            *state = State::Over(outcome);
        }
    }

    /// Review a seller's offer exactly as `offer` would, and stop there:
    /// nothing is signed and the post stays open. Returns the digest of the
    /// order that would have been signed for.
    pub fn review_only(
        &self,
        id: &str,
        header: &str,
        now: u64,
        seller_key: Option<Hash>,
    ) -> Result<Hash, Refused> {
        let Some(state) = self.tasks.get(id) else {
            return Err(Refused::Unknown);
        };
        let State::Posted(posted) = state else {
            return Err(Refused::NotOpen);
        };
        let offered = posted.review(
            &self.deployment,
            &self.domain,
            address_of(&self.wallet),
            header,
            now,
            &self.bases,
        )?;
        self.struck(&offered.order().seller, seller_key.as_ref(), now)?;
        Ok(vault::digest(&self.deployment, offered.order()))
    }

    /// A seller's offer for a task: review it, and sign for the first that
    /// passes. Returns the `PAYMENT-SIGNATURE` value.
    pub fn offer(
        &mut self,
        id: &str,
        header: &str,
        now: u64,
        seller_key: Option<Hash>,
    ) -> Result<String, Refused> {
        let Some(state) = self.tasks.get(id) else {
            return Err(Refused::Unknown);
        };
        let State::Posted(posted) = state else {
            return Err(Refused::NotOpen);
        };
        let offered = posted.review(
            &self.deployment,
            &self.domain,
            address_of(&self.wallet),
            header,
            now,
            &self.bases,
        )?;
        self.struck(&offered.order().seller, seller_key.as_ref(), now)?;
        self.release(id, offered, seller_key)
    }

    /// Sign for a reviewed offer and record it, with the key it came from,
    /// before returning the `PAYMENT-SIGNATURE` value.
    fn release(
        &mut self,
        id: &str,
        offered: Offered,
        seller_key: Option<Hash>,
    ) -> Result<String, Refused> {
        let Some(state) = self.tasks.get_mut(id) else {
            return Err(Refused::Unknown);
        };
        if !matches!(state, State::Posted(_)) {
            return Err(Refused::NotOpen);
        }
        // The post leaves the table before it is signed for, so nothing can
        // sign for it twice.
        let State::Posted(posted) = std::mem::replace(state, State::Withdrawn) else {
            return Err(Refused::NotOpen);
        };
        match posted.sign(offered, &self.deployment, &self.wallet) {
            Ok(mut signed) => {
                signed.seller_key = seller_key;
                // Durable before released: an authorization nobody recorded
                // is one no budget can account for. On failure the post stays
                // closed and the signature is dropped here.
                if let Some(record) = self.on_sign.as_mut()
                    && let Err(why) = record(&signed)
                {
                    println!("buyer: not releasing a signature that could not be recorded: {why}");
                    return Err(Refused::NotRecorded);
                }
                let payment = signed.payment.clone();
                *state = State::Signed(Box::new(signed));
                Ok(payment)
            }
            Err(posted) => {
                *state = State::Posted(posted);
                Err(Refused::NotOpen)
            }
        }
    }

    /// A seller's offer for a task, on a desk collecting offers: review it
    /// and hold it in the post's window (`Window.admit`). Nothing is signed
    /// here. The same order offered twice keeps its first arrival.
    pub fn hold(
        &mut self,
        id: &str,
        header: &str,
        now: u64,
        seller_key: Hash,
    ) -> Result<Ticket, Refused> {
        let w = self.window.ok_or(Refused::NotOpen)?;
        self.close_due(now);
        let Some(state) = self.tasks.get(id) else {
            return Err(Refused::Unknown);
        };
        let State::Posted(posted) = state else {
            return Err(Refused::NotOpen);
        };
        let fund_by = posted.task.fund_by;
        if now >= fund_by {
            return Err(Refused::NotOpen);
        }
        let offered = posted.review(
            &self.deployment,
            &self.domain,
            address_of(&self.wallet),
            header,
            now,
            &self.bases,
        )?;
        // A struck seller never enters the window (`Strikes.toWindow`).
        self.struck(&offered.order().seller, Some(&seller_key), now)?;
        let ticket = vault::digest(&self.deployment, offered.order());
        let amount = offered.order().amount;
        let win = self.windows.entry(id.to_owned()).or_insert_with(|| Window {
            first: now,
            held: Vec::new(),
        });
        if !win.held.iter().any(|h| h.ticket == ticket) {
            win.held.push(Held {
                ticket,
                amount,
                header: header.to_owned(),
                seller_key,
                named_seller: named_seller(header),
            });
        }
        Ok(Ticket {
            ticket,
            closes_at: close_at(win.first, w, fund_by),
        })
    }

    /// Close every window that is due at `now` (`Window.close`).
    pub fn close_due(&mut self, now: u64) {
        let Some(w) = self.window else {
            return;
        };
        let due: Vec<String> = self
            .windows
            .iter()
            .filter(|(id, win)| match self.tasks.get(*id) {
                Some(State::Posted(posted)) => now >= close_at(win.first, w, posted.task.fund_by),
                // Withdrawn or otherwise no longer open: nothing to sign.
                _ => true,
            })
            .map(|(id, _)| id.clone())
            .collect();
        for id in due {
            self.close(&id, now);
        }
    }

    /// One window's close: every held offer is reviewed again at `now`; of
    /// those that pass, the least amount (the earliest of equals) is signed
    /// for, and the others are refused. When none passes, nothing is signed
    /// and the post stays open: the next offer opens a new window.
    fn close(&mut self, id: &str, now: u64) {
        let Some(win) = self.windows.remove(id) else {
            return;
        };
        let mut passing: Vec<(Held, Offered)> = Vec::new();
        let mut answers: Vec<(Held, Result<String, Refused>)> = Vec::new();
        for h in win.held {
            let review = match self.tasks.get(id) {
                Some(State::Posted(posted)) => posted.review(
                    &self.deployment,
                    &self.domain,
                    address_of(&self.wallet),
                    &h.header,
                    now,
                    &self.bases,
                ),
                Some(_) => Err(Refused::NotOpen),
                None => Err(Refused::Unknown),
            };
            match review {
                Ok(offered) => passing.push((h, offered)),
                Err(refused) => answers.push((h, Err(refused))),
            }
        }
        let amounts: Vec<Hash> = passing.iter().map(|(h, _)| h.amount).collect();
        let winner = pick(&amounts);
        for (i, (h, offered)) in passing.into_iter().enumerate() {
            if Some(i) == winner {
                let result = self.release(id, offered, Some(h.seller_key));
                if result.is_ok() {
                    println!(
                        "buyer: window for task {id} closed at {now}; signed for order {}, the least of {} offers that passed review again",
                        hex(&h.ticket),
                        amounts.len()
                    );
                }
                answers.push((h, result));
            } else {
                answers.push((h, Err(Refused::Outbid)));
            }
        }
        if winner.is_none() {
            println!(
                "buyer: window for task {id} closed at {now}; no held offer passes review again, so nothing was signed"
            );
        }
        for (h, result) in answers {
            self.answer(id, h, result, now);
        }
    }

    /// Keep a held offer's answer for its seller, and record the attempt.
    fn answer(&mut self, id: &str, h: Held, result: Result<String, Refused>, now: u64) {
        let (outcome, answered) = match result {
            Ok(payment) => (Answer::Accepted, Answered::Signed(payment)),
            Err(refused) => (
                Answer::Refused(refused.reason()),
                Answered::Refused(refused.status(), refused.to_string()),
            ),
        };
        self.note(Seen {
            at: now,
            route: Route::Offer,
            task: task_of(id),
            outcome,
            seller_key: Some(h.seller_key),
            named_seller: h.named_seller,
        });
        self.answers
            .insert((id.to_owned(), h.ticket), (h.seller_key, answered));
    }

    /// The answer to a held offer, for the seller that made it: `200` with
    /// the signature, the refusal, or `202` while the window is open. Any
    /// other seller is told there is no such offer.
    pub fn fetch(&mut self, id: &str, ticket: &str, seller_key: Hash, now: u64) -> Reply {
        self.close_due(now);
        let unknown = || Reply::text(404, "no such offer");
        let Some(ticket) = task_of(ticket) else {
            return unknown();
        };
        if let Some((key, answered)) = self.answers.get(&(id.to_owned(), ticket)) {
            if *key != seller_key {
                return unknown();
            }
            return match answered {
                Answered::Signed(payment) => {
                    Reply::new(200).with(SIGNATURE_HEADER, payment.clone())
                }
                Answered::Refused(status, why) => Reply::text(*status, why),
            };
        }
        let (Some(win), Some(w), Some(State::Posted(posted))) =
            (self.windows.get(id), self.window, self.tasks.get(id))
        else {
            return unknown();
        };
        match win.held.iter().find(|h| h.ticket == ticket) {
            Some(h) if h.seller_key == seller_key => Reply::text(
                202,
                &json!({
                    "ticket": hex(&ticket),
                    "closesAt": close_at(win.first, w, posted.task.fund_by),
                })
                .to_string(),
            ),
            _ => unknown(),
        }
    }

    /// Publish an attribution in the signed delivery record, if the desk
    /// keeps one.
    pub fn publish_attribution(&mut self, attribution: &qed_deliveries::Attribution) {
        if let Some(recorder) = self.recorder.as_mut() {
            recorder.attribute(attribution);
        }
    }

    /// Tell the recorder, if any, of one delivery attempt.
    fn note(&mut self, seen: Seen) {
        if let Some(recorder) = self.recorder.as_mut() {
            recorder.record(&seen);
        }
    }

    fn route(&mut self, via: &Via, request: &Request) -> Result<Reply, (u16, String)> {
        let now = (self.clock)();
        if request.path == "/deliveries" {
            crate::dpop::authenticate(via, request, now, &mut self.seen)?;
            return match (request.method.as_str(), self.recorder.as_ref()) {
                ("GET", Some(recorder)) => match recorder.signed_summary() {
                    Ok(jws) => Ok(Reply::text(200, &jws)),
                    Err(why) => Err((503, format!("no signed summary: {why}"))),
                },
                ("GET", None) => Err((404, "this desk keeps no record of deliveries".into())),
                _ => Err((404, "no such resource".into())),
            };
        }
        let Some(rest) = request.path.strip_prefix("/task/") else {
            return Err((404, "no such resource".into()));
        };
        // Offers and reviews are delivery attempts, recorded however they end.
        let attempt = match (
            request.method.as_str(),
            rest.strip_suffix("/offer"),
            rest.strip_suffix("/review"),
        ) {
            ("POST", Some(id), _) => Some((Route::Offer, id.to_owned())),
            ("POST", _, Some(id)) => Some((Route::Review, id.to_owned())),
            _ => None,
        };
        let header = request
            .headers
            .get(&REQUIRED_HEADER.to_ascii_lowercase())
            .cloned();
        let seen = |outcome, seller_key| {
            attempt.as_ref().map(|(route, id)| Seen {
                at: now,
                route: *route,
                task: task_of(id),
                outcome,
                seller_key,
                named_seller: header.as_deref().and_then(named_seller),
            })
        };
        let seller = match crate::dpop::authenticate(via, request, now, &mut self.seen) {
            Ok(seller) => seller,
            Err(refusal) => {
                if let Some(s) = seen(Answer::Refused(Reason::Unauthenticated), None) {
                    self.note(s);
                }
                return Err(refusal);
            }
        };
        let Some((route, id)) = attempt.clone() else {
            // The answer to an offer held in a window.
            if let ("GET", Some((id, ticket))) =
                (request.method.as_str(), rest.split_once("/offer/"))
            {
                return Ok(self.fetch(id, ticket, seller, now));
            }
            // Not an attempt: the policy of a posted task.
            return match (request.method.as_str(), self.tasks.get(rest)) {
                ("GET", Some(State::Posted(posted))) => Ok(Reply::text(
                    200,
                    &json!({"policy": policy_json(&posted.policy)}).to_string(),
                )),
                ("GET", Some(_)) => Err((409, Refused::NotOpen.to_string())),
                ("GET", None) => Err((404, Refused::Unknown.to_string())),
                _ => Err((404, "no such resource".into())),
            };
        };
        let Some(header) = header.clone() else {
            if let Some(s) = seen(Answer::Refused(Reason::Malformed), Some(seller)) {
                self.note(s);
            }
            return Err((400, "PAYMENT-REQUIRED missing".into()));
        };
        let result = match route {
            // A review asks what an offer would get and commits the buyer to
            // nothing: no signature is made and the post stays open.
            Route::Review => self.review_only(&id, &header, now, Some(seller)).map(|digest| {
                println!(
                    "buyer: reviewed, without signing, an offer for task {id} from the key {} at node {}: order {} would be signed for",
                    hex(&seller),
                    via.peer.as_deref().unwrap_or("(none)"),
                    hex(&digest)
                );
                Reply::text(
                    200,
                    &json!({"review": "passes", "order": hex(&digest)}).to_string(),
                )
            }),
            // In a window the offer is held and answered at the close, where
            // its attempt is recorded with how it ended.
            Route::Offer if self.window.is_some() => {
                return match self.hold(&id, &header, now, seller) {
                    Ok(ticket) => {
                        println!(
                            "buyer: holding an offer for task {id} from the key {} until {}: order {}",
                            hex(&seller),
                            ticket.closes_at,
                            hex(&ticket.ticket)
                        );
                        Ok(Reply::text(
                            202,
                            &json!({"ticket": hex(&ticket.ticket), "closesAt": ticket.closes_at})
                                .to_string(),
                        ))
                    }
                    Err(refused) => {
                        if let Some(s) = seen(Answer::Refused(refused.reason()), Some(seller)) {
                            self.note(s);
                        }
                        Err((refused.status(), refused.to_string()))
                    }
                };
            }
            Route::Offer => self.offer(&id, &header, now, Some(seller)).map(|payment| {
                println!(
                    "buyer: signed for task {id}; offer came from the key {} at node {}",
                    hex(&seller),
                    via.peer.as_deref().unwrap_or("(none)")
                );
                Reply::new(200).with(SIGNATURE_HEADER, payment)
            }),
        };
        let outcome = match (&result, route) {
            (Ok(_), Route::Offer) => Answer::Accepted,
            (Ok(_), Route::Review) => Answer::Reviewed,
            (Err(refused), _) => Answer::Refused(refused.reason()),
        };
        if let Some(s) = seen(outcome, Some(seller)) {
            self.note(s);
        }
        result.map_err(|refused| (refused.status(), refused.to_string()))
    }
}

impl Handler for Desk {
    fn handle(&mut self, via: &Via, request: &Request) -> Reply {
        match self.route(via, request) {
            Ok(reply) => reply,
            Err((status, why)) => {
                println!("buyer: refused ({status}): {why}");
                Reply::text(status, &why)
            }
        }
    }
}
