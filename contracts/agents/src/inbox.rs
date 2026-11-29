//! The hosted inbox of one post an outside buyer made
//! (proofs/commerce/Inbox.lean; docs/rfcs/qed-outside-buyer-inbox-2026-11-29.md).
//!
//! The buyer posts from its own wallet, so the board's poster is the buyer,
//! and its USDC moves only by an EIP-3009 authorization whose nonce is the
//! order's digest. The inbox collects the reviewed offers for the post, runs
//! the desk's window on them (`crate::window`, the one the desk uses: the least
//! amount that still passes review at the close, the earliest of equals), then waits
//! for the buyer's signature over that winner and relays it to the seller,
//! once, while the order can still be funded.
//!
//! The inbox holds no key: [`Inbox`] has no wallet field and no method that
//! signs. What it relays is a header the buyer made, unchanged
//! ([`Inbox::signature`]), so the salt the buyer signed, and with it any
//! referral bound into the salt, reaches the seller as signed
//! (`Inbox.referral_survives_relay`).
//!
//! Event for event this is `Inbox.step`: an offer (already reviewed), a
//! tick, or a signature arriving at a time. The model's rule switches are
//! [`Rule`]; outside tests only [`Rule::MODEL`] can be built.
use crate::prelude::*;
use crate::relay::transfer::HALF_ORDER;
use crate::window::{self, Window};
use k256::ecdsa::{RecoveryId, Signature, VerifyingKey};
use nucleus_proof_commerce::{
    Hash,
    vault::wire::{self as vault_wire, PaymentPayload},
    x402::TokenDomain,
};

#[cfg(test)]
mod tests;

pub mod serve;

/// `Window.Params`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    /// `W`: how long the window stays open after its first offer.
    pub window: u64,
    /// The post's funding deadline.
    pub fund_by: u64,
    /// How long an order must leave to relay `fund` when it is signed.
    pub lead: u64,
}

/// `Window.Offer`: an offer that passed review. Its ticket is its order's
/// digest; `salt` is the salt that digest commits to (`Ctx.saltOf`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Offer {
    pub ticket: Hash,
    /// A big-endian word, as the order carries it.
    pub amount: Hash,
    pub arrival: u64,
    /// The order's own funding deadline.
    pub fund_by: u64,
    pub salt: Hash,
}

impl window::Held for Offer {
    fn ticket(&self) -> Hash {
        self.ticket
    }
    fn amount(&self) -> Hash {
        self.amount
    }
}

impl Offer {
    /// The offer an order makes, at `arrival`.
    pub fn of_order(deployment: &vault::Deployment, order: &vault::Order, arrival: u64) -> Self {
        Self {
            ticket: vault::digest(deployment, order),
            amount: order.amount,
            arrival,
            fund_by: order.fund_by,
            salt: order.salt,
        }
    }
}

/// `Inbox.Sig`: a buyer's signature as the inbox receives it: the digest
/// signed, who signed (recovered from the signature), and the order's salt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sig {
    pub digest: Hash,
    pub signer: Address,
    pub salt: Hash,
}

/// `Inbox.Ev`.
#[derive(Clone, Debug)]
pub enum Ev {
    Offer(Offer),
    Tick(u64),
    /// The buyer's signature arrives at the time given.
    Sig(Sig, u64),
}

/// `Inbox.Phase`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Watching,
    Collecting,
    Awaiting,
    Relayed,
    Expired,
}

/// `Inbox.Rule`: the model with one switch turned is a mutant. Only
/// [`Rule::MODEL`] exists outside tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rule {
    forge: bool,
    any_signer: bool,
    any_digest: bool,
    many: bool,
    late: bool,
    keep_salt: bool,
}

impl Rule {
    pub const MODEL: Rule = Rule {
        forge: false,
        any_signer: false,
        any_digest: false,
        many: false,
        late: false,
        keep_salt: true,
    };
}

/// The salt a rewriting inbox would put in (the `keepSalt` mutant).
pub const INBOX_SALT: Hash = [0; 32];

/// `Window.St`: the desk's window, with `once` (an offer after the close
/// opens nothing). `signed` has at most one offer.
#[derive(Clone, Debug, Default)]
struct Win {
    now: u64,
    /// The open window (`crate::window`), if one is open.
    open: Option<Window<Offer>>,
    closed_at: Option<u64>,
    signed: Option<Offer>,
}

/// One post's inbox (`Inbox.St` with its `Ctx`).
#[derive(Clone, Debug)]
pub struct Inbox {
    params: Params,
    poster: Address,
    rule: Rule,
    win: Win,
    /// The salt each offered ticket's order commits to (`Ctx.saltOf`, for
    /// the digests this inbox has seen).
    salts: Vec<(Hash, Hash)>,
    received: Vec<Sig>,
    relayed: Vec<(Sig, u64)>,
}

impl Inbox {
    /// The inbox of a post whose board poster is `poster`.
    pub fn new(params: Params, poster: Address) -> Self {
        Self::with_rule(params, poster, Rule::MODEL)
    }

    fn with_rule(params: Params, poster: Address, rule: Rule) -> Self {
        Self {
            params,
            poster,
            rule,
            win: Win::default(),
            salts: Vec::new(),
            received: Vec::new(),
            relayed: Vec::new(),
        }
    }

    /// `Inbox.step`.
    pub fn step(&mut self, ev: Ev) {
        match ev {
            Ev::Offer(o) => {
                if !self.salts.iter().any(|(t, _)| *t == o.ticket) {
                    self.salts.push((o.ticket, o.salt));
                }
                self.advance(o.arrival);
                self.admit(o);
            }
            Ev::Tick(t) => {
                self.advance(t);
                if self.rule.forge
                    && let (Some(g), true) = (&self.win.signed, self.relayed.is_empty())
                {
                    let forged = Sig {
                        digest: g.ticket,
                        signer: self.poster,
                        salt: self.salt_of(&g.ticket).unwrap_or(INBOX_SALT),
                    };
                    self.relayed.push((forged, self.win.now));
                }
            }
            Ev::Sig(sig, at) => {
                self.advance(at);
                self.received.push(sig.clone());
                if self.relay_ok(&sig) {
                    let out = if self.rule.keep_salt {
                        sig
                    } else {
                        Sig {
                            salt: INBOX_SALT,
                            ..sig
                        }
                    };
                    self.relayed.push((out, self.win.now));
                }
            }
        }
    }

    /// `Inbox.run`.
    pub fn run(&mut self, events: impl IntoIterator<Item = Ev>) {
        for ev in events {
            self.step(ev);
        }
    }

    /// `Inbox.phase`.
    pub fn phase(&self) -> Phase {
        match (&self.win.signed, self.relayed.is_empty()) {
            (None, _) if self.win.open.is_none() => Phase::Watching,
            (None, _) => Phase::Collecting,
            (Some(_), false) => Phase::Relayed,
            (Some(g), true) if self.fundable(g) => Phase::Awaiting,
            (Some(_), true) => Phase::Expired,
        }
    }

    /// The window's winner, once it closed with one.
    pub fn winner(&self) -> Option<&Offer> {
        self.win.signed.as_ref()
    }

    /// When the open window closes, if one is open.
    pub fn closes_at(&self) -> Option<u64> {
        match (&self.win.open, self.win.closed_at) {
            (Some(w), None) => Some(w.closes_at(self.params.window, self.params.fund_by)),
            _ => None,
        }
    }

    /// What was relayed to the seller, with the time.
    pub fn relayed(&self) -> &[(Sig, u64)] {
        &self.relayed
    }

    /// Every signature the buyer sent, in order.
    pub fn received(&self) -> &[Sig] {
        &self.received
    }

    /// The buyer's `PAYMENT-SIGNATURE` header, arriving at `at`: read it
    /// ([`read_signature`]), step, and return the header to relay to the
    /// seller, unchanged, when this signature is the one relayed. A header
    /// that does not read is refused before it reaches the model.
    pub fn signature(
        &mut self,
        deployment: &vault::Deployment,
        token: &TokenDomain,
        header: &str,
        at: u64,
    ) -> Result<Option<String>, String> {
        let sig = read_signature(deployment, token, header)?;
        let before = self.relayed.len();
        self.step(Ev::Sig(sig, at));
        Ok((self.relayed.len() > before).then(|| header.to_owned()))
    }

    /// `Window.step`'s clock and close.
    fn advance(&mut self, t: u64) {
        self.win.now = self.win.now.max(t);
        self.close();
    }

    /// `Window.close`: when due, the least eligible held offer is signed for;
    /// with none eligible the window is discarded and the next offer opens a
    /// new one (`Desk::close`).
    fn close(&mut self) {
        if self.win.closed_at.is_some() {
            return;
        }
        let Some(open) = self.win.open.take() else {
            return;
        };
        if !open.due(self.win.now, self.params.window, self.params.fund_by) {
            self.win.open = Some(open);
            return;
        }
        let closed = open.close(|o| if self.fundable(o) { Ok(()) } else { Err(()) });
        // Nothing eligible: the window is discarded (`open` stays `None`), and
        // the next offer opens a new one.
        if let Some((g, ())) = closed
            .winner
            .and_then(|i| closed.passing.into_iter().nth(i))
        {
            self.win.signed = Some(g);
            self.win.closed_at = Some(self.win.now);
        }
    }

    /// `Window.admit` with `once`: nothing after the close, nothing at or
    /// past the post's funding deadline.
    fn admit(&mut self, o: Offer) {
        if self.win.closed_at.is_some() || self.params.fund_by <= self.win.now {
            return;
        }
        let now = self.win.now;
        let o = Offer { arrival: now, ..o };
        match &mut self.win.open {
            Some(w) => {
                w.admit(o);
            }
            None => self.win.open = Some(Window::open(now, o)),
        }
    }

    /// `Window.eligible`, and the time check of `relayOk` and `phase`: the
    /// order still leaves `lead` seconds to relay `fund`.
    fn fundable(&self, o: &Offer) -> bool {
        self.win
            .now
            .checked_add(self.params.lead)
            .is_some_and(|t| t <= o.fund_by)
    }

    fn salt_of(&self, digest: &Hash) -> Option<Hash> {
        self.salts
            .iter()
            .find(|(t, _)| t == digest)
            .map(|(_, s)| *s)
    }

    /// `Inbox.relayOk`, in the state after the signature's arrival.
    fn relay_ok(&self, sig: &Sig) -> bool {
        let q = self.rule;
        let Some(g) = &self.win.signed else {
            return false;
        };
        (q.many || self.relayed.is_empty())
            && (q.any_digest || sig.digest == g.ticket)
            && (q.any_signer || sig.signer == self.poster)
            && self.salt_of(&sig.digest) == Some(sig.salt)
            && (q.late || self.fundable(g))
    }
}

/// Read a buyer's `PAYMENT-SIGNATURE` header as the model's [`Sig`]: the
/// order's digest (the authorization's nonce), the address its signature
/// recovers to over the authorization the order fixes, and the order's salt.
/// Refused: a header that does not decode, an authorization that is not the
/// one its order fixes, or a signature not in the one form the token accepts
/// (v 27 or 28, low s). Who signed is not checked here: that is `relayOk`'s.
pub fn read_signature(
    deployment: &vault::Deployment,
    token: &TokenDomain,
    header: &str,
) -> Result<Sig, String> {
    let json = B64
        .decode(header)
        .map_err(|_| "the signature header is not base64")?;
    let payment: PaymentPayload =
        serde_json::from_slice(&json).map_err(|_| "the signature header does not decode")?;
    if payment.x402_version != 2 {
        return Err("not an x402 v2 signature header".into());
    }
    let order = payment
        .accepted
        .extra
        .order
        .to_order()
        .map_err(|e| e.to_string())?;
    if payment.accepted
        != vault_wire::requirements(
            deployment,
            token,
            &order,
            payment.accepted.max_timeout_seconds,
        )
    {
        return Err("the requirements are not the ones the order fixes".into());
    }
    let expected = vault::authorization(deployment, &order).map_err(|e| e.to_string())?;
    let wire = &payment.payload.authorization;
    let bound = unhex(&wire.from).ok().as_deref() == Some(&expected.from[..])
        && unhex(&wire.to).ok().as_deref() == Some(&expected.to[..])
        && unhex(&wire.nonce).ok().as_deref() == Some(&expected.nonce[..])
        && wire.valid_after == expected.valid_after.to_string()
        && wire.valid_before == expected.valid_before.to_string();
    if !bound {
        return Err("the authorization is not the one the order fixes".into());
    }
    let signature = unhex(&payment.payload.signature).map_err(|_| "the signature is not hex")?;
    let digest =
        vault::authorization_digest(deployment, token, &order).map_err(|e| e.to_string())?;
    let signer = recover(&digest, &signature).ok_or("the signature recovers to no address")?;
    Ok(Sig {
        digest: expected.nonce,
        signer,
        salt: order.salt,
    })
}

fn recover(digest: &Hash, signature: &[u8]) -> Option<Address> {
    let [rs @ .., v] = signature else {
        return None;
    };
    if rs.len() != 64 || rs[32..] > HALF_ORDER[..] {
        return None;
    }
    let recovery = v.checked_sub(27).filter(|v| *v <= 1)?;
    let signature = Signature::from_slice(rs).ok()?;
    let key = VerifyingKey::recover_from_prehash(
        digest,
        &signature,
        RecoveryId::try_from(recovery).ok()?,
    )
    .ok()?;
    let point = key.to_sec1_point(false);
    keccak(&point.as_bytes()[1..])[12..].try_into().ok()
}
