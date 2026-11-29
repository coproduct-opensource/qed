//! One post's offer window (proofs/commerce/Window.lean), shared by the
//! buyer's desk (`desk.rs`) and the outside buyer's inbox (`inbox.rs`), so
//! its admit and close transitions exist once.
//!
//! A window opens at the first offer it admits and holds offers in arrival
//! order. It is due at `Window.closeAt`: `W` after its first offer, or the
//! post's funding deadline if that is sooner. At the close every held offer
//! is reviewed again (`Window.eligible`, given here as a function by the
//! caller: the desk's full review, the inbox's funding-time check); of those
//! that pass, the least amount wins, the earliest of equals (`Window.pick`).
//! When none passes, nothing wins and the caller discards the window, so the
//! next offer opens a new one.
//!
//! What happens after the close is the caller's: the desk signs for the
//! winner and answers every held offer; the inbox waits for the buyer's
//! signature over the winner (`Window`'s `once`: it admits nothing more).
use nucleus_proof_commerce::Hash;

#[cfg(test)]
mod tests;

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

/// What a window holds: an offer with its order's digest and amount.
pub trait Held {
    /// The offered order's digest.
    fn ticket(&self) -> Hash;
    /// A big-endian word, as the order carries it.
    fn amount(&self) -> Hash;
}

/// `Window.St` while open: when it opened and what it holds, in arrival
/// order.
#[derive(Clone, Debug)]
pub struct Window<H> {
    first: u64,
    held: Vec<H>,
}

/// A window's close. Every held offer is in exactly one of `refused` and
/// `passing`, each in arrival order; `winner` indexes `passing`.
#[derive(Debug)]
pub struct Closed<H, T, R> {
    /// The offers that failed review again, with why.
    pub refused: Vec<(H, R)>,
    /// The offers that passed review again, with what review returned.
    pub passing: Vec<(H, T)>,
    /// The least of `passing`, the earliest of equals; `None` exactly when
    /// `passing` is empty.
    pub winner: Option<usize>,
}

impl<H: Held> Window<H> {
    /// A window opened at `now` by its first offer (`Window.admit`).
    pub fn open(now: u64, first: H) -> Self {
        Self {
            first: now,
            held: vec![first],
        }
    }

    /// Hold an offer. The same order offered again keeps its first arrival:
    /// `false`, and nothing changes.
    pub fn admit(&mut self, offer: H) -> bool {
        let ticket = offer.ticket();
        if self.held.iter().any(|h| h.ticket() == ticket) {
            return false;
        }
        self.held.push(offer);
        true
    }

    /// When the window opened.
    pub fn first(&self) -> u64 {
        self.first
    }

    /// The held offers, in arrival order.
    pub fn held(&self) -> &[H] {
        &self.held
    }

    /// `Window.closeAt`.
    pub fn closes_at(&self, window: u64, fund_by: u64) -> u64 {
        close_at(self.first, window, fund_by)
    }

    /// `Window.due`.
    pub fn due(&self, now: u64, window: u64, fund_by: u64) -> bool {
        now >= self.closes_at(window, fund_by)
    }

    /// `Window.close`: review every held offer again, in arrival order, and
    /// pick the least that passes, the earliest of equals.
    pub fn close<T, R>(self, mut review: impl FnMut(&H) -> Result<T, R>) -> Closed<H, T, R> {
        let mut refused = Vec::new();
        let mut passing = Vec::new();
        for h in self.held {
            match review(&h) {
                Ok(t) => passing.push((h, t)),
                Err(r) => refused.push((h, r)),
            }
        }
        let amounts: Vec<Hash> = passing.iter().map(|(h, _)| h.amount()).collect();
        Closed {
            winner: pick(&amounts),
            refused,
            passing,
        }
    }
}
