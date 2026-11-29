//! Seller strikes (proofs/commerce/Strikes.lean): a seller whose funded
//! order was refunded undelivered is refused for a while.
//!
//! A strike is a refund of a funded order, read from the desk's journals
//! (`Ledger::strikes`, built from each `refunded` line and the order the
//! journal signed for it). Nothing else strikes: a lapse, a settlement, the
//! buyer's own withdrawal. It is dated at the order's delivery deadline, the
//! moment the non-delivery became final. It counts against the order's
//! seller address and against the key the offer came from, when the journal
//! recorded it, and an offer is checked against both: replacing one of them
//! is not enough to come back.
//!
//! An offer whose seller has at least `limit` strikes dated within the
//! trailing `window` seconds is refused at review, before the offer window
//! holds it (`Strikes.toWindow`), so what the window signs is still its least
//! passing offer (`Strikes.signs_min_with_strikes`).
use crate::prelude::*;
use nucleus_proof_commerce::Hash;

/// `Strikes.Strike`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Strike {
    /// The refunded order's seller address.
    pub seller: Address,
    /// The key the offer came from, when the journal recorded it (journals
    /// written before 2026-11-29 did not).
    pub key: Option<Hash>,
    /// The refunded order's delivery deadline.
    pub due: u64,
}

/// `Strikes.Params`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rule {
    /// `k`: strikes within the window that refuse a seller.
    pub limit: u32,
    /// `W`, in seconds.
    pub window: u64,
}

/// One strike refuses (`k = 1`).
pub const DEFAULT_LIMIT: u32 = 1;
/// A strike counts for 30 days.
pub const DEFAULT_WINDOW: u64 = 30 * 24 * 60 * 60;

impl Default for Rule {
    fn default() -> Self {
        Self {
            limit: DEFAULT_LIMIT,
            window: DEFAULT_WINDOW,
        }
    }
}

pub const LIMIT_VARIABLE: &str = "NUCLEUS_STRIKE_LIMIT";
pub const WINDOW_VARIABLE: &str = "NUCLEUS_STRIKE_WINDOW";

fn variable<T: std::str::FromStr>(name: &str, default: T) -> Res<T> {
    match std::env::var(name) {
        Ok(text) => text
            .trim()
            .parse()
            .map_err(|_| format!("{name}: a whole number expected, not {text:?}").into()),
        Err(std::env::VarError::NotPresent) => Ok(default),
        Err(error) => Err(error.into()),
    }
}

/// `NUCLEUS_STRIKE_LIMIT` and `NUCLEUS_STRIKE_WINDOW` (seconds), each
/// defaulting to the model's proposal when unset.
pub fn rule_from_environment() -> Res<Rule> {
    Ok(Rule {
        limit: variable(LIMIT_VARIABLE, DEFAULT_LIMIT)?,
        window: variable(WINDOW_VARIABLE, DEFAULT_WINDOW)?,
    })
}

/// `Strikes.hits`: the strike is against this address or this key.
fn hits(strike: &Strike, seller: &Address, key: Option<&Hash>) -> bool {
    strike.seller == *seller || (strike.key.is_some() && strike.key.as_ref() == key)
}

/// `Strikes.live`: the strike still counts at `now`.
fn live(rule: &Rule, now: u64, strike: &Strike) -> bool {
    now < strike.due.saturating_add(rule.window)
}

/// `Strikes.count`.
pub fn count(
    rule: &Rule,
    strikes: &[Strike],
    seller: &Address,
    key: Option<&Hash>,
    now: u64,
) -> u64 {
    strikes
        .iter()
        .filter(|s| hits(s, seller, key) && live(rule, now, s))
        .count() as u64
}

/// `Strikes.refused`: `Some(until)` when the offer is refused, with the
/// first time the seller is admitted again (enough of its strikes have
/// expired); `None` when it is not refused.
pub fn refused(
    rule: &Rule,
    strikes: &[Strike],
    seller: &Address,
    key: Option<&Hash>,
    now: u64,
) -> Option<u64> {
    let n = count(rule, strikes, seller, key, now);
    if u64::from(rule.limit) > n {
        return None;
    }
    // Admitted again once fewer than `limit` remain: after the
    // (n - limit + 1)-th earliest expiry. With `limit = 0` nobody is ever
    // admitted, as in the model.
    if rule.limit == 0 {
        return Some(u64::MAX);
    }
    let mut ends: Vec<u64> = strikes
        .iter()
        .filter(|s| hits(s, seller, key) && live(rule, now, s))
        .map(|s| s.due.saturating_add(rule.window))
        .collect();
    ends.sort_unstable();
    let index = (n - u64::from(rule.limit)) as usize;
    ends.get(index).copied().or(Some(u64::MAX))
}

#[cfg(test)]
mod tests;
