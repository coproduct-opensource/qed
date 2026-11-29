//! The examples of proofs/commerce/Prices.lean, replayed with the same
//! numbers, and the aggregates over a fixture `market.json`.
#![allow(clippy::unwrap_used, clippy::panic)]
use super::*;

#[test]
fn lean_examples_replay() {
    // s0006_margin, s0006_bps
    assert_eq!(margin(40_000_000, 39_990_000), 10_000);
    assert_eq!(margin_bps(40_000_000, 39_990_000), 2);
    // round1_margin
    assert_eq!(margin_bps(25_000_000, 25_000_000), 0);
    // median_even, median_odd, median_one, median_empty
    assert_eq!(median(&[25, 1, 25, 1]), Some(1));
    assert_eq!(median(&[30, 10, 20]), Some(20));
    assert_eq!(median(&[7]), Some(7));
    assert_eq!(median(&[]), None);
    // over_cap, zero_cap
    assert_eq!((margin(10, 12), margin_bps(10, 12)), (0, 0));
    assert_eq!(margin_bps(0, 0), 0);
    // settled_filter
    let kept: Vec<&str> = ["claimed", "funded", "settled", "refunded"]
        .into_iter()
        .filter(|p| settles(p))
        .collect();
    assert_eq!(kept, ["claimed", "settled"]);
}

const S0006: &str = "0xfff47ea357d16945a265b84f905c991b1e1c64a593afcd571e9c6a76d191db37";
const BOUNTY: &str = "0x9480265e16ea0000000000000000000000000000000000000000000056f6dc1c";
const S0007: &str = "0xe3285b679dc40000000000000000000000000000000000000000000000e7914daf";

fn post(id: &str, sha: &str, cap: u64, block: u64, orders: Value) -> Value {
    json!({"id": id, "statementSha256": sha, "maximumAmount": cap.to_string(),
           "block": block, "orders": orders})
}

/// Newest first, as market.json lists them: S0006 funded at 39.99 under 40;
/// two bounty settlements (1 USDC claimed, 25 USDC settled); S0007 refunded;
/// a withdrawn post with no order.
fn fixture() -> Vec<Value> {
    vec![
        post(
            "0x71ea",
            S0006,
            40_000_000,
            100,
            json!([{"phase": "funded", "amount": "39990000", "fundedBlock": 400}]),
        ),
        post(
            "0x86ff",
            BOUNTY,
            1_000_000,
            200,
            json!([{"phase": "claimed", "amount": "1000000", "fundedBlock": 210, "settledBlock": 260}]),
        ),
        post(
            "0x625e",
            BOUNTY,
            25_000_000,
            50,
            json!([{"phase": "settled", "amount": "25000000", "fundedBlock": 80, "settledBlock": 100}]),
        ),
        post(
            "0xab26",
            S0007,
            30_000_000,
            10,
            json!([{"phase": "refunded", "amount": "30000000", "fundedBlock": 20}]),
        ),
        post("0x7887", BOUNTY, 25_000_000, 5, json!([])),
    ]
}

#[test]
fn the_fixture_market() {
    let s = sales(&fixture());
    // Refunded and withdrawn are not sales; S0006 is, as funded.
    assert_eq!(
        s.iter()
            .map(|x| (x.post.as_str(), x.phase.as_str()))
            .collect::<Vec<_>>(),
        [
            ("0x71ea", "funded"),
            ("0x86ff", "claimed"),
            ("0x625e", "settled")
        ]
    );
    let s0006 = &s[0];
    assert!(!s0006.settles());
    assert_eq!(s0006.to_fund(), Some(300));
    assert_eq!(s0006.to_proof(), None);
    let t = totals(&s);
    assert_eq!(
        t,
        Totals {
            settlements: 2,
            settled_units: 26_000_000,
            median_margin_bps: Some(0),
            median_blocks_to_proof: Some(20),
            open: 1,
        }
    );
    let st = by_statement(&s);
    assert_eq!(
        st.len(),
        1,
        "S0006 is funded, not settled: no statement row"
    );
    assert_eq!(
        st[0],
        Statement {
            statement: BOUNTY.into(),
            settled: 2,
            min: 1_000_000,
            median: 1_000_000,
            max: 25_000_000,
            median_margin_bps: 0,
        }
    );
    let d = data(&fixture());
    assert_eq!(d["totals"]["settledAmount"], "26000000");
    assert_eq!(d["totals"]["fundedOpen"], 1);
    assert_eq!(d["orders"][0]["marginBps"], "2");
    assert_eq!(d["orders"][0]["blocksToProof"], Value::Null);
}

#[test]
fn an_empty_market() {
    let t = totals(&sales(&[]));
    assert_eq!(
        t,
        Totals {
            settlements: 0,
            settled_units: 0,
            median_margin_bps: None,
            median_blocks_to_proof: None,
            open: 0,
        }
    );
    assert!(by_statement(&[]).is_empty());
    assert_eq!(data(&[])["totals"]["medianMarginBps"], Value::Null);
}

#[test]
fn a_single_order() {
    let one = vec![post(
        "0x1",
        BOUNTY,
        5_000_000,
        1,
        json!([{"phase": "settled", "amount": "4000000", "fundedBlock": 2, "settledBlock": 9}]),
    )];
    let s = sales(&one);
    let t = totals(&s);
    assert_eq!(t.median_margin_bps, Some(2_000));
    assert_eq!(t.median_blocks_to_proof, Some(7));
    let st = by_statement(&s);
    assert_eq!(
        (st[0].min, st[0].median, st[0].max),
        (4_000_000, 4_000_000, 4_000_000)
    );
}
