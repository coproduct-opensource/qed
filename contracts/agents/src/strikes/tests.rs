use super::*;

fn address(n: u8) -> Address {
    [n; 20]
}
fn key(n: u8) -> Hash {
    [n; 32]
}

/// The strikes of `Strikes.Examples.night`: only S0007's order (seller 7,
/// key 5) was funded and refunded.
fn night() -> Vec<Strike> {
    vec![Strike {
        seller: address(7),
        key: Some(key(5)),
        due: 1_795_919_785,
    }]
}

/// The Lean examples, replayed: `refused .model P night seller key now`.
#[test]
fn the_lean_table() {
    let rule = Rule::default();
    let morning = 1_795_920_600;
    let table: [(&str, u8, u8, u64, bool); 6] = [
        ("s0007_seller_refused", 7, 5, morning, true),
        ("same_key_new_address_refused", 8, 5, morning, true),
        ("same_address_new_key_refused", 7, 6, morning, true),
        ("honest_admitted", 9, 4, morning, false),
        ("lapse_no_strike", 3, 2, morning, false),
        (
            "after_window_admitted",
            7,
            5,
            1_795_919_785 + 2_592_000,
            false,
        ),
    ];
    for (name, seller, k, now, expected) in table {
        let got = refused(&rule, &night(), &address(seller), Some(&key(k)), now).is_some();
        assert_eq!(got, expected, "{name}");
    }
}

/// A refusal says when the seller is admitted again: when enough strikes
/// have expired to leave fewer than the limit.
#[test]
fn a_refusal_names_when_it_ends() {
    let rule = Rule::default();
    assert_eq!(
        refused(&rule, &night(), &address(7), None, 1_795_920_600),
        Some(1_795_919_785 + DEFAULT_WINDOW)
    );
    let two = vec![
        Strike {
            seller: address(7),
            key: None,
            due: 100,
        },
        Strike {
            seller: address(7),
            key: None,
            due: 200,
        },
    ];
    // Two strikes, limit 2: refused until the first expires.
    let rule2 = Rule {
        limit: 2,
        window: 1_000,
    };
    assert_eq!(refused(&rule2, &two, &address(7), None, 300), Some(1_100));
    // Limit 1: refused until both have expired.
    let rule1 = Rule {
        limit: 1,
        window: 1_000,
    };
    assert_eq!(refused(&rule1, &two, &address(7), None, 300), Some(1_200));
    assert_eq!(refused(&rule1, &two, &address(7), None, 1_200), None);
}

/// A strike recorded without a key (a journal from before keys were
/// recorded) counts against the address only; an offer without a key is
/// checked against the address only.
#[test]
fn a_strike_without_a_key_counts_against_the_address() {
    let rule = Rule::default();
    let old = vec![Strike {
        seller: address(7),
        key: None,
        due: 1_795_919_785,
    }];
    assert!(refused(&rule, &old, &address(7), Some(&key(5)), 1_795_920_600).is_some());
    assert!(refused(&rule, &old, &address(8), Some(&key(5)), 1_795_920_600).is_none());
    assert!(refused(&rule, &night(), &address(8), None, 1_795_920_600).is_none());
}
