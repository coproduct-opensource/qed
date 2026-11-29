//! `Inbox.Examples`, replayed with the model's numbers, each mutant I1-I6
//! with its switch turned, and the real path: buyer signature headers read,
//! the winner's relayed and funded on a fake vault.
use super::*;
use std::collections::HashMap;

// ---- Inbox.Examples --------------------------------------------------------

/// A number as a word, as the model's `Nat` tickets, amounts and salts.
fn w(n: u64) -> Hash {
    let mut out = [0; 32];
    out[24..].copy_from_slice(&n.to_be_bytes());
    out
}
/// A number as an address, as the model's signers.
fn a(n: u8) -> Address {
    let mut out = [0; 20];
    out[19] = n;
    out
}
/// `C`: window 600, the post's funding deadline 10000, lead 60, poster 77.
const C: Params = Params {
    window: 600,
    fund_by: 10_000,
    lead: 60,
};
const POSTER: u8 = 77;
/// `C.saltOf t = t + 1000`.
fn salt_c(ticket: u64) -> Hash {
    w(ticket + 1000)
}
fn offer(ticket: u64, amount: u64, arrival: u64, fund_by: u64, salt: Hash) -> Ev {
    Ev::Offer(Offer {
        ticket: w(ticket),
        amount: w(amount),
        arrival,
        fund_by,
        salt,
    })
}
/// `A := ⟨1, 30, 100, 9000⟩`, `B := ⟨2, 25, 200, 9000⟩`, under `C`.
fn a_offer() -> Ev {
    offer(1, 30, 100, 9000, salt_c(1))
}
fn b_offer() -> Ev {
    offer(2, 25, 200, 9000, salt_c(2))
}
/// `good t := ⟨t, 77, t + 1000⟩`.
fn good(t: u64) -> Sig {
    Sig {
        digest: w(t),
        signer: a(POSTER),
        salt: salt_c(t),
    }
}
fn sig(s: Sig, at: u64) -> Ev {
    Ev::Sig(s, at)
}
fn run(rule: Rule, params: Params, events: Vec<Ev>) -> Inbox {
    let mut inbox = Inbox::with_rule(params, a(POSTER), rule);
    inbox.run(events);
    inbox
}
/// `relayed q es`: the digests relayed.
fn relayed(inbox: &Inbox) -> Vec<Hash> {
    inbox.relayed().iter().map(|(s, _)| s.digest).collect()
}
fn one() -> Vec<Ev> {
    vec![a_offer(), Ev::Tick(700), sig(good(1), 710)]
}
fn two() -> Vec<Ev> {
    vec![
        a_offer(),
        b_offer(),
        Ev::Tick(700),
        sig(good(1), 705),
        sig(good(2), 710),
    ]
}
fn late() -> Vec<Ev> {
    vec![a_offer(), Ev::Tick(700), sig(good(1), 8950)]
}
fn wrong() -> Vec<Ev> {
    let other = Sig {
        signer: a(78),
        ..good(1)
    };
    vec![a_offer(), Ev::Tick(700), sig(other, 710)]
}
/// `R`: every digest commits to salt 301, the referral (3, 1).
fn r_events() -> Vec<Ev> {
    vec![
        offer(1, 30, 100, 9000, w(301)),
        Ev::Tick(700),
        sig(
            Sig {
                digest: w(1),
                signer: a(POSTER),
                salt: w(301),
            },
            710,
        ),
    ]
}

#[test]
fn one_offer() {
    let inbox = run(Rule::MODEL, C, one());
    assert_eq!(relayed(&inbox), vec![w(1)]);
    assert_eq!(inbox.phase(), Phase::Relayed);
}

#[test]
fn two_offers_lower_wins() {
    assert_eq!(relayed(&run(Rule::MODEL, C, two())), vec![w(2)]);
}

#[test]
fn early_signature_refused() {
    let inbox = run(Rule::MODEL, C, vec![a_offer(), sig(good(1), 650)]);
    assert_eq!(relayed(&inbox), Vec::<Hash>::new());
    assert_eq!(inbox.phase(), Phase::Collecting);
}

#[test]
fn late_signature_expires() {
    let inbox = run(Rule::MODEL, C, late());
    assert_eq!(relayed(&inbox), Vec::<Hash>::new());
    assert_eq!(inbox.phase(), Phase::Expired);
}

#[test]
fn wrong_signer_refused() {
    let inbox = run(Rule::MODEL, C, wrong());
    assert_eq!(relayed(&inbox), Vec::<Hash>::new());
    assert_eq!(inbox.phase(), Phase::Awaiting);
}

#[test]
fn superseded_window_refused() {
    let events = vec![
        offer(1, 30, 100, 650, salt_c(1)),
        Ev::Tick(700),
        sig(good(1), 705),
        offer(5, 28, 800, 9000, salt_c(5)),
        Ev::Tick(1400),
        sig(good(5), 1410),
    ];
    assert_eq!(relayed(&run(Rule::MODEL, C, events)), vec![w(5)]);
}

#[test]
fn second_signature_not_relayed() {
    let mut events = one();
    events.push(sig(good(1), 720));
    assert_eq!(relayed(&run(Rule::MODEL, C, events)), vec![w(1)]);
}

#[test]
fn referral_relayed() {
    let inbox = run(Rule::MODEL, C, r_events());
    let salts: Vec<Hash> = inbox.relayed().iter().map(|(s, _)| s.salt).collect();
    assert_eq!(salts, vec![w(3 * 100 + 1)]);
}

/// The phases of `Inbox.phase` along the way, and nothing relayed while
/// watching or collecting.
#[test]
fn phases_follow_the_window() {
    let mut inbox = Inbox::new(C, a(POSTER));
    assert_eq!(inbox.phase(), Phase::Watching);
    inbox.step(a_offer());
    assert_eq!(inbox.phase(), Phase::Collecting);
    assert_eq!(inbox.closes_at(), Some(700));
    inbox.step(Ev::Tick(700));
    assert_eq!(inbox.phase(), Phase::Awaiting);
    assert_eq!(inbox.winner().map(|g| g.ticket), Some(w(1)));
    inbox.step(sig(good(1), 710));
    assert_eq!(inbox.phase(), Phase::Relayed);
    assert_eq!(inbox.relayed()[0].1, 710);
}

/// `Window.lowest_signed`'s tie through the inbox: B (25 at 200) and C (25
/// at 300) tie; the earlier, B, is the winner, so the buyer's signature over
/// C is refused and its signature over B relayed. The inbox and the desk
/// pick with the same `crate::window`.
#[test]
fn a_tie_goes_to_the_earlier_offer() {
    let es = vec![
        a_offer(),
        b_offer(),
        offer(3, 25, 300, 9000, salt_c(3)),
        Ev::Tick(700),
        sig(good(3), 705),
        sig(good(2), 710),
    ];
    let inbox = run(Rule::MODEL, C, es);
    assert_eq!(inbox.winner().map(|o| o.ticket), Some(w(2)));
    assert_eq!(relayed(&inbox), vec![w(2)]);
}

// ---- Mutants: each theorem with one switch turned --------------------------

/// I1, against `inbox_never_signs`.
#[test]
fn mutant_forge_breaks_inbox_never_signs() {
    let rule = Rule {
        forge: true,
        ..Rule::MODEL
    };
    let events = || vec![a_offer(), Ev::Tick(700)];
    let inbox = run(rule, C, events());
    assert_eq!(relayed(&inbox), vec![w(1)]);
    assert!(inbox.received().is_empty());
    assert!(run(Rule::MODEL, C, events()).relayed().is_empty());
}

/// I2, against `relays_only_the_window_winner`.
#[test]
fn mutant_any_signer_breaks_relays_only_the_window_winner() {
    let rule = Rule {
        any_signer: true,
        ..Rule::MODEL
    };
    let signers: Vec<Address> = run(rule, C, wrong())
        .relayed()
        .iter()
        .map(|(s, _)| s.signer)
        .collect();
    assert_eq!(signers, vec![a(78)]);
}

/// I3, against `stale_signature_refused`.
#[test]
fn mutant_any_digest_breaks_stale_signature_refused() {
    let rule = Rule {
        any_digest: true,
        ..Rule::MODEL
    };
    assert_eq!(relayed(&run(rule, C, two())), vec![w(1)]);
}

/// I4, against `one_relay_per_post`.
#[test]
fn mutant_many_breaks_one_relay_per_post() {
    let rule = Rule {
        many: true,
        ..Rule::MODEL
    };
    let mut events = one();
    events.push(sig(good(1), 720));
    assert_eq!(relayed(&run(rule, C, events)), vec![w(1), w(1)]);
}

/// I5, against `no_relay_after_fundBy`.
#[test]
fn mutant_late_breaks_no_relay_after_fund_by() {
    let rule = Rule {
        late: true,
        ..Rule::MODEL
    };
    let times: Vec<u64> = run(rule, C, late())
        .relayed()
        .iter()
        .map(|(_, t)| *t)
        .collect();
    assert_eq!(times, vec![8950]);
    const { assert!(8950 + C.lead > 9000) };
}

/// I6, against `referral_survives_relay`.
#[test]
fn mutant_keep_salt_breaks_referral_survives_relay() {
    let rule = Rule {
        keep_salt: false,
        ..Rule::MODEL
    };
    let salts: Vec<Hash> = run(rule, C, r_events())
        .relayed()
        .iter()
        .map(|(s, _)| s.salt)
        .collect();
    assert_eq!(salts, vec![INBOX_SALT]);
    assert_ne!(INBOX_SALT, w(301));
}

// ---- The real path: headers, the window, a fake vault ----------------------

const T0: u64 = 1_800_000_000;
const PRICE: u64 = 40_000_000;

fn deployment() -> vault::Deployment {
    vault::Deployment {
        chain_id: 8453,
        vault: [0x11; 20],
        treasury: [0x22; 20],
        fee_bps: 25,
        maximum_fee_bps: 100,
        rules: vault::Rules::Second,
    }
}
fn token() -> TokenDomain {
    TokenDomain {
        name: "USD Coin".into(),
        version: "2".into(),
    }
}
fn key(n: u8) -> SigningKey {
    SigningKey::from_slice(&[n; 32]).unwrap()
}
/// An order a seller offers the buyer's post.
fn order(buyer: &SigningKey, seller: u8, amount: u64, salt: u8) -> vault::Order {
    vault::Order {
        buyer: address_of(buyer),
        seller: address_of(&key(seller)),
        asset: [0x33; 20],
        amount: w(amount),
        verifier: [0x44; 20],
        program: [0x55; 32],
        policy_hash: [0x66; 32],
        base: [0; 32],
        fund_by: T0 + 900,
        deliver_by: T0 + 3 * 3600,
        salt: [salt; 32],
        context: [0x77; 32],
    }
}
/// The buyer's wallet reviews the seller's offer and signs it with `with`:
/// the `PAYMENT-SIGNATURE` header the page would send the inbox.
fn signed_header(buyer: &SigningKey, o: &vault::Order, with: &SigningKey) -> String {
    let required = vault_wire::required_header(
        json!({"url": "test"}),
        vault_wire::requirements(&deployment(), &token(), o, 60),
    )
    .unwrap();
    let intent = vault_wire::Intent {
        wallet: address_of(buyer),
        asset: o.asset,
        policy_hash: o.policy_hash,
        context: o.context,
        maximum_amount: w(PRICE),
        verifiers: vec![o.verifier],
        programs: vec![o.program],
        fund_no_earlier_than: 0,
        deliver_no_later_than: u64::MAX,
        bases: vec![],
    };
    let reviewed =
        vault_wire::review_offer(&deployment(), &token(), &required, &intent, T0).unwrap();
    let signature = crate::sign(with, reviewed.signing_digest());
    vault_wire::signature_header(&deployment(), reviewed, &signature).unwrap()
}

/// The vault and the token, as far as funding goes: a relayed header funds
/// its order once, through the seller's own admission check.
#[derive(Default)]
struct FakeVault {
    funded: HashMap<Hash, Hash>,
}
impl FakeVault {
    fn fund(&mut self, header: &str, now: u64) -> Result<Hash, String> {
        let funding = vault_wire::admit_header(&deployment(), &token(), header, 60, now)
            .map_err(|e| e.to_string())?;
        if self.funded.contains_key(&funding.digest()) {
            return Err("the authorization's nonce is used".into());
        }
        self.funded.insert(funding.digest(), funding.order().amount);
        Ok(funding.digest())
    }
}

fn post() -> Params {
    Params {
        window: 600,
        fund_by: T0 + 900,
        lead: 60,
    }
}

/// A fresh buyer key posts; two sellers offer; at the close the cheaper
/// wins. The buyer's signature over the dearer one, one before the close,
/// and one by another key are refused; its signature over the winner is
/// relayed unchanged, and the relayed header funds the winner on the vault,
/// once.
#[test]
fn the_buyers_signature_over_the_winner_is_relayed_and_funds() {
    let buyer = key(0xb1);
    let stranger = key(0x5e);
    let dear = order(&buyer, 0xd1, PRICE - 1_000_000, 1);
    let cheap = order(&buyer, 0xc1, PRICE - 5_000_000, 2);
    let mut inbox = Inbox::new(post(), address_of(&buyer));
    inbox.step(Ev::Offer(Offer::of_order(&deployment(), &dear, T0)));
    inbox.step(Ev::Offer(Offer::of_order(&deployment(), &cheap, T0 + 10)));
    assert_eq!(inbox.closes_at(), Some(T0 + 600));

    let d = deployment();
    let t = token();
    let early = signed_header(&buyer, &cheap, &buyer);
    assert_eq!(inbox.signature(&d, &t, &early, T0 + 300), Ok(None));
    assert_eq!(inbox.phase(), Phase::Collecting);

    inbox.step(Ev::Tick(T0 + 600));
    let winner = inbox.winner().unwrap().ticket;
    assert_eq!(winner, vault::digest(&d, &cheap));
    let loser = signed_header(&buyer, &dear, &buyer);
    assert_eq!(inbox.signature(&d, &t, &loser, T0 + 601), Ok(None));
    let forged = signed_header(&buyer, &cheap, &stranger);
    assert_eq!(inbox.signature(&d, &t, &forged, T0 + 602), Ok(None));
    assert_eq!(inbox.received()[2].signer, address_of(&stranger));
    assert_eq!(inbox.phase(), Phase::Awaiting);

    let good = signed_header(&buyer, &cheap, &buyer);
    let relayed = inbox.signature(&d, &t, &good, T0 + 610).unwrap();
    assert_eq!(relayed.as_deref(), Some(good.as_str()));
    assert_eq!(inbox.phase(), Phase::Relayed);
    // Once only.
    assert_eq!(inbox.signature(&d, &t, &good, T0 + 615), Ok(None));

    let mut vault = FakeVault::default();
    assert_eq!(vault.fund(&good, T0 + 620), Ok(winner));
    assert_eq!(vault.funded[&winner], w(PRICE - 5_000_000));
    assert!(vault.fund(&good, T0 + 621).is_err());
    // What the inbox refused would not have funded the winner either.
    assert!(vault.fund(&forged, T0 + 622).is_err());
}

/// The buyer signs the winner with under `lead` seconds left to fund: the
/// post has expired and nothing is relayed.
#[test]
fn a_signature_too_late_to_fund_is_not_relayed() {
    let buyer = key(0xb2);
    let only = order(&buyer, 0xc2, PRICE - 1, 3);
    let mut inbox = Inbox::new(post(), address_of(&buyer));
    inbox.step(Ev::Offer(Offer::of_order(&deployment(), &only, T0)));
    inbox.step(Ev::Tick(T0 + 600));
    let header = signed_header(&buyer, &only, &buyer);
    assert_eq!(
        inbox.signature(&deployment(), &token(), &header, T0 + 850),
        Ok(None)
    );
    assert_eq!(inbox.phase(), Phase::Expired);
}

/// A header that does not read is refused before the model sees it: an
/// authorization that is not the one its order fixes, or not base64.
#[test]
fn a_header_that_does_not_read_is_refused() {
    let buyer = key(0xb3);
    let o = order(&buyer, 0xc3, PRICE - 1, 4);
    let header = signed_header(&buyer, &o, &buyer);
    let mut payment: PaymentPayload =
        serde_json::from_slice(&B64.decode(&header).unwrap()).unwrap();
    payment.payload.authorization.valid_before = "1".into();
    let tampered = B64.encode(serde_json::to_vec(&payment).unwrap());
    assert!(read_signature(&deployment(), &token(), &tampered).is_err());
    assert!(read_signature(&deployment(), &token(), "not base64!").is_err());
    let read = read_signature(&deployment(), &token(), &header).unwrap();
    assert_eq!(read.signer, address_of(&buyer));
    assert_eq!(read.digest, vault::digest(&deployment(), &o));
    assert_eq!(read.salt, o.salt);
}
