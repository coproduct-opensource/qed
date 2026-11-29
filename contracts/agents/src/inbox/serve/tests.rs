//! The inbox's boundary, through `Handler::handle` as either adapter would
//! call it: sign-in, registration against a fake board, two sellers'
//! offers, the window, the buyer's signature, and the refusals of
//! docs/rfcs/qed-outside-buyer-inbox-2026-11-29.md ("The inbox's own boundary").
use super::*;
use crate::dpop::dpop_make;
use crate::message::Handler;
use nucleus_board_reference::{self as reference, Task};
use std::cell::Cell;
use std::collections::BTreeMap;

const ORIGIN: &str = "https://qed.example";
const BOARD: [u8; 20] = [0xb0; 20];
const KB: Hash = [0x77; 32];
const T0: u64 = 1_800_000_000;
const PRICE: u64 = 40_000_000;

thread_local! {
    static NOW: Cell<u64> = const { Cell::new(T0) };
}
fn clock() -> u64 {
    NOW.with(Cell::get)
}
fn at(t: u64) {
    NOW.with(|n| n.set(t));
}

fn w(n: u64) -> Hash {
    let mut out = [0; 32];
    out[24..].copy_from_slice(&n.to_be_bytes());
    out
}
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
fn wallet(n: u8) -> SigningKey {
    SigningKey::from_slice(&[n; 32]).unwrap()
}
fn dpop_key(n: u8) -> p256::ecdsa::SigningKey {
    p256::ecdsa::SigningKey::from_slice(&[n; 32]).unwrap()
}
fn policy() -> Policy {
    Policy {
        statement_sha256: [5; 32],
        claim: "Nucleus.Claim".into(),
        permitted_axioms: vec![],
        maximum_artifact_bytes: 65_536,
    }
}
fn task(binding: Hash) -> Task {
    let p = policy();
    Task {
        statement_sha256: p.statement_sha256,
        statement_blake3: [6; 32],
        policy_hash: p.hash(),
        asset: [0x33; 20],
        maximum_amount: w(PRICE),
        verifier: [0x44; 20],
        program: [0x55; 32],
        fund_by: T0 + 1800,
        deliver_by: T0 + 4 * 3600,
        buyer_node: [8; 32],
        buyer_key_binding: binding,
        salt: [9; 32],
        buyer_address: "inbox".into(),
    }
}

/// The board, as far as the inbox reads it: notices by (id, block).
struct FakeBoard(HashMap<(Hash, u64), PostedTask>);
impl Posts for FakeBoard {
    fn posted(&self, id: &Hash, block: u64) -> Res<Option<PostedTask>> {
        Ok(self.0.get(&(*id, block)).cloned())
    }
}

/// A post by `buyer` naming `binding`, on the fake board in block 7.
fn post_by(buyer: &SigningKey, binding: Hash, board: &mut FakeBoard) -> Hash {
    let t = task(binding);
    let id = reference::id(8453, BOARD, address_of(buyer), &t);
    board.0.insert(
        (id, 7),
        PostedTask {
            id,
            poster: address_of(buyer),
            vault: deployment().vault,
            task: t,
        },
    );
    id
}

fn service(board: FakeBoard) -> Service {
    Service::new(
        Config {
            deployment: deployment(),
            token: token(),
            origin: ORIGIN.into(),
            key_binding: KB,
            window: 600,
            lead: 60,
            board: BOARD,
            asset: [0x33; 20],
            verifier: [0x44; 20],
            program: [0x55; 32],
            node: [8; 32],
            address: "inbox".into(),
        },
        Box::new(board),
        clock,
    )
}

fn request(
    key: Option<&p256::ecdsa::SigningKey>,
    method: &str,
    path: &str,
    body: Value,
) -> Request {
    let mut headers = BTreeMap::new();
    if let Some(key) = key {
        headers.insert(
            "dpop".into(),
            dpop_make(key, method, &format!("{ORIGIN}{path}"), clock(), None).unwrap(),
        );
    }
    Request {
        method: method.into(),
        path: path.into(),
        headers,
        body: if body.is_null() {
            vec![]
        } else {
            body.to_string().into_bytes()
        },
    }
}
fn via() -> Via {
    Via {
        base: ORIGIN.into(),
        peer: None,
        owner: None,
    }
}
fn send(s: &mut Service, r: Request) -> (u16, Value) {
    let reply = s.handle(&via(), &r);
    let v = serde_json::from_slice(&reply.body).unwrap_or(Value::Null);
    (reply.status, v)
}
fn call(
    s: &mut Service,
    key: &p256::ecdsa::SigningKey,
    method: &str,
    path: &str,
    body: Value,
) -> (u16, Value) {
    send(s, request(Some(key), method, path, body))
}

/// The wallet signs the challenge issued to `key`: an open session.
fn sign_in(s: &mut Service, key: &p256::ecdsa::SigningKey, w: &SigningKey) -> (u16, Value) {
    let (status, c) = call(s, key, "POST", "/inbox/challenge", Value::Null);
    assert_eq!(status, 200, "{c}");
    let text = c["message"].as_str().unwrap();
    let digest = keccak(
        &[
            format!("\x19Ethereum Signed Message:\n{}", text.len()).as_bytes(),
            text.as_bytes(),
        ]
        .concat(),
    );
    let sig = crate::sign(w, digest);
    call(
        s,
        key,
        "POST",
        "/inbox/session",
        json!({"nonce": c["nonce"], "signature": hex(&sig.0)}),
    )
}
fn register(s: &mut Service, key: &p256::ecdsa::SigningKey, id: &Hash) -> (u16, Value) {
    call(
        s,
        key,
        "POST",
        "/inbox/posts",
        json!({"id": hex(id), "block": 7, "policy": policy_json(&policy())}),
    )
}

/// The order seller `seller` offers for post `id` of `buyer`.
fn order(id: &Hash, buyer: &SigningKey, seller: u8, amount: u64, salt: u8) -> vault::Order {
    vault::Order {
        buyer: address_of(buyer),
        seller: address_of(&wallet(seller)),
        asset: [0x33; 20],
        amount: w(amount),
        verifier: [0x44; 20],
        program: [0x55; 32],
        policy_hash: policy().hash(),
        base: [0; 32],
        fund_by: T0 + 900,
        deliver_by: T0 + 3 * 3600,
        salt: [salt; 32],
        context: crate::board::context(*id, KB),
    }
}
fn offer(
    s: &mut Service,
    key: &p256::ecdsa::SigningKey,
    id: &Hash,
    o: &vault::Order,
) -> (u16, Value) {
    let required = vault_wire::required_header(
        json!({"url": "test"}),
        vault_wire::requirements(&deployment(), &token(), o, 60),
    )
    .unwrap();
    let mut r = request(
        Some(key),
        "POST",
        &format!("/task/{}/offer", hex(id)),
        Value::Null,
    );
    r.headers
        .insert(REQUIRED_HEADER.to_ascii_lowercase(), required);
    send(s, r)
}
/// What the buyer's wallet returns for `eth_signTypedData_v4` over the
/// order's typed data, signed with `with`.
fn wallet_signature(o: &vault::Order, with: &SigningKey) -> String {
    let digest = vault::authorization_digest(&deployment(), &token(), o).unwrap();
    hex(&crate::sign(with, digest).0)
}

/// A buyer signs in, registers its post; two sellers offer; at the close the
/// cheaper wins. The buyer's signature before the close, over the dearer
/// order and from another wallet are refused through HTTP; its signature over
/// the winner is relayed; the winning seller fetches the header, which funds
/// once; the outbid seller is told so.
#[test]
fn a_post_through_the_inbox_from_sign_in_to_funding() {
    let (buyer, stranger) = (wallet(0xb1), wallet(0x5e));
    let (bk, s1, s2) = (dpop_key(1), dpop_key(2), dpop_key(3));
    let mut board = FakeBoard(HashMap::new());
    let id = post_by(&buyer, KB, &mut board);
    let mut s = service(board);
    at(T0);
    assert_eq!(sign_in(&mut s, &bk, &buyer).0, 200);
    let (status, v) = register(&mut s, &bk, &id);
    assert_eq!(status, 201, "{v}");

    let dear = order(&id, &buyer, 0xd1, PRICE - 1_000_000, 1);
    let cheap = order(&id, &buyer, 0xc1, PRICE - 5_000_000, 2);
    let (status, t1) = offer(&mut s, &s1, &id, &dear);
    assert_eq!(status, 202, "{t1}");
    at(T0 + 10);
    let (status, t2) = offer(&mut s, &s2, &id, &cheap);
    assert_eq!(status, 202, "{t2}");
    assert_eq!(t2["closesAt"], T0 + 600);

    // Before the close: no winner, and a signature is refused.
    at(T0 + 300);
    let path = format!("/inbox/posts/{}", hex(&id));
    let (_, view) = call(&mut s, &bk, "GET", &path, Value::Null);
    assert_eq!(view["phase"], "collecting");
    let sig_path = format!("{path}/signature");
    let early = json!({"ticket": t2["ticket"], "signature": wallet_signature(&cheap, &buyer)});
    let (status, why) = call(&mut s, &bk, "POST", &sig_path, early);
    assert_eq!(
        (status, why["refused"].as_str()),
        (409, Some("the window has not closed"))
    );

    at(T0 + 600);
    let (_, view) = call(&mut s, &bk, "GET", &path, Value::Null);
    assert_eq!(view["phase"], "awaiting");
    assert_eq!(view["winner"]["ticket"], t2["ticket"]);
    assert_eq!(view["winner"]["review"], "passes");
    assert_eq!(
        eip712_digest(&view["winner"]["typedData"]),
        vault::authorization_digest(&deployment(), &token(), &cheap).unwrap()
    );

    let loser = json!({"ticket": t1["ticket"], "signature": wallet_signature(&dear, &buyer)});
    let (status, why) = call(&mut s, &bk, "POST", &sig_path, loser);
    assert_eq!(
        (status, why["refused"].as_str()),
        (409, Some("the signature is not over the window's winner"))
    );
    let forged = json!({"signature": wallet_signature(&cheap, &stranger)});
    let (status, why) = call(&mut s, &bk, "POST", &sig_path, forged);
    assert_eq!(
        (status, why["refused"].as_str()),
        (409, Some("the signature is not this wallet's"))
    );

    let good = json!({"signature": wallet_signature(&cheap, &buyer)});
    let (status, v) = call(&mut s, &bk, "POST", &sig_path, good);
    assert_eq!((status, v["relayed"].as_bool()), (200, Some(true)), "{v}");

    // The winning seller fetches the header; it funds its order once.
    let fetch = |t: &Value| format!("/task/{}/offer/{}", hex(&id), t["ticket"].as_str().unwrap());
    let reply = s.handle(&via(), &request(Some(&s2), "GET", &fetch(&t2), Value::Null));
    assert_eq!(reply.status, 200);
    let header = reply.header(SIGNATURE_HEADER).unwrap().to_owned();
    let funding = vault_wire::admit_header(&deployment(), &token(), &header, 60, T0 + 620).unwrap();
    assert_eq!(funding.order().amount, w(PRICE - 5_000_000));
    // The outbid seller is told so; another key learns nothing of an offer.
    assert_eq!(call(&mut s, &s1, "GET", &fetch(&t1), Value::Null).0, 409);
    assert_eq!(call(&mut s, &s1, "GET", &fetch(&t2), Value::Null).0, 404);
    // Once: a second signature is not relayed again.
    let again = json!({"signature": wallet_signature(&cheap, &buyer)});
    assert_eq!(call(&mut s, &bk, "POST", &sig_path, again).0, 409);
}

/// Proof-of-possession refusals: no proof, a key with no session (a copied
/// session), a replayed proof, a stale one, one for another method and one
/// for another URI.
#[test]
fn every_request_proves_possession_of_the_sessions_key() {
    let buyer = wallet(0xb2);
    let (bk, other) = (dpop_key(4), dpop_key(5));
    let mut board = FakeBoard(HashMap::new());
    let id = post_by(&buyer, KB, &mut board);
    let mut s = service(board);
    at(T0);
    assert_eq!(sign_in(&mut s, &bk, &buyer).0, 200);
    let path = format!("/inbox/posts/{}", hex(&id));

    let (status, _) = send(&mut s, request(None, "GET", &path, Value::Null));
    assert_eq!(status, 401, "no proof");
    let (status, why) = call(&mut s, &other, "GET", &path, Value::Null);
    assert_eq!(
        (status, why["refused"].as_str()),
        (401, Some("no session for this key"))
    );

    let r = request(
        Some(&bk),
        "POST",
        "/inbox/posts",
        json!({"id": hex(&id), "block": 7, "policy": policy_json(&policy())}),
    );
    assert_eq!(send(&mut s, r.clone()).0, 201);
    assert_eq!(send(&mut s, r).0, 401, "replayed");

    let stale = request(Some(&bk), "GET", &path, Value::Null);
    at(T0 + 500);
    assert_eq!(send(&mut s, stale).0, 401, "stale");

    let mut wrong_method = request(Some(&bk), "GET", &path, Value::Null);
    wrong_method.method = "POST".into();
    assert_eq!(send(&mut s, wrong_method).0, 401, "wrong method");
    let mut wrong_uri = request(Some(&bk), "GET", &path, Value::Null);
    wrong_uri.path = "/inbox/posts/0x00".into();
    assert_eq!(send(&mut s, wrong_uri).0, 401, "wrong URI");
}

/// A session for wallet A registers nothing of wallet B's, and reads none of
/// it; a post that does not name this inbox's key is refused.
#[test]
fn a_session_reaches_only_its_own_wallets_posts() {
    let (a, b) = (wallet(0xa1), wallet(0xb3));
    let (ka, kb) = (dpop_key(6), dpop_key(7));
    let mut board = FakeBoard(HashMap::new());
    let b_post = post_by(&b, KB, &mut board);
    let elsewhere = post_by(&a, [0x01; 32], &mut board);
    let mut s = service(board);
    at(T0);
    assert_eq!(sign_in(&mut s, &ka, &a).0, 200);
    let (status, why) = register(&mut s, &ka, &b_post);
    assert_eq!(
        (status, why["refused"].as_str()),
        (403, Some("the post's poster is not this session's wallet"))
    );
    let (status, why) = register(&mut s, &ka, &elsewhere);
    assert_eq!(
        (status, why["refused"].as_str()),
        (409, Some("the post does not name this inbox's key"))
    );
    assert_eq!(sign_in(&mut s, &kb, &b).0, 200);
    assert_eq!(register(&mut s, &kb, &b_post).0, 201);
    let path = format!("/inbox/posts/{}", hex(&b_post));
    assert_eq!(call(&mut s, &ka, "GET", &path, Value::Null).0, 403);
}

/// A challenge answers once, for the key it was issued to, before it expires.
#[test]
fn a_challenge_opens_one_session_for_its_own_key() {
    let buyer = wallet(0xb4);
    let (k1, k2) = (dpop_key(8), dpop_key(9));
    let mut s = service(FakeBoard(HashMap::new()));
    at(T0);
    let (_, c) = call(&mut s, &k1, "POST", "/inbox/challenge", Value::Null);
    let text = c["message"].as_str().unwrap().to_owned();
    assert!(text.contains(ORIGIN));
    let digest = keccak(
        &[
            format!("\x19Ethereum Signed Message:\n{}", text.len()).as_bytes(),
            text.as_bytes(),
        ]
        .concat(),
    );
    let sig = hex(&crate::sign(&buyer, digest).0);
    let answer = json!({"nonce": c["nonce"], "signature": sig});
    // Another key presents the first key's challenge and signature.
    assert_eq!(
        call(&mut s, &k2, "POST", "/inbox/session", answer.clone()).0,
        401
    );
    // Taken out by that attempt: the right key cannot use it now either.
    assert_eq!(call(&mut s, &k1, "POST", "/inbox/session", answer).0, 401);
    // Expired.
    let (_, c) = call(&mut s, &k1, "POST", "/inbox/challenge", Value::Null);
    at(T0 + CHALLENGE_SECONDS + 1);
    let answer = json!({"nonce": c["nonce"], "signature": sig});
    assert_eq!(call(&mut s, &k1, "POST", "/inbox/session", answer).0, 401);
}

/// `personal_sign` as wallets return it, with v as 27/28 or as 0/1.
#[test]
fn personal_sign_reads_both_forms_of_v() {
    let w = wallet(0xb5);
    let text = "hello";
    let digest = keccak(
        &[
            b"\x19Ethereum Signed Message:\n5".as_slice(),
            text.as_bytes(),
        ]
        .concat(),
    );
    let mut sig = crate::sign(&w, digest).0;
    assert_eq!(personal_signer(text, &sig), Some(address_of(&w)));
    sig[64] -= 27;
    assert_eq!(personal_signer(text, &sig), Some(address_of(&w)));
}

/// An EIP-712 encoder that reads only the typed-data JSON (no shared code
/// with `vault::authorization_digest`): the page's wallet signs exactly the
/// digest the vault and the token check.
fn eip712_digest(td: &Value) -> Hash {
    fn encode_type(td: &Value, name: &str) -> String {
        let fields: Vec<String> = td["types"][name]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| {
                format!(
                    "{} {}",
                    f["type"].as_str().unwrap(),
                    f["name"].as_str().unwrap()
                )
            })
            .collect();
        format!("{name}({})", fields.join(","))
    }
    fn word(ty: &str, v: &Value) -> Hash {
        match ty {
            "string" => keccak(v.as_str().unwrap().as_bytes()),
            "address" => {
                let mut out = [0; 32];
                out[12..].copy_from_slice(&unhex(v.as_str().unwrap()).unwrap());
                out
            }
            "bytes32" => unhex(v.as_str().unwrap()).unwrap().try_into().unwrap(),
            "uint256" => {
                let text = v
                    .as_str()
                    .map(str::to_owned)
                    .unwrap_or_else(|| v.to_string());
                U256::from_str_radix(&text, 10).unwrap().to_be_bytes::<32>()
            }
            other => panic!("type {other} not encoded here"),
        }
    }
    fn hash_struct(td: &Value, name: &str, data: &Value) -> Hash {
        let mut bytes = keccak(encode_type(td, name).as_bytes()).to_vec();
        for f in td["types"][name].as_array().unwrap() {
            let field = f["name"].as_str().unwrap();
            bytes.extend(word(f["type"].as_str().unwrap(), &data[field]));
        }
        keccak(&bytes)
    }
    let domain = hash_struct(td, "EIP712Domain", &td["domain"]);
    let message = hash_struct(td, td["primaryType"].as_str().unwrap(), &td["message"]);
    keccak(&[&[0x19, 0x01][..], &domain, &message].concat())
}

#[test]
fn the_typed_data_hashes_to_the_tokens_digest() {
    let buyer = wallet(0xb6);
    let o = order(&[1; 32], &buyer, 0xc9, 1_000, 3);
    let td = typed_data(&deployment(), &token(), &o).unwrap();
    assert_eq!(td["primaryType"], "ReceiveWithAuthorization");
    assert_eq!(
        eip712_digest(&td),
        vault::authorization_digest(&deployment(), &token(), &o).unwrap()
    );
}

/// The draft is the reference's `post` call for the buyer's terms, naming
/// this inbox; sent from the buyer's wallet, its post registers. Too short a
/// funding deadline is refused.
#[test]
fn a_draft_is_the_reference_post_call_naming_this_inbox() {
    let buyer = wallet(0xb7);
    let bk = dpop_key(10);
    let mut s = service(FakeBoard(HashMap::new()));
    at(T0);
    assert_eq!(sign_in(&mut s, &bk, &buyer).0, 200);
    let terms = json!({
        "policy": policy_json(&policy()),
        "statementBlake3": hex(&[6; 32]),
        "cap": PRICE.to_string(),
        "fundBy": T0 + 1800,
        "deliverBy": T0 + 4 * 3600,
    });
    let (status, d) = call(&mut s, &bk, "POST", "/inbox/draft", terms.clone());
    assert_eq!(status, 200, "{d}");
    let mut t = task(KB);
    t.salt = unhex(d["salt"].as_str().unwrap())
        .unwrap()
        .try_into()
        .unwrap();
    assert_eq!(d["data"], hex(&reference::post_call(&t)));
    assert_eq!(d["to"], hex(&BOARD));
    let id = reference::id(8453, BOARD, address_of(&buyer), &t);
    assert_eq!(d["id"], hex(&id));

    // The wallet sends it; the board's notice is the drafted task.
    let mut board = FakeBoard(HashMap::new());
    board.0.insert(
        (id, 7),
        PostedTask {
            id,
            poster: address_of(&buyer),
            vault: deployment().vault,
            task: t,
        },
    );
    s.posts_reader = Box::new(board);
    assert_eq!(register(&mut s, &bk, &id).0, 201);

    let mut short = terms;
    short["fundBy"] = json!(T0 + 600);
    assert_eq!(call(&mut s, &bk, "POST", "/inbox/draft", short).0, 400);
}
