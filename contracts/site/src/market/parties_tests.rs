//! proofs/commerce/Parties.lean's examples and mutant, replayed; the
//! roster's sources; and the prefetcher against a fake chain. Every
//! address here is synthetic: `n` is `0x` and `n` in 40 hex digits.
#![allow(clippy::unwrap_used, clippy::panic)]
use super::parties::*;
use super::prefetch::{Prefetch, says_cannot};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

fn a(n: u64) -> String {
    format!("0x{n:040x}")
}

fn agent(n: u64) -> Agent {
    Agent {
        address: a(n),
        file: format!("k{n}.address"),
    }
}

/// `roster`: published 1, 2, 3; authors 10, 11; agent key 20.
fn roster() -> Roster {
    Roster::new([a(1), a(2), a(3)], [a(10), a(11)], vec![agent(20)])
}

fn posted(n: u64) -> Seen {
    Seen::Posted { poster: a(n) }
}
fn funded(b: u64, s: u64) -> Seen {
    Seen::Funded {
        buyer: a(b),
        seller: a(s),
    }
}

/// `seen`.
fn seen() -> Vec<Seen> {
    vec![
        posted(1),
        posted(1),
        posted(10),
        posted(3),
        funded(10, 11),
        funded(1, 30),
        funded(1, 20),
        funded(1, 20),
        funded(3, 31),
    ]
}

#[test]
fn example_outsiders() {
    assert_eq!(
        outsiders(&roster(), &seen()),
        Outsiders {
            posters: vec![],
            buyers: vec![],
            sellers: vec![a(30), a(31)],
        }
    );
}

#[test]
fn example_agent() {
    assert_eq!(roster().classify(&a(20)), Role::Agent);
}

#[test]
fn mutant_authors_only_marks_an_agent_outside() {
    let m = outsiders_with(Classify::AUTHORS_ONLY, &roster(), &seen());
    assert_eq!(m.sellers, vec![a(30), a(20), a(31)]);
    assert_ne!(m, outsiders(&roster(), &seen()));
}

#[test]
fn outside_iff_unlisted_and_backed() {
    let r = roster();
    for n in [0, 1, 2, 3, 10, 11, 20, 30, 31, 99] {
        let x = a(n);
        assert_eq!(r.classify(&x) == Role::Outside, !r.listed(&x), "{n}");
        match r.classify(&x) {
            Role::Published => assert!(r.published.contains(&x)),
            Role::Author => assert!(r.authors.contains(&x)),
            Role::Agent => assert!(r.agents.iter().any(|g| g.address == x)),
            Role::Outside => {}
        }
    }
    // Case does not change a class.
    assert_eq!(
        r.classify(&a(20).to_ascii_uppercase().replace("0X", "0x")),
        Role::Agent
    );
}

#[test]
fn the_report_prints_prefixes_never_whole_addresses() {
    let text = report(&roster(), &seen());
    for n in [1, 3, 10, 11, 20, 30, 31] {
        assert!(!text.contains(&a(n)[2..]), "{n} printed whole:\n{text}");
    }
    assert!(
        text.contains("outside: posters [], buyers [], sellers [\"00000000…\", \"00000000…\"]"),
        "{text}"
    );
    assert!(text.contains("sellers: 5 events"), "{text}");
}

#[test]
fn a_filtered_index_has_no_parties_to_read() {
    let mut index = small_index();
    assert_eq!(super::parties::seen(&index).unwrap(), vec![funded(10, 30)]);
    index.filtered = true;
    assert!(super::parties::seen(&index).is_err());
}

// ---- The roster's sources -------------------------------------------------------

struct Dir(PathBuf);
impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("qed-parties-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        Dir(d)
    }
    fn put(&self, rel: &str, text: &str) {
        let p = self.0.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    }
}
impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn every_address_file_under_the_directory_is_an_agent_key() {
    let d = Dir::new("agents");
    d.put("a/keys.address", &format!("{}\n", a(20)));
    d.put("b/c/seller.keys.address", &a(21)[2..].to_ascii_uppercase());
    d.put("b/keys", "secret material is never read");
    d.put("b/notes.txt", &a(22));
    let found = agents_under(&d.0).unwrap();
    let got: Vec<(String, String)> = found
        .iter()
        .map(|g| (g.address.clone(), g.file.clone()))
        .collect();
    assert_eq!(
        got,
        vec![
            (
                a(20),
                Path::new("a").join("keys.address").display().to_string()
            ),
            (
                a(21),
                Path::new("b")
                    .join("c")
                    .join("seller.keys.address")
                    .display()
                    .to_string()
            ),
        ]
    );
    // A key made after the roster: missing, so `market-parties` refuses.
    let r = Roster::new([a(1)], [a(10)], vec![found[0].clone()]);
    assert_eq!(missing(&r, &found), vec![found[1].clone()]);
    assert!(missing(&Roster::new([a(1)], [a(10)], found.clone()), &found).is_empty());
}

#[test]
fn an_address_file_that_is_not_one_address_is_an_error() {
    let d = Dir::new("bad");
    d.put("x.address", "0x1234");
    assert!(
        agents_under(&d.0)
            .unwrap_err()
            .to_string()
            .contains("not one address")
    );
}

#[test]
fn private_files_are_never_written_inside_a_repository() {
    let d = Dir::new("repo");
    std::fs::create_dir_all(d.0.join(".git")).unwrap();
    let inside = d.0.join("input").join("roster.json");
    assert!(inside_repository(&inside));
    assert!(write_private(&inside, b"{}").is_err());
    assert!(!inside.exists());
    let o = Dir::new("outside");
    let file = o.0.join("roster.json");
    if !inside_repository(&file) {
        write_private(&file, b"{}").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                std::fs::metadata(&file).unwrap().permissions().mode() & 0o777,
                0o600
            );
        }
    }
}

// ---- The prefetcher -------------------------------------------------------------

/// A fake chain of blocks 0 to 99. Endpoint `slow` refuses every call
/// (a rate limit); endpoint `narrow` serves at most 4 blocks per
/// `eth_getLogs`, refusing more as the Base endpoint of 2026-11-28 did.
/// A window's logs are its block numbers.
fn fake(url: &str, method: &str, params: Value) -> crate::Res<Value> {
    match (url, method) {
        ("slow", _) => Err(format!(
            "{method}: {{\"code\":-32011,\"message\":\"request limit reached\"}}"
        )
        .into()),
        (_, "eth_blockNumber") => Ok(json!("0x63")),
        ("narrow", "eth_getLogs") => {
            let f = &params[0];
            let q = |k: &str| {
                u64::from_str_radix(f[k].as_str().unwrap().trim_start_matches("0x"), 16).unwrap()
            };
            let (from, to) = (q("fromBlock"), q("toBlock"));
            if to - from + 1 > 4 {
                return Err(r#"eth_getLogs: {"code":-32614,"message":"eth_getLogs is limited to a 4 range"}"#.into());
            }
            Ok(Value::Array((from..=to).map(|b| json!(b)).collect()))
        }
        _ => Err("unexpected".into()),
    }
}

fn windows(range: u64, head: u64) -> Vec<(u64, u64)> {
    let mut out = vec![];
    let mut s = 0;
    while s <= head {
        let e = head.min(s + range - 1);
        out.push((s, e));
        s = e + 1;
    }
    out
}

#[test]
fn prefetched_windows_are_the_windows_scan_asks_for_in_its_order() {
    let send = fake;
    let mut p = Prefetch::new(vec!["slow".into(), "narrow".into()], 10, &send);
    p.pace = 0;
    assert_eq!(p.call("eth_blockNumber", json!([])).unwrap(), json!("0x63"));
    let filter = json!([{"address": ["0xb"], "fromBlock": "0x0", "toBlock": "0x9"}]);
    let mut all = vec![];
    for (from, to) in windows(10, 99) {
        let mut f = filter.clone();
        f[0]["fromBlock"] = json!(format!("0x{from:x}"));
        f[0]["toBlock"] = json!(format!("0x{to:x}"));
        let got = p.call("eth_getLogs", f).unwrap();
        assert_eq!(
            got,
            Value::Array((from..=to).map(|b| json!(b)).collect()),
            "{from}-{to}"
        );
        all.extend(got.as_array().unwrap().clone());
    }
    assert_eq!(all.len(), 100);
}

#[test]
fn a_range_no_endpoint_serves_whole_is_split_and_joined() {
    assert!(says_cannot("eth_getLogs is limited to a 200 range"));
    let send = fake;
    let p = Prefetch::new(vec!["narrow".into()], 50, &send);
    let mut p = p;
    p.pace = 0;
    let got = p
        .call(
            "eth_getLogs",
            json!([{"address": ["0xb"], "fromBlock": "0x0", "toBlock": "0x31"}]),
        )
        .unwrap();
    assert_eq!(got, Value::Array((0..=49).map(|b| json!(b)).collect()));
}

fn small_index() -> super::Index {
    use super::{Event, Index, Logged, SCHEMA, ScanNote};
    Index {
        schema: SCHEMA.into(),
        chain_id: 8453,
        board: a(5),
        vaults: vec![a(6)],
        cursor: 1,
        cursor_hash: "0x01".into(),
        cursor_time: 0,
        filtered: false,
        scan: ScanNote {
            kind: "full".into(),
            why: None,
            from: 0,
            to: 1,
            calls: 0,
        },
        events: vec![Logged {
            block: 1,
            log_index: 0,
            transaction: "0x02".into(),
            contract: a(6),
            sent_by: None,
            event: Event::Funded {
                digest: "0x03".into(),
                buyer: a(10),
                seller: a(30),
                asset: a(7),
                amount: "1".into(),
                payee_key: "0x04".into(),
                terms: None,
            },
        }],
    }
}
