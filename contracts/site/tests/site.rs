//! The built site, checked as files: the cards against the A2A schema and
//! the proto's required fields, the signature, every page for outside
//! references and for strings that must not be published, the values
//! against the inputs, the receipts against the snapshot, and the decoder's
//! test logs against the Rust reference.
use nucleus_site::{
    AUTHORS_ONLY, BINDING, CARD_PATH, Counterparties, EXAMPLE_NODE, Input, JWKS_PATH, Options,
    POSSESSION_EXTENSION, SELLER_CARD_PATH, SETTLEMENT_EXTENSION, SPEC_PATH, apex, apex_path, card,
    card_violations, elide_counterparties,
    ledger::{LedgerInput, Snapshot},
    live, published, schema, serving, signing, site,
};
use p256::ecdsa::SigningKey;
use serde_json::{Value, json};
use std::path::Path;

const SITE: &str = "https://qed.example.test";

fn repository() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}
fn input() -> Input {
    Input::read(Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/input/arbitrum-sepolia.json"
    )))
    .unwrap()
}
fn ledger() -> (LedgerInput, Snapshot) {
    let dir = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/input"));
    (
        LedgerInput::read(&dir.join("ledger.json")).unwrap(),
        Snapshot::read(&dir.join("ledger.snapshot.json")).unwrap(),
    )
}
/// A key for tests only; the real one is a file outside the repository.
fn test_key() -> SigningKey {
    SigningKey::from_slice(&[7u8; 32]).unwrap()
}
fn built_with(input: &Input, url: Option<&str>, signed: bool) -> Vec<(String, Vec<u8>)> {
    let (l, s) = ledger();
    let key = test_key();
    let options = Options {
        site_url: url,
        ledger: Some((&l, &s)),
        card_key: signed.then_some(&key),
        source_commit: Some("0123456789ab"),
    };
    site(input, repository(), &options).unwrap()
}
fn built(input: &Input, url: Option<&str>) -> Vec<(String, Vec<u8>)> {
    built_with(input, url, true)
}
fn file<'a>(files: &'a [(String, Vec<u8>)], name: &str) -> &'a str {
    std::str::from_utf8(
        &files
            .iter()
            .find(|(path, _)| path == name)
            .unwrap_or_else(|| panic!("{name} not built"))
            .1,
    )
    .unwrap()
}
fn html_files(files: &[(String, Vec<u8>)]) -> Vec<(String, String)> {
    files
        .iter()
        .filter(|(p, _)| p.ends_with(".html"))
        .map(|(p, b)| (p.clone(), String::from_utf8(b.clone()).unwrap()))
        .collect()
}

/// Strings no built file may contain. Only generic needles are written
/// here: home-directory prefixes. Names specific to whoever builds the site
/// (a login name, a person's name, internal hosts or projects) are never
/// written into the tree; they are passed at run time in
/// `NUCLEUS_SITE_FORBIDDEN`, comma-separated. Without it the generic checks
/// still run, and the test says that no specific needles were supplied.
fn forbidden() -> Vec<String> {
    let mut list = vec!["/Users/".to_owned(), "/home/".to_owned()];
    match std::env::var("NUCLEUS_SITE_FORBIDDEN") {
        Ok(more) => {
            let specific: Vec<String> = more
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .collect();
            eprintln!(
                "forbidden strings: 2 generic and {} supplied in NUCLEUS_SITE_FORBIDDEN",
                specific.len()
            );
            list.extend(specific);
        }
        Err(_) => eprintln!(
            "forbidden strings: 2 generic only; NUCLEUS_SITE_FORBIDDEN not supplied, so no name specific to this builder was checked"
        ),
    }
    list
}
fn leaks(text: &str, forbidden: &[String]) -> Vec<String> {
    let lower = text.to_lowercase();
    forbidden
        .iter()
        .filter(|needle| lower.contains(&needle.to_lowercase()))
        .cloned()
        .collect()
}

#[test]
fn the_card_fits_the_schema_and_the_protos_required_fields() {
    let input = input();
    let bundle = schema::Bundle::vendored();
    let good = card(&input, Some(SITE));
    assert_eq!(bundle.check("AgentCard", &good), vec![]);
    assert_eq!(card_violations(&good), Vec::<String>::new());
    let mut broken = good.clone();
    broken.as_object_mut().unwrap().remove("skills");
    assert!(!card_violations(&broken).is_empty());
    // The served card, signed, still fits.
    let files = built(&input, Some(SITE));
    let served: Value = serde_json::from_str(file(&files, CARD_PATH)).unwrap();
    assert_eq!(card_violations(&served), Vec::<String>::new());
}

#[test]
fn the_card_is_signed_per_a2a_and_a_changed_card_or_another_key_fails() {
    let files = built(&input(), Some(SITE));
    let card: Value = serde_json::from_str(file(&files, CARD_PATH)).unwrap();
    let jwks: Value = serde_json::from_str(file(&files, JWKS_PATH)).unwrap();
    let kid = signing::verify(&card, &jwks).unwrap();
    assert_eq!(kid, signing::thumbprint(test_key().verifying_key()));
    // The protected header carries what A2A 1.0.1 §8.4.2 asks for.
    use base64::Engine;
    let protected = card["signatures"][0]["protected"].as_str().unwrap();
    let header: Value = serde_json::from_slice(
        &base64::engine::general_purpose::URL_SAFE_NO_PAD
            .decode(protected)
            .unwrap(),
    )
    .unwrap();
    assert_eq!(header["alg"], "ES256");
    assert_eq!(header["typ"], "JOSE");
    assert_eq!(header["jku"], format!("{SITE}/{JWKS_PATH}"));
    // Red: a changed description fails; so does a JWKS of another key.
    let mut changed = card.clone();
    changed["description"] = json!("something else");
    assert!(signing::verify(&changed, &jwks).is_err());
    let other = SigningKey::from_slice(&[9u8; 32]).unwrap();
    assert!(signing::verify(&card, &signing::jwks(other.verifying_key())).is_err());
    // No default-valued field is left in the card (§8.4.1).
    assert_eq!(
        signing::strip_defaults(&card).get("capabilities"),
        card.get("capabilities")
    );
    // Unsigned builds serve no JWKS.
    let unsigned = built_with(&input(), Some(SITE), false);
    assert!(!unsigned.iter().any(|(p, _)| p == JWKS_PATH));
    let card: Value = serde_json::from_str(file(&unsigned, CARD_PATH)).unwrap();
    assert!(card.get("signatures").is_none());
}

#[test]
fn the_card_is_served_at_the_well_known_path_and_claims_no_a2a_interface() {
    let files = built(&input(), Some(SITE));
    assert_eq!(CARD_PATH, ".well-known/agent-card.json");
    assert_eq!(file(&files, CARD_PATH), file(&files, "agent-card.json"));
    let card: Value = serde_json::from_str(file(&files, CARD_PATH)).unwrap();
    assert_eq!(card["supportedInterfaces"], json!([]));
    assert_eq!(
        card["capabilities"]["extensions"][0]["uri"],
        SETTLEMENT_EXTENSION
    );
    assert!(card["description"].as_str().unwrap().contains(BINDING));
    assert_eq!(card["documentationUrl"], format!("{SITE}/"));
    for skill in card["skills"].as_array().unwrap() {
        assert!(
            skill["description"]
                .as_str()
                .unwrap()
                .contains("This is not an A2A operation")
        );
    }
}

#[test]
fn the_example_seller_card_is_the_one_the_seller_software_serves_and_names_an_iroh_interface() {
    let files = built(&input(), Some(SITE));
    let card: Value = serde_json::from_str(file(&files, SELLER_CARD_PATH)).unwrap();
    assert_eq!(
        card,
        nucleus_a2a_iroh_card::card(
            EXAMPLE_NODE,
            card["name"].as_str().unwrap(),
            card["description"].as_str().unwrap(),
            card["version"].as_str().unwrap(),
        )
    );
    assert_eq!(card_violations(&card), Vec::<String>::new());
    assert_eq!(card["supportedInterfaces"][0]["protocolBinding"], BINDING);
    let required: Vec<&str> = card["capabilities"]["extensions"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|e| e["required"] == true)
        .filter_map(|e| e["uri"].as_str())
        .collect();
    assert!(required.contains(&POSSESSION_EXTENSION));
}

#[test]
fn every_extension_identifier_has_a_document_for_the_apex_host() {
    let files = apex(repository(), Some(SITE)).unwrap();
    for uri in [BINDING, POSSESSION_EXTENSION, SETTLEMENT_EXTENSION] {
        let path = format!("{}/index.html", apex_path(uri).unwrap());
        let page = file(&files, &path);
        assert!(!page.contains("<script"), "{path}");
    }
    let page = nucleus_site::docs::spec_page("# t\n\n<script>alert(1)</script>\n", "t").unwrap();
    assert!(!page.contains("<script>"));
}

#[test]
fn every_document_has_html_and_markdown_and_the_markdown_says_the_same_facts() {
    let files = built(&input(), Some(SITE));
    let docs: Vec<String> = files
        .iter()
        .filter(|(p, _)| p.ends_with("index.html"))
        .map(|(p, _)| p.trim_end_matches("index.html").to_owned())
        .collect();
    assert!(docs.len() >= 8 + 16, "{} documents", docs.len());
    for d in &docs {
        let md = file(&files, &format!("{d}index.md"));
        assert!(md.starts_with("# "), "{d}");
        if !d.starts_with("protocol/a2a-iroh-binding") {
            // Outside code fences: a `<` in a fenced Lean statement is text.
            let prose: String = md.split("```").step_by(2).collect::<Vec<_>>().join("");
            assert!(!prose.contains("<"), "{d}: markup in Markdown");
        }
    }
    let home = file(&files, "index.md");
    for fact in [
        "A party other than the authors has settled through these contracts:",
        "Unaudited.",
        "Don't trust this explanation. Ask your agent.",
        CARD_PATH,
    ] {
        assert!(home.contains(fact), "{fact}");
    }
}

#[test]
fn the_serving_table_the_caddy_block_and_the_preview_agree_and_check_live_finds_a_difference() {
    for path in [
        CARD_PATH,
        "agent-card.json",
        JWKS_PATH,
        SELLER_CARD_PATH,
        "deployment.json",
        "receipts/index.json",
        "receipts/0xab.json",
        "artifacts/ab.bin",
    ] {
        assert!(
            serving::headers(path, true).contains(&("access-control-allow-origin", "*")),
            "{path}"
        );
    }
    for path in [
        "",
        "index.html",
        "protocol/index.html",
        SPEC_PATH,
        "abi/NucleusBoard.json",
        "qed.js",
    ] {
        assert!(
            !serving::headers(path, true)
                .iter()
                .any(|(n, _)| *n == "access-control-allow-origin"),
            "{path}"
        );
    }
    assert!(serving::headers("", true).contains(&("vary", "Accept, Accept-Encoding")));
    assert!(serving::varies_on_accept("Accept, Accept-Encoding"));
    assert!(serving::varies_on_accept("accept-encoding, Accept"));
    // The substring test this replaced passed on encoding alone.
    assert!(!serving::varies_on_accept("Accept-Encoding"));
    assert_eq!(
        serving::cache_control("artifacts/ab.bin"),
        "public, max-age=31536000, immutable"
    );
    assert_eq!(
        serving::media_type("protocol/index.md"),
        "text/markdown; charset=utf-8"
    );
    let caddy = serving::caddy("qed.example.test", "/srv/qed");
    // Caddy applies an unconditional header directive after the matched
    // ones, so Cache-Control is set only through disjoint matchers: the
    // live host served every artifact for 300 s until this was found.
    let unconditional = caddy
        .split("\theader {\n")
        .nth(1)
        .and_then(|r| r.split("\t}\n").next())
        .unwrap();
    assert!(!unconditional.contains("Cache-Control"), "{unconditional}");
    let (served, errors) = caddy.split_once("\thandle_errors 404 {\n").unwrap();
    assert_eq!(served.matches("Cache-Control \"").count(), 3);
    // The not-found page: HTML, never cached past the next release, and
    // the site's own file rather than Caddy's empty body.
    for present in [
        "rewrite * /404.html",
        "header Content-Type \"text/html; charset=utf-8\"",
        "header Cache-Control \"no-cache\"",
        "header Vary \"Accept, Accept-Encoding\"",
        "header -Server",
        "status 404",
    ] {
        assert!(errors.contains(present), "{present}");
    }
    assert!(caddy.contains("\tencode zstd gzip {\n"));
    // One value per line: `caddy validate` refused several on one line
    // ("malformed header matcher: expected both field and value").
    for media in serving::COMPRESSED {
        assert!(caddy.contains(&format!("\t\t\theader Content-Type {media}\n")));
    }
    assert!(!caddy.contains("header Content-Type text/* "));
    // Every type the site serves is compressible: Caddy's default list
    // left out NDJSON and octet-stream statements.
    for path in [
        "", "a.md", "a.json", "a.css", "a.js", "a.txt", "a.xml", "a.wasm", "a.ndjson", "a.v2",
        "a.bin",
    ] {
        let media = serving::media_type(path);
        assert!(
            serving::COMPRESSED
                .iter()
                .any(|p| media.starts_with(p.trim_end_matches('*'))),
            "{path} {media}"
        );
    }
    assert!(caddy.contains("@cache_short not path /abi/* /artifacts/* /statements/*\n"));
    assert_eq!(
        serving::cache_control("statements/ab.v2"),
        serving::cache_control("artifacts/ab.bin")
    );
    for absent in ["reverse_proxy", "browse", "templates", "php"] {
        assert!(!caddy.contains(absent), "{absent}");
    }
    for present in [
        "header_regexp Accept (?i)text/markdown",
        "file {path}/index.md",
        "try_files {path} {path}/index.html",
        "Vary \"Accept, Accept-Encoding\"",
        "/receipts/*",
        "/artifacts/*",
    ] {
        assert!(caddy.contains(present), "{present}");
    }

    let root = std::env::temp_dir().join(format!("nucleus-site-live-{}", std::process::id()));
    let served = root.join("served");
    let other = root.join("other");
    for dir in [&served, &other] {
        for (path, bytes) in built(&input(), Some(SITE)) {
            let target = dir.join(&path);
            std::fs::create_dir_all(target.parent().unwrap()).unwrap();
            std::fs::write(target, bytes).unwrap();
        }
    }
    std::fs::write(other.join("deployment.json"), b"{}\n").unwrap();
    std::fs::write(other.join("protocol/index.md"), b"# other\n").unwrap();
    // The host rewrites /status between releases; the preview serves a
    // refreshed page, as Caddy does once the reader has run.
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let (fresh_html, fresh_md) = refreshed_status(now - 60);
    std::fs::write(served.join("status/index.html"), &fresh_html).unwrap();
    std::fs::write(served.join("status/index.md"), &fresh_md).unwrap();
    let (market_html, market_md) = refreshed_market(now - 60);
    std::fs::write(served.join("market/index.html"), &market_html).unwrap();
    std::fs::write(served.join("market/index.md"), &market_md).unwrap();
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let base = format!("http://{}", listener.local_addr().unwrap());
    let dir = served.clone();
    std::thread::spawn(move || {
        let _ = nucleus_site::preview::serve_on(&dir, listener);
    });
    assert_eq!(live::check(&base, &served).unwrap(), Vec::new());
    let findings = live::check(&base, &other).unwrap();
    let paths: Vec<&str> = findings.iter().map(|(p, _)| p.as_str()).collect();
    assert_eq!(paths, ["/deployment.json", "/protocol"], "{findings:?}");
    // Red: a page whose values are three days old: the one finding is its
    // age (check-live did not fetch /status before). Until 2026-11-25 this
    // served the build's page, which was old only while the committed
    // snapshot was.
    let (old_html, old_md) = refreshed_status(now - 3 * 86_400);
    std::fs::write(served.join("status/index.html"), &old_html).unwrap();
    std::fs::write(served.join("status/index.md"), &old_md).unwrap();
    let stale = live::check(&base, &other).unwrap();
    let stale: Vec<&(String, String)> = stale.iter().filter(|(p, _)| p == "/status").collect();
    assert_eq!(stale.len(), 1, "{stale:?}");
    assert!(
        stale[0].1.contains("minutes old; the limit is 30"),
        "{stale:?}"
    );
    assert!(live::check("http://localhost:1", &served).is_err());
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn nothing_generated_names_the_builder_or_the_private_workspace() {
    let forbidden = forbidden();
    for url in [None, Some(SITE)] {
        let all = built(&input(), url)
            .into_iter()
            .chain(apex(repository(), url).unwrap());
        for (path, bytes) in all {
            let text = String::from_utf8_lossy(&bytes);
            assert_eq!(leaks(&text, &forbidden), Vec::<String>::new(), "{path}");
        }
    }
    // The scanner fires on a generic needle, and on one supplied at run time.
    assert_eq!(leaks("see /Users/someone/x", &forbidden), vec!["/Users/"]);
    assert_eq!(
        leaks("as Example-Needle", &["example-needle".to_owned()]).len(),
        1
    );
}

/// With `discloseAuthorAddresses` off (the default), none of the authors'
/// wallet addresses appears anywhere as the authors': not in the card,
/// `deployment.json`, `/verify`, the ledger index or its live-board data,
/// and no role label or per-receipt counterparty note is published. The
/// buyer and seller inside a receipt, and on that receipt's own page, are
/// chain data read from the settle transaction and stay. Turning the input
/// on puts them back, which is what makes this test able to fail.
#[test]
fn author_addresses_are_not_named_unless_the_input_says_so() {
    let mut i = input();
    assert!(
        !i.disclose_author_addresses,
        "the input should default to off"
    );
    // A synthetic wallet, so the test does not depend on the real list,
    // which a published copy of this input carries empty.
    i.our_addresses.push(nucleus_site::Named {
        role: "Synthetic author wallet (test only)".into(),
        address: "0xd15c105ed0d15c105ed0d15c105ed0d15c105ed0".into(),
    });
    let chain_data =
        |path: &str| path.starts_with("receipts/0x") || path.starts_with("transactions/0x");
    let labelled = |files: &[(String, Vec<u8>)], i: &Input| -> Vec<String> {
        let mut found = Vec::new();
        for (path, bytes) in files {
            if path.starts_with("assets/") || path.ends_with(".js") || path.ends_with(".bin") {
                continue;
            }
            let text = String::from_utf8_lossy(bytes).to_lowercase();
            for named in &i.our_addresses {
                let address = named.address.to_lowercase();
                let bare = address.trim_start_matches("0x");
                if !chain_data(path) && text.contains(bare) {
                    found.push(format!("{path}: {}", named.address));
                }
                // Role labels from the input ("Vault treasury (a test key)"),
                // not single protocol words like "Seller".
                if named.role.contains(' ') && text.contains(&named.role.to_lowercase()) {
                    found.push(format!("{path}: role {:?}", named.role));
                }
            }
            if text.contains("\"counterparties\":\"buyer") || text.contains("keys were both held") {
                found.push(format!("{path}: per-receipt counterparty note"));
            }
        }
        found
    };
    let off = built(&i, Some(SITE));
    assert_eq!(labelled(&off, &i), Vec::<String>::new());
    assert!(
        file(&off, "index.html").contains("A party other than the authors has settled"),
        "the general statement stays"
    );
    i.disclose_author_addresses = true;
    let on = built(&i, Some(SITE));
    assert!(
        !labelled(&on, &i).is_empty(),
        "with disclosure on, the treasury and the live board's list name the authors' addresses"
    );
}

/// The main-network bounty: its page states the offer from the input, the
/// card and `deployment.json` carry the deployment, and the main-network
/// treasury is named nowhere unless author addresses are disclosed.
#[test]
fn the_bounty_page_states_the_input_and_names_no_mainnet_treasury() {
    let i = input();
    let m = i
        .mainnet
        .clone()
        .expect("the input carries a mainnet bounty");
    let treasury = m.vault.treasury.to_lowercase();
    let bare = treasury.trim_start_matches("0x").to_owned();
    let files = built(&i, Some(SITE));
    let page = file(&files, "bounty/index.html");
    let price = nucleus_site::amount(m.bounty.current().price, m.token.decimals);
    let receives = nucleus_site::amount(m.seller_receives(), m.token.decimals);
    assert_eq!(receives, "0.9975", "round r1: 1 USDC less 25 basis points");
    // Round 1 stays on the page as history, with its own price.
    assert!(page.contains("25 USDC"), "round 1 in the rounds table");
    for needle in [
        format!("{price} {}", m.token.name),
        format!("{receives} {}", m.token.name),
        m.board.address.clone(),
        m.vault.address.clone(),
        m.treasury_kind.clone(),
    ] {
        assert!(page.contains(&needle), "bounty page lacks {needle}");
    }
    // Reachable from every page: the index's Participate, which links it.
    assert!(file(&files, "index.html").contains("href=\"/participate\""));
    assert!(file(&files, "participate/index.html").contains("href=\"/bounty\""));
    let deployment: Value = serde_json::from_str(file(&files, "deployment.json")).unwrap();
    assert_eq!(deployment["mainnet"]["board"]["address"], m.board.address);
    assert!(deployment["mainnet"]["vault"].get("treasury").is_none());
    // A published copy of the input carries the zero address in place of
    // the treasury, and forty zeros occur in receipts as ordinary chain data,
    // so the scan applies to a real treasury only (as for the test vault's).
    // Found 2026-11-13: the public tree's CI would have failed here.
    let redacted = bare.bytes().all(|b| b == b'0');
    for (path, bytes) in &files {
        if redacted || path.ends_with(".bin") {
            continue;
        }
        let text = String::from_utf8_lossy(bytes).to_lowercase();
        assert!(!text.contains(&bare), "{path} names the mainnet treasury");
    }
}

#[test]
fn no_page_loads_anything_from_another_site() {
    let files = built(&input(), Some(SITE));
    for (path, html) in html_files(&files) {
        assert_eq!(
            serving::fetching_markers(&html),
            Vec::<String>::new(),
            "{path}"
        );
        assert!(!html.contains("<script>"), "{path}: inline script");
        assert!(!html.contains("<style"), "{path}: inline style");
    }
    let js = file(&files, "qed.js");
    // Seven network calls: the live list's check and the status page's
    // balance reads, each to the endpoint the reader sees and can edit; the
    // live list's market index (/market/market.json, since 2026-11-25), a
    // fixed path on this site, without credentials; the two
    // checkers' (/verify, /visits), only to paths on this site (each guard
    // refuses anything else, and the checker pages' CSP admits only 'self');
    // the visit beacon and the /visits table, each to one fixed path on
    // this site, without credentials; and the inbox pages' calls (/post/wallet,
    // /desk), only to paths under /inbox/ on this site (the guard refuses
    // anything else), without credentials, each with a DPoP proof.
    assert_eq!(js.matches("fetch(").count(), 8);
    assert_eq!(js.matches("return fetch(path, init);").count(), 1);
    assert!(js.contains("if (path.indexOf(\"/inbox/\") !== 0) return Promise.reject("));
    assert!(js.contains("credentials: \"omit\", headers: { \"DPoP\": dpop }"));
    assert_eq!(js.matches("fetch(\"/market/market.json\", {").count(), 1);
    assert_eq!(js.matches("fetch(\"/analytics/beacon\", {").count(), 1);
    assert_eq!(js.matches("fetch(\"/analytics/published\", {").count(), 1);
    assert_eq!(js.matches("credentials: \"omit\"").count(), 6);
    assert!(!js.contains("document.cookie"));
    assert_eq!(js.matches("await fetch(url, {").count(), 3);
    assert_eq!(js.matches("return fetch(url, {").count(), 1);
    assert!(js.contains("var url = document.getElementById(\"status-rpc\").value.trim();"));
    assert_eq!(
        js.matches(
            "if (!/^\\/[^\\/\\\\]/.test(url)) throw new Error(url + \": not a path on this site\");\n    var response = await fetch(url, { credentials: \"omit\" });"
        )
        .count()
            + js.matches(
                "if (!/^\\/[^\\/\\\\]/.test(url)) throw new Error(url + \": not a path on this site\");\n      var response = await fetch(url, { credentials: \"omit\" });"
            )
            .count(),
        2,
        "each checker's fetch is guarded"
    );
    for never in [
        "sendBeacon",
        "XMLHttpRequest",
        "WebSocket",
        "EventSource",
        "document.cookie",
        "sessionStorage",
        "eval(",
    ] {
        assert!(!js.contains(never), "{never}");
    }
    // One stored value, by owner decision (2026-11-14, the "first visit
    // today" bit is kept in the browser; 2026-11-18, at most one beacon per
    // label per UTC day): today's UTC date and the labels sent today, under
    // one key, read once and written once, and written before the beacon is
    // sent. If storage throws, nothing is sent (fail closed).
    assert_eq!(js.matches("localStorage").count(), 2);
    assert_eq!(
        js.matches("localStorage.getItem(\"qed-beacon-day\")")
            .count(),
        1
    );
    assert_eq!(
        js.matches("localStorage.setItem(\"qed-beacon-day\", today + \" \" + sent.join(\" \"))")
            .count(),
        1
    );
    assert!(js.contains("var today = new Date().toISOString().slice(0, 10);"));
    let beacon = js
        .split("(function beacon() {")
        .nth(1)
        .and_then(|b| b.split("})();").next())
        .expect("the beacon");
    let at = |needle: &str| beacon.find(needle).unwrap_or(usize::MAX);
    assert!(at("if (sent.indexOf(label) >= 0) return;") < at("localStorage.setItem("));
    assert!(at("localStorage.setItem(") < at("} catch (error) { return;"));
    assert!(at("} catch (error) { return;") < at("fetch(\"/analytics/beacon\""));
    assert_eq!(beacon.matches("return").count(), 3, "no other way out");
    let css = file(&files, "qed.css");
    assert!(!css.contains("@import") && !css.contains("url("));
    // The scanner fires.
    assert!(
        !serving::fetching_markers("<script src=\"https://cdn.example/x.js\"></script>").is_empty()
    );
}

#[test]
fn the_receipts_are_the_snapshot_and_their_artifacts_hash_to_the_vaults_record() {
    let input = input();
    let files = built(&input, Some(SITE));
    let (_, snap) = ledger();
    assert!(snap.receipts().len() >= 16);
    for receipt in snap.receipts() {
        let id = receipt["id"].as_str().unwrap();
        let served = file(&files, &format!("receipts/{id}.json"));
        // Served as the snapshot, less what the input does not disclose.
        // Plus `acceptance`: the buyer's policy and statement, each tied to
        // the chain by a hash checked here.
        let mut published = elide_counterparties(receipt, input.disclose_author_addresses);
        let acceptance = snap
            .acceptance(receipt)
            .expect("every settled order's policy and statement are published");
        assert_eq!(acceptance["policyHashesTo"], receipt["order"]["policyHash"]);
        let statement_sha = acceptance["statement"]["sha256"].as_str().unwrap();
        assert_eq!(acceptance["policy"]["statementSha256"], statement_sha);
        let statement_url = acceptance["statement"]["url"].as_str().unwrap();
        let statement = &files
            .iter()
            .find(|(p, _)| format!("/{p}") == statement_url)
            .unwrap()
            .1;
        assert_eq!(
            nucleus_site::hex(<sha2::Sha256 as sha2::Digest>::digest(statement).as_slice()),
            statement_sha
        );
        published["acceptance"] = acceptance;
        assert_eq!(served, format!("{}\n", signing::jcs(&published).unwrap()));
        let k = receipt["artifact"]["keccak256"].as_str().unwrap();
        assert_eq!(receipt["artifact"]["recordedByVault"], k);
        assert_eq!(receipt["artifact"]["inSettledLog"], k);
        let bytes = &files
            .iter()
            .find(|(p, _)| *p == format!("artifacts/{}.bin", &k[2..]))
            .unwrap()
            .1;
        assert_eq!(
            format!(
                "0x{}",
                nucleus_site::hex(alloy_primitives::keccak256(bytes).as_slice())
            ),
            k
        );
        assert_eq!(receipt["asserted"]["assertedBy"], "authors");
        assert_eq!(
            receipt["settlement"]["transaction"].as_str().unwrap().len(),
            66
        );
        assert!(!receipt["funding"].is_null(), "{id}: funding not found");
        let html = file(&files, &format!("transactions/{id}/index.html"));
        assert!(html.contains(id));
    }
    // Seven settlements were in real money, all on Base (the second-form
    // vault, the first relayed trade on the third-form vault, the first
    // trade on the vault of the reproducible programs, and the bounty's four
    // tasks settled by a seller the authors do not know, 2026-11-25); the
    // rest were in test tokens.
    let real: Vec<_> = snap
        .receipts()
        .iter()
        .filter(|r| !r["asserted"]["realMoney"].is_null())
        .collect();
    assert_eq!(real.len(), 7);
    assert!(real.iter().all(|r| r["network"]["chainId"] == 8453));
}

#[test]
fn the_values_on_the_pages_are_the_inputs() {
    let input = input();
    let files = built(&input, Some(SITE));
    let verify = file(&files, "verify/index.html");
    for value in [
        &input.board.code_keccak,
        &input.vault.code_keccak,
        &input.registry.code_keccak,
        &input.verifier.code_keccak,
    ] {
        assert!(verify.contains(value.trim_start_matches("0x")), "{value}");
    }
    // The treasury is one of the authors' keys: listed only on request. A
    // published copy of the input carries the zero address in its place, and
    // a run of forty zeros is not a distinctive string, so the check applies
    // to a real treasury only.
    let redacted = input.vault.treasury == "0x0000000000000000000000000000000000000000";
    if !redacted {
        assert_eq!(
            verify.contains(input.vault.treasury.trim_start_matches("0x")),
            input.disclose_author_addresses
        );
    }
    for program in published(&input, repository()).unwrap() {
        assert!(verify.contains(&program.sha256));
        assert!(verify.contains(&program.image_id));
    }
    let deployment: Value = serde_json::from_str(file(&files, "deployment.json")).unwrap();
    assert_eq!(deployment["vault"]["address"], input.vault.address);
}

#[test]
fn the_decoders_test_logs_are_published_and_embedded_for_the_ledger_page() {
    let input = input();
    let files = built(&input, Some(SITE));
    let vectors: Value =
        serde_json::from_str(file(&files, "verification/test-vectors/board-logs.json")).unwrap();
    assert_eq!(vectors, nucleus_site::vectors(&input).unwrap());
    let page = file(&files, "transactions/index.html");
    assert!(page.contains("id=\"site-data\""));
    let jcs: Value =
        serde_json::from_str(file(&files, "verification/test-vectors/jcs.json")).unwrap();
    for case in jcs.as_array().unwrap() {
        assert_eq!(
            signing::jcs(&case["input"]).unwrap(),
            case["canonical"].as_str().unwrap()
        );
    }
}

/// Who has traded is the ledger's to say: while every receipt's counterparty
/// note says both keys were the authors', the home page, the ledger and the
/// card say so; one receipt recorded with an outside party moves every one
/// of them, with no edit to the site's input. The input may not claim an
/// outside trade the receipts do not show.
///
/// Since 2026-11-25 the real ledger carries four outside settlements (the
/// bounty's four tasks, settled by a seller the authors do not know), so the
/// authors-only case is built here from the same ledger with every note set
/// to the authors'.
#[test]
fn who_has_traded_follows_the_ledgers_counterparty_notes() {
    let key = test_key();
    let build = |input: &Input, l: &LedgerInput, s: &Snapshot| {
        let options = Options {
            site_url: Some(SITE),
            ledger: Some((l, s)),
            card_key: Some(&key),
            source_commit: Some("0123456789ab"),
        };
        site(input, repository(), &options)
    };
    // The real data: the first outside settlement, from the ledger's notes,
    // and the bounty page counting them with a link to each.
    let real = input();
    let (l, s) = ledger();
    let outside: Vec<String> = s
        .outside()
        .iter()
        .map(|r| r["id"].as_str().unwrap().to_owned())
        .collect();
    assert_eq!(outside.len(), 4);
    assert!(matches!(
        &real.assurance.counterparties,
        Counterparties::Outside { first_outside_settlement } if *first_outside_settlement == outside[0]
    ));
    let files = built(&real, Some(SITE));
    let home = file(&files, "index.html");
    assert!(home.contains("A party other than the authors"));
    assert!(home.contains(&format!("/transactions/{}", outside[0])));
    // The featured payment predates it and is still the authors' own.
    assert!(home.contains(&nucleus_site::html::esc(
        "The authors' own test transaction"
    )));
    for page in ["index.html", "transactions/index.html", CARD_PATH] {
        assert!(
            !file(&files, page).contains(&nucleus_site::html::esc(AUTHORS_ONLY)),
            "{page} still says authors only"
        );
    }
    let bounty = file(&files, "bounty/index.md");
    assert!(!bounty.contains("None has yet"), "{bounty}");
    assert!(
        bounty
            .contains("4 of round 1's 4 tasks were settled with a seller the authors do not know")
    );
    for id in &outside {
        assert!(bounty.contains(&format!("/transactions/{id}")), "{id}");
    }
    // Every note the authors', the input saying so: authors only, and the
    // bounty page says none has yet.
    let mut authors = real.clone();
    authors.assurance.counterparties = Counterparties::AuthorsOnly;
    let mut s = s.clone();
    for r in s.value["receipts"].as_array_mut().unwrap() {
        r["asserted"]["counterparties"] = json!(nucleus_site::ledger::AUTHORS_HELD);
    }
    let only = build(&authors, &l, &s).unwrap();
    for page in ["index.html", "transactions/index.html"] {
        assert!(
            file(&only, page).contains(&nucleus_site::html::esc(AUTHORS_ONLY)),
            "{page}"
        );
    }
    assert!(file(&only, "index.html").contains("Independent third-party commerce is unproven."));
    assert!(file(&only, CARD_PATH).contains(AUTHORS_ONLY));
    assert!(file(&only, "bounty/index.md").contains("None has yet."));
    // One outside settlement in the ledger, nothing else changed.
    let mut one = s.clone();
    let last = one.value["receipts"].as_array().unwrap().len() - 1;
    one.value["receipts"][last]["asserted"]["counterparties"] =
        json!("The seller was not the authors: a stranger's wallet.");
    let outside_id = one.value["receipts"][last]["id"]
        .as_str()
        .unwrap()
        .to_owned();
    let flipped = build(&authors, &l, &one).unwrap();
    let home = file(&flipped, "index.html");
    assert!(home.contains("A party other than the authors"));
    assert!(home.contains(&format!("/transactions/{outside_id}")));
    for page in ["index.html", "transactions/index.html", CARD_PATH] {
        assert!(
            !file(&flipped, page).contains(&nucleus_site::html::esc(AUTHORS_ONLY)),
            "{page} still says authors only"
        );
    }
    // Every note says the authors: the input claiming an outside trade is
    // refused.
    assert!(build(&real, &l, &s).is_err());
    // No notes at all (the release tool's public copy before 2026-11-25):
    // the ledger cannot say, and an absent note is not an outside trade.
    // Found 2026-11-14 when the public tree's tests ran: the first version
    // read an absent note as an outside party.
    for r in s.value["receipts"].as_array_mut().unwrap() {
        r["asserted"]
            .as_object_mut()
            .unwrap()
            .remove("counterparties");
    }
    let noteless = build(&authors, &l, &s).unwrap();
    let home = file(&noteless, "index.html");
    assert!(home.contains(&nucleus_site::html::esc(AUTHORS_ONLY)));
    assert!(!home.contains("A party other than the authors"));
    assert!(!home.contains("A trade with a party other than the authors"));
}

/// The home page's numbers come from the data: the fee from the deployed
/// vault (the verification report's reading of `feeBps_`, which the input
/// must equal), and the example payment's amounts from its receipt.
#[test]
fn the_home_pages_numbers_are_the_chains() {
    let i = input();
    let verified: Value = serde_json::from_slice(
        &std::fs::read(repository().join(nucleus_site::pages::VERIFIED_PATH)).unwrap(),
    )
    .unwrap();
    assert_eq!(
        nucleus_site::deployed_fee_bps(&i, Some(&verified)).unwrap(),
        25
    );
    let mut wrong = i.clone();
    wrong.mainnet.as_mut().unwrap().vault.fee_bps = 30;
    assert!(nucleus_site::deployed_fee_bps(&wrong, Some(&verified)).is_err());
    let files = built(&i, Some(SITE));
    let home = file(&files, "index.html");
    assert!(home.contains("Base mainnet · 0.25% settlement fee · Unaudited."));
    let (l, s) = ledger();
    let id = l.featured.as_deref().expect("a featured settlement");
    let r = s
        .receipts()
        .iter()
        .find(|r| r["id"] == id)
        .expect("the featured settlement is in the snapshot");
    for (units, what) in [
        (&r["order"]["amount"], "funded"),
        (&r["booked"]["seller"], "seller owed"),
        (&r["booked"]["fee"], "fee"),
    ] {
        let shown = format!(
            "{} USDC",
            nucleus_site::amount(units.as_str().unwrap().parse().unwrap(), 6)
        );
        assert!(
            home.contains(&format!("<dd>{shown}</dd>")),
            "{what}: {shown}"
        );
    }
    assert!(home.contains(&format!("href=\"/transactions/{id}\"")));
    assert_eq!(nucleus_site::pages::percent(25), "0.25%");
    assert_eq!(nucleus_site::pages::percent(100), "1%");
    assert_eq!(nucleus_site::pages::percent(50), "0.5%");
}

#[test]
fn the_same_inputs_give_the_same_bytes() {
    assert_eq!(built(&input(), Some(SITE)), built(&input(), Some(SITE)));
}

/// RFC 9116: with the source public and a dated snapshot, the site serves
/// `security.txt` whose contact is the repository's private reporting (no
/// email), whose expiry is under a year after the snapshot, and whose
/// canonical URL is itself. With the source not public there is no file, so
/// the site never advertises a contact that does not exist.
#[test]
fn security_txt_names_the_repositorys_private_reporting_only_when_public() {
    let i = input();
    let files = built(&i, Some(SITE));
    let text = file(&files, nucleus_site::SECURITY_TXT_PATH);
    let fields: Vec<(&str, &str)> = text.lines().filter_map(|l| l.split_once(": ")).collect();
    let get = |k: &str| fields.iter().find(|(f, _)| *f == k).map(|(_, v)| *v);
    let nucleus_site::Software::Public { url } = &i.software else {
        panic!("the input should name a public source");
    };
    assert_eq!(
        get("Contact"),
        Some(format!("{url}/security/advisories/new").as_str())
    );
    assert_eq!(
        get("Canonical"),
        Some(format!("{SITE}/{}", nucleus_site::SECURITY_TXT_PATH).as_str())
    );
    assert!(get("Expires").is_some_and(|e| e.ends_with('Z') && e.len() == 20));
    assert!(!text.contains('@'), "no email address");
    let mut private = i.clone();
    private.software = nucleus_site::Software::OnRequest;
    assert!(
        !built(&private, Some(SITE))
            .iter()
            .any(|(p, _)| p == nucleus_site::SECURITY_TXT_PATH)
    );
}

#[test]
fn the_seller_page_names_the_released_image_and_how_to_check_it() {
    let i = input();
    let files = built(&i, Some(SITE));
    let page = file(&files, "sellers/run/index.html");
    let release = &nucleus_site::pages::SELLER_RELEASE;
    let digest = release.digest.trim_start_matches("sha256:");
    assert!(
        digest.len() == 64 && digest.bytes().all(|b| b.is_ascii_hexdigit()),
        "the release digest is not a SHA-256: {}",
        release.digest
    );
    let image = format!("{}@{}", release.image, release.digest);
    assert!(page.contains(&format!("cosign verify {image}")), "{page}");
    assert!(page.contains(&format!("gh attestation verify oci://{image}")));
    // Base names the reproducible order program since the switch
    // (docs/rfcs/qed-reproducible-switch-2026-11-13.md), so the image check
    // prints that one; `order2-image` prints the earlier build's ID.
    assert!(page.contains("nucleus-acceptance-host order2r-image"));
    assert!(!page.contains("order2-image"), "{page}");
    assert!(!page.contains("Not published yet."));
    // The bounty's board, its deployment block and the relayer.
    let m = i
        .mainnet
        .as_ref()
        .expect("the input carries a mainnet bounty");
    assert!(page.contains(&m.board.address));
    let start = format!("\"startBlock\": {}", m.board.deploy_block.unwrap());
    assert!(page.contains(&start.replace('"', "&quot;")) || page.contains(&start));
    assert!(page.contains("Gas relayer") && !page.contains("Gas relayer (planned)"));
    assert!(
        page.contains("&quot;relayer&quot;: &quot;https://relay.qed.coproduct.dev&quot;")
            || page.contains("\"relayer\": \"https://relay.qed.coproduct.dev\"")
    );
    assert!(page.contains("Fetch the Groth16 data"), "no measured table");
    let markdown = file(&files, "sellers/run/index.md");
    assert!(
        markdown.contains(&format!("cosign verify {image}")),
        "{markdown}"
    );
    assert!(
        file(&files, "bounty/index.html").contains("href=\"/sellers/run\""),
        "the bounty page does not point to the seller page"
    );
    assert!(
        file(&files, "index.html").contains("href=\"/participate\"")
            && file(&files, "participate/index.html").contains("href=\"/sellers/run\""),
        "the seller page is not reachable from the index"
    );
}

/// "Post a task" (owner approval, 2026-11-18;
/// docs/rfcs/qed-post-a-task-2026-11-18.md): reachable from /participate and
/// the sitemap, with a Markdown twin; it names the board and vault from the
/// input, the release by tag with its checks, the worked statement's
/// measured bytes and hash, the vault's fee and term, and the relayer's
/// reach. Since v0.2.3 (2026-11-19) it offers the release's exits
/// (`task-withdraw`; `task-refund` named) and says what the release still
/// lacks (the statement screen) rather than offering a command it does not
/// have. The ladder buyer is named only on /status.
/// Red before the page existed: `post/index.html not built`.
#[test]
fn the_post_a_task_page_says_what_the_release_can_do_and_is_linked() {
    let i = input();
    let files = built(&i, Some(SITE));
    let page = file(&files, "post/index.html");
    let markdown = file(&files, "post/index.md");
    let m = i.mainnet.as_ref().expect("the input carries a mainnet");
    let tag = nucleus_site::pages::SELLER_RELEASE.tag;
    assert!(
        file(&files, "participate/index.html").contains("href=\"/post\""),
        "/participate does not link the page"
    );
    assert!(file(&files, "sitemap.xml").contains(&format!("<loc>{SITE}/post</loc>")));
    for text in [page, markdown] {
        // The release, checked as the seller page checks it.
        assert!(text.contains(&format!(
            "gh release download {tag} -R coproduct-opensource/qed"
        )));
        assert!(text.contains("shasum -a 256 -c --ignore-missing SHA256SUMS"));
        assert!(text.contains("gh attestation verify"));
        // The posting command, with the board and the relay.
        assert!(text.contains("NUCLEUS_RELAY=default ./nucleus-buyer post-tasks base.json"));
        assert!(text.contains(&m.board.address));
        assert!(text.contains(&m.vault.address));
        // A new post names the newest published order program, which refuses a
        // proof declaring a kernel-reserved name; the statement roots Nat.
        assert!(text.contains(nucleus_site::post::ORDER_PROGRAM));
        assert_eq!(nucleus_site::post::ORDER_PROGRAM.len(), 64);
        assert!(text.contains("Statements.S1.claim Nat"));
        // The worked statement, as measured on 2026-11-18.
        assert!(text.contains("6b5eead329530f4efab1a898c79203919d06b4440c50787a4a1474a23b2b7731"));
        assert!(text.contains("6,003"));
        // The vault's terms from the input, and the relayer's reach.
        assert!(text.contains(&nucleus_site::pages::percent(m.vault.fee_bps)));
        assert!(text.contains(&m.vault.maximum_term_seconds.to_string()));
        assert!(text.contains("34,824"));
    }
    // v0.2.3's exits: the journal, task-withdraw as a command, task-refund named.
    assert!(page.contains("journal.jsonl"));
    assert!(page.contains("./nucleus-buyer task-withdraw base.json"));
    assert!(page.contains("task-refund"));
    // v0.2.4 has the statement screen as nucleus-buyer statement.
    assert!(page.contains("nucleus-buyer statement"));
    assert!(!page.contains("The statement screen"));
    // Wallets: the board, vault and token are contracts; no buyer wallet of
    // the authors' other than the bounty's appears (and that one only on
    // /status), so the ladder buyer is not named.
    assert!(!page.contains("ca1f8b498d3df887fe9f0a3cd637b059bb35ad1a"));
}

/// Every command a page offers to copy runs as it is (owner review,
/// 2026-11-14): no copy control sits on a command with a placeholder in it.
/// A command that needs the reader's own value is a template without a copy
/// control. Red on the build of 2026-11-14 (`62d83fa69`): the status page's
/// sweep queries carried `PAYEE` inside an encoded topic.
#[test]
fn no_copyable_command_holds_a_placeholder() {
    use nucleus_site::commands::{copyable, placeholders};
    let files = built(&input(), Some(SITE));
    let mut found = Vec::new();
    let mut commands = 0;
    for (path, html) in html_files(&files) {
        for (id, text) in copyable(&html) {
            commands += 1;
            if text.is_empty() {
                found.push(format!("{path} #{id}: copy control names no <pre>"));
            }
            for p in placeholders(&text) {
                found.push(format!("{path} #{id}: {p}"));
            }
        }
    }
    assert!(commands >= 20, "{commands} copyable commands");
    assert_eq!(found, Vec::<String>::new());
    // Red: the status page's sweep query as it was published.
    let before = "<div class=\"copyable\"><pre id=\"q-sweeps0-0\">curl -s https://base-rpc.publicnode.com -d '{&quot;topics&quot;:[&quot;0x000000000000000000000000000000000000000000000000000000000000PAYEE&quot;]}'</pre><button type=\"button\" data-copy=\"q-sweeps0-0\" hidden>Copy</button></div>";
    let flagged: Vec<String> = copyable(before)
        .iter()
        .flat_map(|(_, t)| placeholders(t))
        .collect();
    assert_eq!(flagged.len(), 1, "{flagged:?}");
}

/// The owner's limit (3,000 from 2026-11-14; 3,500 from 2026-11-19): the
/// whole site under `words::LIMIT` words of prose,
/// counted by `nucleus_site::words` (the rule is written there). Built from
/// the committed inputs with the ledger, so every page the site serves,
/// transaction pages included, is counted. The report prints with
/// `--nocapture`.
#[test]
fn the_whole_site_is_within_the_word_limit() {
    let files = built(&input(), Some(SITE));
    let count = nucleus_site::words::count(&files);
    eprint!("{}", count.report());
    let pages = files.iter().filter(|(p, _)| p.ends_with(".html")).count();
    assert_eq!(
        count.pages.len() + count.technical.len(),
        pages + 1,
        "every HTML page is counted or reported"
    );
    assert!(
        count.total <= nucleus_site::words::LIMIT,
        "{} counted words, over the limit of {}",
        count.total,
        nucleus_site::words::LIMIT
    );
}

/// The status page shows the bounty buyer's signed record of delivery
/// attempts as a dated snapshot, says when none has been recorded, and
/// shows anything it cannot read as "could not read", never as a zero
/// (docs/rfcs/qed-deliveries-2026-11-14.md). Red on `c15327361`, whose
/// page had no such section.
#[test]
fn the_status_page_shows_the_buyers_signed_delivery_counts_or_could_not_read() {
    use nucleus_site::{DeliveriesInput, doc, status};
    use qed_deliveries::{Attempt, Outcome, Party, Reason, Route};
    let buyer_key = SigningKey::from_slice(&[9u8; 32]).unwrap();
    let binding = |key: &SigningKey| {
        let point = key.verifying_key().to_sec1_point(false);
        let bytes = point.as_bytes();
        qed_deliveries::thumbprint(
            bytes[1..33].try_into().unwrap(),
            bytes[33..65].try_into().unwrap(),
        )
    };
    let mut input = input();
    let st = input.mainnet.as_mut().unwrap().status.as_mut().unwrap();
    st.deliveries = Some(DeliveriesInput {
        key_binding: qed_deliveries::hex(&binding(&buyer_key)),
        node: "4304f10154038dfff2837b4f031689c006782e8920e228a8fc0ad7c94fcec506".into(),
        notes: vec![],
    });
    let buyer = st.buyer.clone();
    let opened = 1_794_690_000;
    let record = |lines: &[String]| {
        let mut text = qed_deliveries::header_line(opened, &buyer);
        text.push('\n');
        for line in lines {
            text.push_str(line);
            text.push('\n');
        }
        text
    };
    let refused = Attempt {
        at: opened + 300,
        route: Route::Review,
        task: Some([0x28; 32]),
        outcome: Outcome::Refused(Reason::OverLimit),
        seller_key: Some([1; 32]),
        party: Party::Outside,
    }
    .line();
    let signed = |text: &str, key: &SigningKey| {
        qed_deliveries::sign(
            &qed_deliveries::summarize(text, 0, opened + 600).unwrap(),
            key,
        )
    };
    let page = |jws: Option<&str>| {
        let mut snap: Value =
            serde_json::from_str(include_str!("../input/status.snapshot.json")).unwrap();
        snap["deliveries"] = json!({"jws": jws, "readAt": opened + 700});
        doc::markdown(&status::page(&input, Some(&snap)).unwrap(), None)
    };
    const COUNTS: &str = "| Attempts |";
    const COULD_NOT: &str = "Could not read the bounty buyer's record of delivery attempts";

    // One refused attempt from a seller not in the authors' list.
    let md = page(Some(&signed(
        &record(std::slice::from_ref(&refused)),
        &buyer_key,
    )));
    for row in [
        "| Attempts | 1 |",
        "| Refused: over the price cap | 1 |",
        "| Sellers not in the authors' wallet list | 1 |",
        "| Reviewed (nothing signed) | 0 |",
    ] {
        assert!(md.contains(row), "{row} missing:\n{md}");
    }
    // Every read record is bounded by its signature: it says nothing of
    // what came after.
    assert!(
        md.contains("The record says nothing of later attempts; settlements are on chain, in the [ledger](/transactions)."),
        "{md}"
    );
    assert!(
        md.contains("signed by the bounty buyer, 2026-11-14"),
        "{md}"
    );
    assert!(
        md.contains("**Delivery attempts:** 1, signed 2026-11-14"),
        "{md}"
    );
    assert!(
        md.contains("nucleus-buyer deliveries-fetch 4304f101"),
        "{md}"
    );

    // Nothing recorded: said so, bounded by the record's own dates, never
    // "since" (2026-11-25: sellers settled on chain after a record that
    // read "none since 2026-11-14").
    let md = page(Some(&signed(&record(&[]), &buyer_key)));
    assert!(
        md.contains(
            "No delivery attempt was recorded from 2026-11-14 21:00 UTC to 2026-11-14 21:10 UTC."
        ),
        "{md}"
    );
    assert!(!md.contains("recorded since"), "{md}");
    assert!(!md.contains(COUNTS));

    // An unreadable line is shown, not folded into the counts.
    let md = page(Some(&signed(
        &record(&[refused.clone(), r#"{"at":1,"outcome":"mystery"}"#.into()]),
        &buyer_key,
    )));
    assert!(
        md.contains("| Records that could not be read | 1 |"),
        "{md}"
    );

    // Another key, no summary, or not a summary: could not read, no counts.
    let other = SigningKey::from_slice(&[10u8; 32]).unwrap();
    for jws in [
        Some(signed(&record(std::slice::from_ref(&refused)), &other)),
        None,
        Some("not a summary".to_owned()),
    ] {
        let md = page(jws.as_deref());
        assert!(md.contains(COULD_NOT), "{md}");
        assert!(
            md.contains("**Delivery attempts:** could not read."),
            "{md}"
        );
        assert!(!md.contains(COUNTS));
        assert!(!md.contains("No delivery attempt was recorded"));
    }
    // An input without the buyer's key reads nothing.
    let mut bare = input.clone();
    bare.mainnet
        .as_mut()
        .unwrap()
        .status
        .as_mut()
        .unwrap()
        .deliveries = None;
    let mut snap: Value =
        serde_json::from_str(include_str!("../input/status.snapshot.json")).unwrap();
    snap["deliveries"] = json!({"jws": signed(&record(&[refused]), &buyer_key)});
    let md = doc::markdown(&status::page(&bare, Some(&snap)).unwrap(), None);
    assert!(md.contains(COULD_NOT));
}

/// The public repository's snapshot elides the authors' wallets other than
/// the bounty buyer and the relayer (the release tool's `redacted_snapshot`,
/// owner decision 2026-11-15). Every party field of the snapshot here is an
/// address or [`status::ELIDED`]; a build from an elided copy shows each
/// elided party as not listed, links no explorer page for it, and says so
/// in the receipt index; a build from the full snapshot (the live site) adds
/// nothing. The published two stay as they are.
#[test]
fn elided_party_wallets_read_as_not_listed_and_nothing_else_changes() {
    use nucleus_site::ledger::PARTY_FIELDS;
    use nucleus_site::{ELIDED_PARTIES_NOTE, pages::ELIDED_PARTY, status::ELIDED};
    let input = input();
    let st = input
        .mainnet
        .as_ref()
        .and_then(|m| m.status.as_ref())
        .unwrap();
    let published = [st.buyer.to_lowercase(), st.relayer.to_lowercase()];
    let (l, s) = ledger();
    let address = |v: &str| {
        v.len() == 42 && v.starts_with("0x") && v[2..].bytes().all(|b| b.is_ascii_hexdigit())
    };
    for r in s.receipts() {
        for (part, field) in PARTY_FIELDS {
            match r[part][field].as_str() {
                Some(v) => assert!(address(v) || v == ELIDED, "{part}.{field}: {v:?}"),
                None => assert!(r[part][field].is_null(), "{part}.{field}"),
            }
        }
    }
    let index_note = |files: &[(String, Vec<u8>)]| {
        let index: Value = serde_json::from_str(file(files, "receipts/index.json")).unwrap();
        index["note"].as_str().unwrap().to_owned()
    };
    let key = test_key();
    let build = |s: &Snapshot| {
        let options = Options {
            site_url: Some(SITE),
            ledger: Some((&l, s)),
            card_key: Some(&key),
            source_commit: Some("0123456789ab"),
        };
        site(&input, repository(), &options).unwrap()
    };
    // The full snapshot (the private one): no note, every party linked.
    let mut full = s.clone();
    for r in full.value["receipts"].as_array_mut().unwrap() {
        for (part, field) in PARTY_FIELDS {
            if r[part][field] == ELIDED {
                r[part][field] = json!(format!("0x{}", "d1".repeat(20)));
            }
        }
    }
    assert!(!full.elides_parties());
    let files = build(&full);
    assert!(!index_note(&files).contains(ELIDED_PARTIES_NOTE));
    // The elided copy, made by the release tool's rule.
    let mut elided = full.clone();
    let mut changed = 0;
    for r in elided.value["receipts"].as_array_mut().unwrap() {
        for (part, field) in PARTY_FIELDS {
            let Some(v) = r[part][field].as_str().map(str::to_lowercase) else {
                continue;
            };
            if !v[2..].bytes().all(|b| b == b'0') && !published.contains(&v) {
                r[part][field] = json!(ELIDED);
                changed += 1;
            }
        }
    }
    assert!(changed > 0 && elided.elides_parties());
    let files = build(&elided);
    assert!(index_note(&files).contains(ELIDED_PARTIES_NOTE));
    for r in elided.receipts() {
        let id = r["id"].as_str().unwrap();
        let page = file(&files, &format!("transactions/{id}/index.html"));
        assert!(!page.contains("/address/elided"), "{id}");
        let buyer_elided = r["order"]["buyer"] == ELIDED;
        let seller_elided = r["order"]["seller"] == ELIDED;
        if buyer_elided || seller_elided {
            assert!(
                page.contains(&nucleus_site::html::esc(ELIDED_PARTY)),
                "{id}"
            );
        }
        if !buyer_elided {
            let buyer = r["order"]["buyer"].as_str().unwrap();
            assert!(page.contains(&format!("/address/{buyer}")), "{id}");
        }
    }
}

/// The status page as the host's reader writes it, from the committed
/// snapshot moved to `made` (its block's time).
/// /market as the host's reader writes it, from the committed snapshot
/// with its block made at `made`.
fn refreshed_market(made: u64) -> (String, String) {
    use nucleus_site::{doc, market, pages, status};
    let mut s: Value = serde_json::from_str(include_str!("../input/status.snapshot.json")).unwrap();
    s["blockTimestamp"] = json!(made);
    s["takenAt"] = json!(made + 5);
    let d = market::view::page_from(
        &input(),
        Some(&s),
        status::Source::Refreshed { failed_at: None },
        &market::view::Known::default(),
    )
    .unwrap();
    (
        doc::page(&d, Some(SITE), &pages::footer()),
        doc::markdown(&d, Some(SITE)),
    )
}

fn refreshed_status(made: u64) -> (String, String) {
    use nucleus_site::{doc, pages, status};
    let mut s: Value = serde_json::from_str(include_str!("../input/status.snapshot.json")).unwrap();
    s["blockTimestamp"] = json!(made);
    s["takenAt"] = json!(made + 5);
    let d = status::page_from(
        &input(),
        Some(&s),
        status::Source::Refreshed { failed_at: None },
    )
    .unwrap();
    (
        doc::page(&d, Some(SITE), &pages::footer()),
        doc::markdown(&d, Some(SITE)),
    )
}

/// The owner's word limit holds for the site as served, where `/status` is
/// the host's refreshed page (and, after a failed read, its last good one),
/// not only for the release as built.
#[test]
fn the_site_with_a_refreshed_status_page_stays_within_3000_counted_words() {
    use nucleus_site::{doc, pages, status};
    let s: Value = serde_json::from_str(include_str!("../input/status.snapshot.json")).unwrap();
    let read = s["takenAt"].as_u64().unwrap();
    for source in [
        status::Source::Refreshed { failed_at: None },
        status::Source::Refreshed {
            failed_at: Some(read + 7200),
        },
    ] {
        let d = status::page_from(&input(), Some(&s), source).unwrap();
        let mut files = built(&input(), Some(SITE));
        for (path, bytes) in files.iter_mut() {
            if path == "status/index.html" {
                *bytes = doc::page(&d, Some(SITE), &pages::footer()).into_bytes();
            }
        }
        let count = nucleus_site::words::count(&files);
        assert!(
            count.total <= nucleus_site::words::LIMIT,
            "{source:?}: {} counted words, over the limit of {}",
            count.total,
            nucleus_site::words::LIMIT
        );
    }
}

/// The ladder buyer (owner decision, 2026-11-19) is named on /status as the
/// poster of Nucleus's open statements, and the page's address check admits
/// it; no other page names it.
#[test]
fn the_status_page_names_the_ladder_buyer() {
    let i = input();
    let files = built(&i, Some(SITE));
    let ladder = "0xca1f8b498d3df887fe9f0a3cd637b059bb35ad1a";
    for path in ["status/index.html", "status/index.md"] {
        let text = file(&files, path);
        assert!(
            text.contains(ladder),
            "{path} does not name the ladder buyer"
        );
        assert!(text.contains("The ladder buyer"), "{path}");
        assert!(
            nucleus_site::status::foreign_addresses(&i, text).is_empty(),
            "{path} names an address the input does not admit"
        );
    }
    for (path, text) in html_files(&files) {
        if !path.starts_with("status/") {
            assert!(
                !text.contains(&ladder[2..]),
                "{path} names the ladder buyer"
            );
        }
    }
}
