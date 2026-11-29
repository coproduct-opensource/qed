//! `/post/wallet` and `/desk`: an outside buyer posts from its own wallet and
//! signs the winning order there, through the hosted inbox
//! (docs/rfcs/qed-outside-buyer-inbox-2026-11-29.md, step 3).
//!
//! The pages are static. `qed.js` (section 7) does the work in the buyer's
//! tab: a non-extractable P-256 key for DPoP, the wallet over EIP-1193
//! (`window.ethereum`), and same-origin calls to the inbox's `/inbox/*`
//! routes. The board's `post` call and the typed data the wallet signs are
//! made by the inbox from the Rust definitions; the script encodes neither.
//!
//! `/desk` takes the post's ID in the fragment (`/desk#0x…`): the site is
//! static files, and the fragment never reaches the server.
//!
//! Without an `inbox` input the pages say the inbox is not running and show
//! no control that sends anything.
use crate::Mainnet;
use crate::doc::{Block, Doc, h2, p, para, t};
use crate::html::{Html, el, tx, void};
use serde::{Deserialize, Serialize};

/// The routes `qed.js` calls, as `contracts/agents/src/inbox/serve.rs` answers them.
pub const ROUTES: [&str; 5] = [
    "/inbox/challenge",
    "/inbox/session",
    "/inbox/draft",
    "/inbox/posts",
    "/signature",
];

/// What the site is told about the inbox. Absent: not running.
#[derive(Clone, Debug, Default, Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct InboxInput {
    /// The inbox answers `/inbox/*` on this site's own origin.
    pub open: bool,
    /// Statements a buyer may post without building one.
    #[serde(default)]
    pub catalogue: Vec<CatalogueRow>,
}

/// One open statement: its name, the policy whose hash a post commits to,
/// the BLAKE3 of the statement the sellers fetch, and a suggested cap.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CatalogueRow {
    pub name: String,
    pub policy: serde_json::Value,
    pub statement_blake3: String,
    /// USDC, as text (e.g. "40").
    pub cap: String,
}

/// The data block both pages read.
pub fn config(m: &Mainnet) -> serde_json::Value {
    let open = m.inbox.as_ref().is_some_and(|i| i.open);
    serde_json::json!({
        "open": open,
        "chainId": m.network.chain_id,
        "asset": m.token.address,
        "decimals": m.token.decimals,
        "board": m.board.address,
        "catalogue": m.inbox.as_ref().map(|i| i.catalogue.clone()).unwrap_or_default(),
    })
}

fn not_running() -> Block {
    Block::Note {
        title: "Not open yet".into(),
        blocks: vec![para(
            "The inbox is not running, so this page sends nothing. v0 is offered once its review is done.",
        )],
    }
}

fn field(id: &str, label: &str, kind: &str, extra: &[(&str, &str)]) -> Html {
    let mut attrs = vec![("id", id), ("name", id), ("type", kind)];
    attrs.extend_from_slice(extra);
    el(
        "p",
        &[],
        [
            tx("label", &[("for", id)], label),
            Html::text(" "),
            void("input", &attrs),
        ],
    )
}

fn form() -> Block {
    let html = el(
        "div",
        &[("id", "inbox-post"), ("hidden", "")],
        [
            el(
                "p",
                &[],
                [
                    tx("label", &[("for", "inbox-row")], "Statement"),
                    Html::text(" "),
                    el(
                        "select",
                        &[("id", "inbox-row")],
                        [tx("option", &[("value", "")], "Paste one below")],
                    ),
                ],
            ),
            field(
                "inbox-sha256",
                "Statement SHA-256",
                "text",
                &[("spellcheck", "false")],
            ),
            field(
                "inbox-blake3",
                "Statement BLAKE3",
                "text",
                &[("spellcheck", "false")],
            ),
            field("inbox-claim", "Claim", "text", &[("spellcheck", "false")]),
            field(
                "inbox-axioms",
                "Permitted axioms (comma-separated)",
                "text",
                &[("spellcheck", "false")],
            ),
            field(
                "inbox-bytes",
                "Largest artifact, bytes",
                "number",
                &[("min", "1")],
            ),
            field(
                "inbox-cap",
                "Cap, USDC",
                "text",
                &[("inputmode", "decimal")],
            ),
            field(
                "inbox-fund",
                "Funding deadline, hours from now",
                "number",
                &[("min", "1"), ("value", "24")],
            ),
            field(
                "inbox-deliver",
                "Delivery deadline, hours after funding",
                "number",
                &[("min", "1"), ("value", "48")],
            ),
            el(
                "p",
                &[],
                [
                    tx(
                        "button",
                        &[("id", "inbox-connect"), ("type", "button")],
                        "Connect wallet",
                    ),
                    Html::text(" "),
                    tx(
                        "button",
                        &[
                            ("id", "inbox-send"),
                            ("type", "button"),
                            ("disabled", "disabled"),
                        ],
                        "Post",
                    ),
                ],
            ),
            tx(
                "output",
                &[("id", "inbox-status"), ("aria-live", "polite")],
                "",
            ),
        ],
    );
    Block::Rendered {
        html,
        markdown: "The form needs a browser with a wallet and this page's script.".into(),
    }
}

fn desk_view() -> Block {
    let html = el(
        "div",
        &[("id", "inbox-desk"), ("hidden", "")],
        [
            el(
                "dl",
                &[],
                [
                    tx("dt", &[], "Post"),
                    tx("dd", &[("id", "desk-id")], ""),
                    tx("dt", &[], "Phase"),
                    tx("dd", &[("id", "desk-phase")], ""),
                    tx("dt", &[], "Window closes"),
                    tx("dd", &[("id", "desk-closes")], ""),
                    tx("dt", &[], "Offers held"),
                    tx("dd", &[("id", "desk-offers")], ""),
                    tx("dt", &[], "Winner"),
                    tx("dd", &[("id", "desk-winner")], ""),
                ],
            ),
            el(
                "p",
                &[],
                [
                    tx(
                        "button",
                        &[("id", "inbox-connect"), ("type", "button")],
                        "Connect wallet",
                    ),
                    Html::text(" "),
                    tx(
                        "button",
                        &[
                            ("id", "desk-sign"),
                            ("type", "button"),
                            ("disabled", "disabled"),
                        ],
                        "Sign the winning order",
                    ),
                ],
            ),
            tx(
                "output",
                &[("id", "inbox-status"), ("aria-live", "polite")],
                "",
            ),
        ],
    );
    Block::Rendered {
        html,
        markdown: "The desk needs a browser with a wallet and this page's script.".into(),
    }
}

/// Both pages when the input names an inbox; none otherwise, so the site is
/// unchanged, its word budget included, until the inbox is configured. With
/// an input whose `open` is false the pages say "Not open yet".
pub fn pages(m: &Mainnet) -> Vec<Doc> {
    if m.inbox.is_none() {
        return vec![];
    }
    let open = m.inbox.as_ref().is_some_and(|i| i.open);
    let data = Some(("inbox-config".to_owned(), config(m).to_string()));
    let mut post = vec![
        p(vec![t(
            "Your wallet sends the board's post call from your address and pays its gas. Sellers' offers go to this site's inbox, which runs the desk's offer window: the lowest offer that still passes review when the window closes wins, the earliest of equal offers. Your wallet then signs that one order; the inbox passes your signature to the winning seller, once, while the order can still be funded. The inbox holds no key: it cannot sign, fund, withdraw or refund.",
        )]),
        para(
            "Statements are chosen from the catalogue or pasted by their hashes and policy. Building a new statement from Lean source is not on this page: the command line on /post does it.",
        ),
    ];
    if !open {
        post.push(not_running());
    }
    post.push(h2("form", "Post"));
    post.push(form());
    let mut desk = vec![p(vec![t(
        "One post's window, read from the inbox every 15 seconds: its phase, when it closes, how many offers it holds, and the winner with its order and review. When the window has closed with a winner, your wallet signs that order's token authorization; nothing else is asked of it.",
    )])];
    if !open {
        desk.push(not_running());
    }
    desk.push(desk_view());
    vec![
        Doc {
            path: "post/wallet".into(),
            title: "Post from your wallet — QED".into(),
            description: "Post a Lean statement from your own wallet; the inbox holds sellers' offers and passes your signature to the winner.".into(),
            heading: "Post from your wallet".into(),
            blocks: post,
            script: true,
            data: data.clone(),
        },
        Doc {
            path: "desk".into(),
            title: "Your post's desk — QED".into(),
            description: "One post's offer window and its winner; sign the winning order from your wallet.".into(),
            heading: "Your post's desk".into(),
            blocks: desk,
            script: true,
            data,
        },
    ]
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::Input;
    use std::path::Path;

    const SCRIPT: &str = include_str!("../assets/qed.js");

    fn mainnet(inbox: Option<InboxInput>) -> Mainnet {
        let input = Input::read(Path::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/input/arbitrum-sepolia.json"
        )))
        .unwrap();
        let mut m = input.mainnet.unwrap();
        m.inbox = inbox;
        m
    }
    fn html(m: &Mainnet) -> Vec<String> {
        pages(m)
            .iter()
            .map(|d| crate::doc::page(d, None, &[]))
            .collect()
    }

    /// Every element id the script reads is on the page that runs it.
    #[test]
    fn the_script_finds_every_element_it_reads() {
        let pages = html(&mainnet(Some(InboxInput {
            open: true,
            catalogue: vec![],
        })));
        let (post, desk) = (&pages[0], &pages[1]);
        for id in [
            "inbox-post",
            "inbox-row",
            "inbox-sha256",
            "inbox-blake3",
            "inbox-claim",
            "inbox-axioms",
            "inbox-bytes",
            "inbox-cap",
            "inbox-fund",
            "inbox-deliver",
            "inbox-connect",
            "inbox-send",
            "inbox-status",
            "inbox-config",
        ] {
            assert!(
                post.contains(&format!("id=\"{id}\"")),
                "/post/wallet lacks {id}"
            );
            assert!(
                SCRIPT.contains(&format!("\"{id}\"")),
                "qed.js does not read {id}"
            );
        }
        for id in [
            "inbox-desk",
            "desk-id",
            "desk-phase",
            "desk-closes",
            "desk-offers",
            "desk-winner",
            "desk-sign",
            "inbox-connect",
            "inbox-status",
            "inbox-config",
        ] {
            assert!(desk.contains(&format!("id=\"{id}\"")), "/desk lacks {id}");
            assert!(
                SCRIPT.contains(&format!("\"{id}\"")),
                "qed.js does not read {id}"
            );
        }
        assert!(post.contains("src=\"/qed.js\"") && desk.contains("src=\"/qed.js\""));
    }

    /// The script calls the inbox's routes, signs a DPoP proof of the type
    /// the inbox verifies, reads the token balance with `balanceOf`'s
    /// selector, and asks the wallet only for the four requests it needs.
    #[test]
    fn the_script_speaks_the_inbox_and_the_wallet_as_they_are() {
        for route in ROUTES {
            assert!(SCRIPT.contains(route), "qed.js does not call {route}");
        }
        assert!(SCRIPT.contains("typ: \"dpop+jwt\", alg: \"ES256\""));
        // balanceOf(address)
        let digest = alloy_primitives::keccak256(b"balanceOf(address)");
        let selector: String = digest[..4].iter().map(|b| format!("{b:02x}")).collect();
        assert!(SCRIPT.contains(&format!("\"0x{selector}\"")), "{selector}");
        for request in [
            "eth_requestAccounts",
            "personal_sign",
            "eth_sendTransaction",
            "eth_signTypedData_v4",
        ] {
            assert!(SCRIPT.contains(&format!("\"{request}\"")), "{request}");
        }
        // Nothing in the script builds calldata or typed data itself.
        assert!(!SCRIPT.contains("ReceiveWithAuthorization"));
        assert!(!SCRIPT.contains("abi.encode"));
    }

    /// Without an inbox input there are no pages; with one that is not
    /// open the pages say so and offer no control that sends anything, and
    /// the script stops before showing the form.
    #[test]
    fn without_an_open_inbox_the_pages_send_nothing() {
        assert!(pages(&mainnet(None)).is_empty());
        let m = mainnet(Some(InboxInput::default()));
        assert_eq!(config(&m)["open"], false);
        let built = html(&m);
        assert_eq!(built.len(), 2);
        for page in built {
            assert!(page.contains("Not open yet"));
            assert!(page.contains("hidden"));
        }
        assert!(SCRIPT.contains("if (!cfg.open) return;"));
    }

    /// An input naming an unknown field is refused, so a typo cannot open it.
    #[test]
    fn the_inbox_input_is_read_strictly() {
        assert!(serde_json::from_str::<InboxInput>(r#"{"open": true, "opne": false}"#).is_err());
        let i: InboxInput = serde_json::from_str(r#"{"open": true}"#).unwrap();
        assert!(i.open && i.catalogue.is_empty());
    }
}
