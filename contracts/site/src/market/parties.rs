//! Who, in the market index, is not us: every poster, buyer and seller
//! classed against a roster of our own addresses. A mirror of
//! proofs/commerce/Parties.lean, whose examples and mutant the tests below
//! replay. docs/rfcs/qed-market-parties-2026-11-29.md.
//!
//! The roster has three lists: the wallets the site publishes, the authors'
//! wallets, and the addresses of our agents' keys, read from every
//! `*.address` file under the owner's directory (`agents_under`). An
//! address is `Outside` exactly when it is on none of them
//! (`outside_iff_unlisted`). The roster names unpublished wallets: it is
//! written only outside any repository, and the report prints 8-hex
//! prefixes, never an address whole.
use super::{Event, Index};
use crate::Res;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub const ROSTER_SCHEMA: &str = "qed-roster/1";

/// `Role`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Role {
    Published,
    Author,
    Agent,
    Outside,
}

impl Role {
    pub fn name(self) -> &'static str {
        match self {
            Role::Published => "published",
            Role::Author => "author",
            Role::Agent => "agent",
            Role::Outside => "outside",
        }
    }
}

/// An agent key's address and the file it came from, relative to the
/// owner's directory.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Agent {
    pub address: String,
    pub file: String,
}

/// `Roster`, as written to its file. Addresses are `0x` and lower-case.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Roster {
    pub schema: String,
    pub published: BTreeSet<String>,
    pub authors: BTreeSet<String>,
    pub agents: Vec<Agent>,
}

/// `Classify`: the model reads all three lists; `authors_only` is the
/// 2026-11-28 check, which read the published and the authors' lists.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Classify {
    pub agents: bool,
}

impl Classify {
    pub const MODEL: Classify = Classify { agents: true };
    pub const AUTHORS_ONLY: Classify = Classify { agents: false };
}

impl Roster {
    pub fn new(
        published: impl IntoIterator<Item = String>,
        authors: impl IntoIterator<Item = String>,
        agents: Vec<Agent>,
    ) -> Roster {
        Roster {
            schema: ROSTER_SCHEMA.into(),
            published: published
                .into_iter()
                .map(|a| a.to_ascii_lowercase())
                .collect(),
            authors: authors
                .into_iter()
                .map(|a| a.to_ascii_lowercase())
                .collect(),
            agents: agents
                .into_iter()
                .map(|g| Agent {
                    address: g.address.to_ascii_lowercase(),
                    ..g
                })
                .collect(),
        }
    }
    fn is_agent(&self, a: &str) -> bool {
        self.agents.iter().any(|g| g.address == a)
    }
    /// `Roster.listed`.
    pub fn listed(&self, a: &str) -> bool {
        let a = a.to_ascii_lowercase();
        self.published.contains(&a) || self.authors.contains(&a) || self.is_agent(&a)
    }
    /// `classifyWith`.
    pub fn classify_with(&self, k: Classify, a: &str) -> Role {
        let a = a.to_ascii_lowercase();
        if self.published.contains(&a) {
            Role::Published
        } else if self.authors.contains(&a) {
            Role::Author
        } else if k.agents && self.is_agent(&a) {
            Role::Agent
        } else {
            Role::Outside
        }
    }
    /// `classify`.
    pub fn classify(&self, a: &str) -> Role {
        self.classify_with(Classify::MODEL, a)
    }
    pub fn read(path: &Path) -> Res<Roster> {
        let roster: Roster = serde_json::from_slice(&std::fs::read(path)?)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if roster.schema != ROSTER_SCHEMA {
            return Err(format!("{}: schema {}", path.display(), roster.schema).into());
        }
        Ok(roster)
    }
}

/// `Seen`: what the index says about parties.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Seen {
    Posted { poster: String },
    Funded { buyer: String, seller: String },
}

/// The index's events as `Seen`, in chain order. A filtered index has no
/// parties to read.
pub fn seen(index: &Index) -> Res<Vec<Seen>> {
    if index.filtered {
        return Err("the index is filtered for publication: its parties are elided".into());
    }
    Ok(index
        .events
        .iter()
        .filter_map(|l| match &l.event {
            Event::Posted { poster, .. } => Some(Seen::Posted {
                poster: poster.to_ascii_lowercase(),
            }),
            Event::Funded { buyer, seller, .. } => Some(Seen::Funded {
                buyer: buyer.to_ascii_lowercase(),
                seller: seller.to_ascii_lowercase(),
            }),
            _ => None,
        })
        .collect())
}

pub fn posters(es: &[Seen]) -> Vec<String> {
    es.iter()
        .filter_map(|e| match e {
            Seen::Posted { poster } => Some(poster.clone()),
            Seen::Funded { .. } => None,
        })
        .collect()
}
pub fn buyers(es: &[Seen]) -> Vec<String> {
    es.iter()
        .filter_map(|e| match e {
            Seen::Funded { buyer, .. } => Some(buyer.clone()),
            Seen::Posted { .. } => None,
        })
        .collect()
}
pub fn sellers(es: &[Seen]) -> Vec<String> {
    es.iter()
        .filter_map(|e| match e {
            Seen::Funded { seller, .. } => Some(seller.clone()),
            Seen::Posted { .. } => None,
        })
        .collect()
}

/// `Outsiders`.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Outsiders {
    pub posters: Vec<String>,
    pub buyers: Vec<String>,
    pub sellers: Vec<String>,
}

/// `outsideOf`: the outside addresses of `l`, without repeats, first-seen order.
fn outside_of(k: Classify, r: &Roster, l: &[String]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for a in l {
        if r.classify_with(k, a) == Role::Outside && !out.contains(a) {
            out.push(a.clone());
        }
    }
    out
}

/// `outsidersWith`.
pub fn outsiders_with(k: Classify, r: &Roster, es: &[Seen]) -> Outsiders {
    Outsiders {
        posters: outside_of(k, r, &posters(es)),
        buyers: outside_of(k, r, &buyers(es)),
        sellers: outside_of(k, r, &sellers(es)),
    }
}

/// `outsiders`.
pub fn outsiders(r: &Roster, es: &[Seen]) -> Outsiders {
    outsiders_with(Classify::MODEL, r, es)
}

/// The first 8 hex digits of an address: all the report ever prints of one.
pub fn prefix(a: &str) -> String {
    a.trim_start_matches("0x").chars().take(8).collect()
}

/// The report `market-parties` prints: per side, how many events and
/// addresses of each class, with prefixes and counts; then the outsiders.
pub fn report(r: &Roster, es: &[Seen]) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "roster: {} published, {} authors, {} agent keys\n",
        r.published.len(),
        r.authors.len(),
        r.agents.len()
    ));
    for (side, list) in [
        ("posters", posters(es)),
        ("buyers", buyers(es)),
        ("sellers", sellers(es)),
    ] {
        let mut by: BTreeMap<Role, BTreeMap<String, usize>> = BTreeMap::new();
        for a in &list {
            *by.entry(r.classify(a))
                .or_default()
                .entry(prefix(a))
                .or_default() += 1;
        }
        out.push_str(&format!("{side}: {} events\n", list.len()));
        for role in [Role::Published, Role::Author, Role::Agent, Role::Outside] {
            let seen = by.get(&role);
            let shown: Vec<String> = seen
                .map(|m| m.iter().map(|(p, n)| format!("{p}… ×{n}")).collect())
                .unwrap_or_default();
            out.push_str(&format!(
                "  {:<9} {} address(es){}{}\n",
                role.name(),
                seen.map_or(0, BTreeMap::len),
                if shown.is_empty() { "" } else { ": " },
                shown.join(", ")
            ));
        }
    }
    let o = outsiders(r, es);
    let p = |l: &[String]| {
        l.iter()
            .map(|a| format!("{}…", prefix(a)))
            .collect::<Vec<_>>()
    };
    out.push_str(&format!(
        "outside: posters {:?}, buyers {:?}, sellers {:?}\n",
        p(&o.posters),
        p(&o.buyers),
        p(&o.sellers)
    ));
    out
}

// ---- The roster's sources ---------------------------------------------------

/// One `0x` address from a file's text: 40 hex digits, with or without
/// `0x`, nothing else but surrounding whitespace.
pub fn address_of(text: &str) -> Option<String> {
    let t = text.trim().to_ascii_lowercase();
    let t = t.strip_prefix("0x").unwrap_or(&t);
    (t.len() == 40 && t.bytes().all(|b| b.is_ascii_hexdigit())).then(|| format!("0x{t}"))
}

/// Every `*.address` file under `dir` (symbolic links not followed): the
/// public addresses of our agents' keys. A file of that name that does not
/// hold one address is an error, not a skip: a roster that silently missed
/// a key would class it outside.
pub fn agents_under(dir: &Path) -> Res<Vec<Agent>> {
    let mut out = Vec::new();
    let mut stack: Vec<PathBuf> = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let mut entries: Vec<_> = std::fs::read_dir(&d)
            .map_err(|e| format!("{}: {e}", d.display()))?
            .collect::<Result<_, _>>()?;
        entries.sort_by_key(|e| e.file_name());
        for e in entries {
            let kind = e.file_type()?;
            let path = e.path();
            if kind.is_dir() {
                stack.push(path);
            } else if kind.is_file()
                && path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with(".address"))
            {
                let text = std::fs::read_to_string(&path)?;
                let rel = path
                    .strip_prefix(dir)
                    .unwrap_or(&path)
                    .display()
                    .to_string();
                let address = address_of(&text).ok_or_else(|| format!("{rel}: not one address"))?;
                out.push(Agent { address, file: rel });
            }
        }
    }
    out.sort_by(|a, b| a.file.cmp(&b.file));
    Ok(out)
}

/// The agent keys under the owner's directory that `roster` does not list:
/// a roster made before a key was, which would class that key outside.
pub fn missing(roster: &Roster, found: &[Agent]) -> Vec<Agent> {
    found
        .iter()
        .filter(|g| !roster.listed(&g.address))
        .cloned()
        .collect()
}

/// Whether `path` lies inside a git work tree (a `.git` beside it or above
/// it): the roster and the private index are never written there.
pub fn inside_repository(path: &Path) -> bool {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map(|d| d.join(path))
            .unwrap_or_else(|_| path.to_path_buf())
    };
    abs.ancestors().skip(1).any(|d| d.join(".git").exists())
}

/// Write private bytes: never inside a repository, mode 0600.
pub fn write_private(path: &Path, bytes: &[u8]) -> Res<()> {
    if inside_repository(path) {
        return Err(format!(
            "{}: inside a git work tree; private files are written outside any repository",
            path.display()
        )
        .into());
    }
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)?;
    }
    let tmp = path.with_extension("tmp");
    {
        use std::io::Write;
        #[cfg(unix)]
        use std::os::unix::fs::OpenOptionsExt;
        let mut options = std::fs::OpenOptions::new();
        options.write(true).create(true).truncate(true);
        #[cfg(unix)]
        options.mode(0o600);
        let mut f = options.open(&tmp)?;
        f.write_all(bytes)?;
        f.sync_all()?;
    }
    std::fs::rename(&tmp, path)?;
    Ok(())
}
