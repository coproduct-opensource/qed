//! The private author-identity file: which payees count as one author
//! (`Savings.St.who`; owner decision, 2026-11-29: the owner's wallets are
//! one author). It names unpublished wallets, so it is never committed: the
//! reader refuses a file inside a git work tree or readable by anyone but
//! its owner, and nothing that publishes prints it.
//!
//! ```json
//! {"schema": "qed-author-identities/1",
//!  "identities": [{"identity": "0x…", "wallets": ["0x…", "0x…"]}]}
//! ```
//!
//! `identity` is the address an identity's share is paid to. A payee in no
//! group is its own identity.
use std::path::Path;

pub const SCHEMA: &str = "qed-author-identities/1";
/// The variable the desk and the site read the file's path from; unset,
/// every payee is its own identity.
pub const VARIABLE: &str = "NUCLEUS_SAVINGS_IDENTITIES";

pub type Address = [u8; 20];

/// One identity and the wallets that count as it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    pub identity: Address,
    pub wallets: Vec<Address>,
}

fn address(text: &str) -> Result<Address, String> {
    let t = text.trim().trim_start_matches("0x");
    if t.len() != 40 {
        return Err("an address is 20 bytes of hex".into());
    }
    let mut out = [0u8; 20];
    for (i, b) in out.iter_mut().enumerate() {
        *b = t
            .get(i * 2..i * 2 + 2)
            .and_then(|h| u8::from_str_radix(h, 16).ok())
            .ok_or("an address is 20 bytes of hex")?;
    }
    Ok(out)
}

/// The groups in `text`. Refused: another schema, an unreadable address, a
/// wallet in two groups, or an identity that is another group's wallet.
pub fn parse(text: &str) -> Result<Vec<Group>, String> {
    let v: serde_json::Value = serde_json::from_str(text).map_err(|e| e.to_string())?;
    if v.get("schema").and_then(|s| s.as_str()) != Some(SCHEMA) {
        return Err(format!("not a {SCHEMA} file"));
    }
    let mut groups = Vec::new();
    let field = |g: &serde_json::Value, k: &str| g.get(k).cloned().unwrap_or_default();
    for g in v
        .get("identities")
        .and_then(|i| i.as_array())
        .ok_or("no identities")?
    {
        let identity = address(
            field(g, "identity")
                .as_str()
                .ok_or("an identity without its address")?,
        )?;
        let wallets = field(g, "wallets")
            .as_array()
            .ok_or("an identity without wallets")?
            .iter()
            .map(|w| address(w.as_str().unwrap_or("")))
            .collect::<Result<Vec<_>, _>>()?;
        groups.push(Group { identity, wallets });
    }
    for (i, g) in groups.iter().enumerate() {
        for (j, h) in groups.iter().enumerate() {
            if i != j && (h.wallets.contains(&g.identity) || h.identity == g.identity) {
                return Err("an identity belongs to two groups".into());
            }
            if i < j && g.wallets.iter().any(|w| h.wallets.contains(w)) {
                return Err("a wallet belongs to two identities".into());
            }
        }
    }
    Ok(groups)
}

/// Why a path may not hold the file, if it may not.
pub fn unfit(path: &Path) -> Option<String> {
    let full = path.canonicalize().ok()?;
    if full.ancestors().any(|a| a.join(".git").exists()) {
        return Some(format!(
            "{} is inside a git work tree; the author identities name unpublished wallets",
            path.display()
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = std::fs::metadata(&full).ok()?.permissions().mode();
        if mode & 0o077 != 0 {
            return Some(format!(
                "{} is readable by others (mode {:o}); it must be 0600",
                path.display(),
                mode & 0o777
            ));
        }
    }
    None
}

/// The file at `path`, refused where [`unfit`] says so.
pub fn read(path: &Path) -> Result<Vec<Group>, String> {
    if let Some(why) = unfit(path) {
        return Err(why);
    }
    parse(&std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?)
}

/// The file [`VARIABLE`] names; none when it is unset.
pub fn from_environment() -> Result<Vec<Group>, String> {
    match std::env::var_os(VARIABLE) {
        None => Ok(Vec::new()),
        Some(p) => read(Path::new(&p)),
    }
}

/// The payee → identity pairs for payees keyed by `key(address, asset)`, for
/// every asset in `assets`: what `attribute_all` takes as `who`.
pub fn pairs<K>(
    groups: &[Group],
    assets: &[Address],
    key: impl Fn(&Address, &Address) -> K,
) -> Vec<(K, K)> {
    let mut out = Vec::new();
    for asset in assets {
        for g in groups {
            for w in g.wallets.iter().filter(|w| **w != g.identity) {
                out.push((key(w, asset), key(&g.identity, asset)));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::indexing_slicing)]
    use super::*;

    fn file(groups: &str) -> String {
        format!(r#"{{"schema": "{SCHEMA}", "identities": {groups}}}"#)
    }
    const A: &str = "0x00000000000000000000000000000000000000a1";
    const B: &str = "0x00000000000000000000000000000000000000b1";
    const C: &str = "0x00000000000000000000000000000000000000c1";

    #[test]
    fn groups_parse_and_pair_by_asset() {
        let g = parse(&file(&format!(
            r#"[{{"identity": "{A}", "wallets": ["{A}", "{B}"]}}]"#
        )))
        .unwrap();
        assert_eq!(g[0].wallets.len(), 2);
        let p = pairs(&g, &[[0x33; 20], [0x44; 20]], |w, a| (w[19], a[0]));
        assert_eq!(
            p,
            vec![((0xb1, 0x33), (0xa1, 0x33)), ((0xb1, 0x44), (0xa1, 0x44))]
        );
    }

    #[test]
    fn overlapping_groups_and_other_schemas_are_refused() {
        let two = format!(
            r#"[{{"identity": "{A}", "wallets": ["{B}"]}}, {{"identity": "{C}", "wallets": ["{B}"]}}]"#
        );
        assert!(parse(&file(&two)).unwrap_err().contains("two identities"));
        let nested = format!(
            r#"[{{"identity": "{A}", "wallets": ["{B}"]}}, {{"identity": "{B}", "wallets": ["{C}"]}}]"#
        );
        assert!(parse(&file(&nested)).unwrap_err().contains("two groups"));
        assert!(parse(r#"{"schema": "other", "identities": []}"#).is_err());
        assert!(parse(&file(r#"[{"identity": "0x12", "wallets": []}]"#)).is_err());
    }

    /// The file names unpublished wallets: refused inside a work tree.
    #[test]
    fn a_file_inside_a_work_tree_is_refused() {
        let here = Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
        assert!(unfit(&here).unwrap().contains("git work tree"));
    }
}
