# QED: who in the market is not us

2026-11-29. Model `proofs/commerce/Parties.lean`; code
`contracts/site/src/market/parties.rs` and `src/market/prefetch.rs`; commands
`nucleus-site market-private`, `roster-build`, `roster-check`, `market-parties`.

## Why

On 2026-11-28 the question "has anyone not us posted, bought or sold?" was
answered by hand: about 260 `eth_getLogs` calls over the board's and the
vaults' whole history, several minutes each time, and then a guess. The
published index (`market-capture`) elides every party but the three
published wallets, so it cannot be asked. And the only list of our addresses
at hand was the authors' wallets, so four funded sellers could not be told
from our own agents' keys.

**The wrong belief, recorded:** "an address absent from the authors' list is
not ours". Our agents' keys (a ladder buyer's funding key, testnet sellers
and buyers) are not authors' wallets. `mutant_authorsOnly` in the model is
that rule; it marks an agent key outside.

## What it does

- **Private index.** `market-private INPUT INDEX` runs the published index's
  own `scan`, unfiltered, into a file kept outside any repository (mode 0600;
  a path inside a git work tree is refused). It resumes from the index's
  cursor when that block still has the hash it recorded, else it scans from
  the deploy blocks (the board at 57,107,834, the vaults at 57,107,775 and
  56,772,992, already in the input).
- **Roster.** `roster-build INPUT OWNER_DIR WALLETS OUT` lists our addresses:
  the wallets the site publishes, the authors' wallets, and every `*.address`
  file under the owner's directory (public addresses only; key files are
  never read). A file named `*.address` that does not hold one address is an
  error, not a skip.
- **The question.** `market-parties INDEX ROSTER OWNER_DIR` classes every
  poster, buyer and seller as published, author, agent or outside, and prints
  counts and 8-hex prefixes, never an address whole. It refuses while an
  `*.address` file under the owner's directory is not on the roster
  (`roster-check` alone does the same check): a roster older than a key would
  class that key outside.
- **Speed.** Reads are unchanged; their timing is not. On the scan's first
  log window, every later window of the same filter is fetched with three
  workers across the network's `rpc` and `rpcs`, and a window no endpoint
  serves whole is split in five, as `Chain::logs` does in the agents.

## What is proved

- `replay_append`: replaying events in two parts is replaying them whole.
- `resume_sound`: an index scanned on one chain and resumed on a later chain
  equals a scan of the later chain from the deploy blocks, assuming a block
  hash commits to the blocks before it (`Commits`, the one hypothesis).
  `resume_on_growth`: on a chain that only grew, the resume is always taken.
  The mutant `scanWith { checkHash := false }` keeps a replaced block's post
  on a reorg that meets `Commits` (`reorg_commits`): a counterexample to
  `resume_sound` itself. The Rust side of the resume rule is the existing
  test `an_incremental_scan_equals_a_full_one_and_a_reorg_rescans`.
- `outside_iff_unlisted`, `exclusive`, `role_backed`: an address is outside
  exactly when it is on no list; it has one class; a class other than outside
  is backed by its list.
- `outsiders_exact`: an address is reported as an outside seller (buyer,
  poster) exactly when a funded order (post) names it in that role and it is
  on no list.

## Measured, 2026-11-29

Method: `nucleus-site market-private contracts/site/input/arbitrum-sepolia.json
INDEX` on a Mac, endpoints publicnode (49,999-block windows), mainnet.base.org
and tenderly; then `market-parties`.

| run | blocks | calls (requests) | time |
|---|---|---|---|
| by hand, 2026-11-28 | board and one vault | about 260 | several minutes per question |
| full, first version (each failed request backed off up to 2 minutes per endpoint) | 56,772,992 to head | — | stopped after 8 minutes |
| full | 56,772,992 to 63,648,217 | 177 (318) | 17.4 s |
| resumed from that cursor | 63,648,218 to 63,648,327 | 2 (5) | 0.4 s |

**A corrected assumption:** the first version sent each request through
`ledger::rpc`, which waits out a rate-limited endpoint with backoff (2 to 64
seconds, about two minutes) before the next endpoint is asked. With three
endpoints and rotation, that is the likely cause (not measured: the run was
stopped, not traced); the same calls with one attempt per endpoint took 17 s.
The prefetcher now asks each endpoint once (`ledger::rpc_once`) and only
`scan`'s own fallback call waits (`patient`: 5, 15, 45 s).

**Result** (roster: 3 published wallets, 30 authors' wallets, 6 agent keys):
no poster and no buyer is outside. Of 13 funded orders, 4 sellers'
addresses (11 orders) are on no list. That says they are not on our roster,
not that they are not ours: an agent whose key has no `*.address` file is
not on it either.
