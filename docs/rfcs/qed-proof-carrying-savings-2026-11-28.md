# QED: proof-carrying savings

2026-11-28. Models `proofs/commerce/Savings.lean`, `Window.lean` and
`Payout.lean`. Code: `contracts/savings` (the split), `contracts/agents`
(`desk.rs`, `watch.rs`, `seller.rs`, `savings.rs`, `payout.rs`),
`contracts/agents/src/referral.rs` (the referral),
`contracts/savings/src/walk/export.rs` (the walk),
`contracts/site/src/market/savings.rs` (`/market`).

## What it is

A buyer posts a task with a cap (`maximumAmount`). A seller that fulfils it
for less saves the buyer the difference. The saving is measured from the
chain, and it is split:

| party | share of the saving | when it is 0 |
|---|---|---|
| the referrer bound into the funded order | 30 %, rounded down | the order names no referrer |
| the authors of the lemmas the settled proof reused | 20 %, divided equally among the distinct authors, each share rounded down | the proof reused no seller's declaration |
| the buyer | the rest, and every rounding remainder | never below half |

Worked example (`Savings.Examples.s0006_split`, replayed in
`contracts/savings/src/tests.rs`): S0006 posted at 40 USDC, settled at 25,
referred, one author. Saving 15 USDC: 4.5 to the referrer, 3 to the author,
7.5 to the buyer.

Owner decisions, 2026-11-28:

- an offer window in which the lowest offer wins, ties to the earliest;
- the split 30 % referrer / 20 % lemma authors / 50 % buyer, the remainder
  to the buyer;
- v1 is paid off chain by the buyer's desk after settlement, checkable from
  the chain. A v2 vault, splitting at settlement, comes later.

## Owner decision 6 is superseded

Decision 6 was "the first offer that passes review wins". It is superseded
on 2026-11-28 by the offer window.

The reason: with the first offer winning, a seller has no reason to offer
less than the cap. The first passing offer is at the cap, so the saving is
always zero and there is nothing to split. Every settlement on Base so far
paid its post's cap (`on_base_no_settlement_saved_its_buyer_anything` in
`contracts/site/tests/market.rs`). With the lowest offer in a window
winning, the saving is whatever competition finds.

The old rule stays the default. A desk collects offers only with
`NUCLEUS_OFFER_WINDOW=W` (seconds) or `Desk::collect_offers(W)`.

## The window (`Window.lean`)

The window opens at a post's first offer that passes review. It closes `W`
seconds later, or at the post's funding deadline if that is sooner. At the
close, each held offer is reviewed again at the closing time: its order must
still leave 60 s to relay `fund`. Of the offers that pass, the least amount
is signed for, and the earliest of equal amounts. The others are refused as
`outbid`. If none passes, nothing is signed and the next offer opens a new
window.

Proved:

- `signs_min`: the signed offer was held, passed the second review, and is
  no dearer than any held offer that passed; of equals, it arrived first.
- `single_winner_preserved`: at most one signature, so the row's
  `LadderMulti` `.offer` act happens at most once.
- `no_sign_before_close`.
- `window_within_fundBy`.

Each has a mutant that is decided to fail: first-offer, first-held,
later-of-equals, no second review, a second window, no funding cap.

### What changes on the wire for sellers

| | a desk without a window | a desk with a window |
|---|---|---|
| `POST /task/<id>/offer` | `200` with `PAYMENT-SIGNATURE`, or a refusal (unchanged) | `202 {"ticket", "closesAt"}`, or a refusal |
| `GET /task/<id>/offer/<ticket>` | `404` | `202` while open; then `200` with `PAYMENT-SIGNATURE` to the winner, `409` outbid to the rest |

The ticket is the offered order's digest. Only the seller key that offered
can read its answer (DPoP, as for every route). A seller built from this
change takes either reply. A seller built before it reads a `202` as a
refusal, so it never funds an order it was not signed for. It loses that
post, and nothing else.

`qed-deliveries` gains two refusal reasons, `outbid` and `bad-referral`. A
held offer is recorded once, at the close, with how it ended.

## Referrals

A seller binds a referrer by its order's salt:

```text
salt = keccak256("NucleusReferralV1" ‖ referrer (20 bytes) ‖ nonce (32 bytes))
```

It sends the opening in the offer, as `extra.referral = {referrer, nonce}`.
The desk opens the salt before it signs, and refuses a bad opening as
`bad-referral`. The buyer's signature covers the order digest, and the
digest covers the salt, so the referrer is fixed at funding and cannot be
added or changed later (`Savings.referral_bound_before_funding`). No new
vault is needed.

The desk takes the referral out of the header before the vault's review
(`referral::split`) and opens the salt with it after. So the payment
echoes the plain requirements, which a seller recomputes from its order. An
unreferred header is byte for byte what it was before. A desk built before
this change refuses an offer that carries `extra.referral`, because `Extra`
is `deny_unknown_fields`, and reports it as malformed.

Self-referral is allowed. A seller that names itself collects 30 % of the
saving its own lower price made. It never collects more than the buyer saved
(`seller_revenue_monotone`: everything the split pays to anyone but the
buyer falls as the price rises).

## The proof guests are untouched (2026-11-28)

*I assumed an appended, never-called function in the vendored checker
could not move a guest's image ID.* I was wrong. `verify-programs` on PR 26
built the order program as `6971a1f6…` against the published `bfe27f64…`
(`IMAGE_ID_ORDER_FMT2S`, which the deployed vault and every live post name),
and the base program as `ecd77d4b…` against the recorded `382c2175…`. VENDOR
item 12 had already recorded an image moving without any check changing.

So nothing the guests build was changed:

- The walk and the digests are a separate export reader in `qed-savings`
  (`src/walk/export.rs`). It reads NDJSON and v2 itself and uses only
  `nanoda_lib`'s unchanged public `is_kernel_reserved`.
- The referral moved from `nucleus-proof-commerce`'s `vault/wire.rs` to the
  desk (`contracts/agents/src/referral.rs`).
- `git diff origin/main -- contracts/proof-acceptance crates Cargo.toml
  Cargo.lock` is empty.

The reader was checked against the checker's tables it replaced. Keyed by
the new reader, the whole `lean4export Init` export gives the committed
exclusion set byte for byte: 57,425 keys, SHA-256 `ef997b9f…`.

## Who authored a reused lemma

A settled artifact is walked from its proof through the type and value of
every constant reached (`walk::export::used_constants`).
Kernel-reserved names are left out. Each seller-side declaration is keyed
by its name and by Merkle digests of its type and value. The digests do not
depend on the export's back-references: the bounty's v2 artifact and the
NDJSON fixture give the same digests. The provenance index maps a key to the
payee of the first settlement whose artifact carried it. The authors of a
settlement are the payees the index names for its keys, distinct, less its
own seller (`Savings.authorsOf`, `authors_from_artifact`).

### Library declarations: a v1 limit, measured

*I assumed a seller's artifact holds only declarations the seller wrote. It
does not.* The Nucleus fixture's seller side, and the 285-byte artifact
settled four times for the bounty, are each four declarations: `rfl`,
`Nat.add_succ`, `Nucleus.helper`, `Nucleus.proof`. The artifact re-exports
two Lean library declarations that its statement did not carry.

Under a pure first-carrier rule, the first seller to settle such an artifact
is credited with `rfl` and `Nat.add_succ`. Every later proof that carries
them would then pay that seller part of the authors' 20 %.

The fix, owner decision 2026-11-28: an exclusion set. `lean4export Init`
with Lean 4.30.0 and the exporter statements use, hashed into 57,425 keys,
is committed as `contracts/savings/library/lean-4.30.0-init.exclude` (method,
export SHA-256 and timings in `library/README.md`). No declaration in it
earns a share (`Savings.excluded_never_earns`, mutant S12). On the bounty's
settled artifact the set leaves out `rfl` and `Nat.add_succ`, and only
`Nucleus.helper` and `Nucleus.proof` remain attributable
(`contracts/savings/src/walk/tests.rs`). Author shares are paid only while
the set is present; without it the 20 % stays with the buyer.

Still credited to a first carrier: declarations of `Std` or `Lean`, which
the set does not cover, and library declarations whose terms differ under
another toolchain. A change of the statements' Lean version needs a new set.
Every key that appeared on the statement side of a statement read is also
left out.

The other v1 limits:

- only artifacts settled through the indexed vaults count;
- base-library authors do not count until a base is registered.

## Payout, v1 (`Payout.lean`)

Each share (an order, a role, a party, an amount) is paid by one EIP-3009
`transferWithAuthorization` from the buyer's wallet. Its nonce is
`keccak256("NucleusSavingsPayoutV1" ‖ order ‖ role ‖ party ‖ amount)`.

The token records a used nonce and refuses it again. So exactly-once is the
token's state, not the desk's memory. After a restart, the desk asks
`authorizationState` and pays only what is unpaid. Anyone holding the split
can recompute each nonce and ask the token whether that share was paid.

A share is paid only when the wallet covers it on top of what open rows
could still be funded for.

Proved:

- `paid_once`;
- `only_owed`;
- `no_overcommit`, which extends `LadderMulti.no_overcommit` to payouts from
  the same wallet;
- `restart_safe`.

Each has a mutant decided to fail.

## `/market`

`market.json` carries, per settled order, `saving` (the cap, the amount, the
saving, the referrer and the split). The top level carries `savings`,
naming the model and the rule. The page adds "saved N USDC (M of it to the
referrer)" to a post's state.

A referral reaches the page through the site input's `referrals`. It counts
only when it opens the order's salt, as decoded from the vault call, so the
input cannot add a referral the order did not bind.

## Not yet

- **Payout gas through the relayer.** I assumed the buyer funds through the
  relayer, so payouts could go the same way. It does not: the seller relays
  `fund`, and the buyer never sends it. The relayer admits a
  `transferWithAuthorization` only from a seller that an allow-listed vault
  paid, and only within what the vaults paid it (rules T-1 to T-9, bounded
  by claims under T-6). A buyer-signed payout fails T-6. Relaying payouts
  needs a new relayer rule. That rule would admit a transfer whose nonce is
  a payout nonce, bounded by a split it recomputes from the chain. It is a
  change to a production service's effects, so it is the owner's call. Until
  then the desk pays with the buyer's own gas: the bounty buyer already
  posts and withdraws with it.
  Owner decision, 2026-11-28: payouts stay on the buyer's own gas, with no
  relayer rule. Before each payout the desk checks that the wallet's ether
  covers its gas (priced at 120,000 gas at the node's price plus 5 %). A
  payout it cannot afford is journaled `owed`, reported as an ALERT in the
  status file's `lastError`, and not attempted
  (`Payout.no_unaffordable_send`, mutant P4).
- **Authors on `/market`.** The page does not walk artifacts, so author
  shares read 0 there and their 20 % reads as the buyer's. A desk that pays
  authors will disagree with the page until it does.
- **Live checks.** Neither the improvement bounty on S0001 nor a referred
  lower offer on a live row has run.
- **What the page showed, 2026-12-01.** At block 64,488,146 two settled ladder
  orders carried a saving: 39.99 and 39.98 USDC under a 40 USDC cap, no referral
  bound, all to the buyer. `/market` printed only ", saved 0.01 USDC". A check
  of the live page for the word "saving" found none and was first read as "the
  page shows no savings"; it says "saved". The page now prints the whole split,
  "referred by", and each payout the site input lists (`mainnet.payouts`, the
  desk's `paid` journal lines), checked against the split: the nonce must be the
  desk's `payout::nonce` and the share the one the order owes. No payout is
  published yet: payouts live only in the desk's host journal and on chain, and
  reach the page only when the input lists them.
- **`post-tasks --plan` (2026-12-01).** `post-tasks` posted with no step that
  changes nothing; `--plan` reads the task files, board, key file
  (`Keys::read`), wallet, gas and journals, prints every effect and the first
  check that would stop each row by the run's own predicates, and starts,
  creates and sends nothing.
- **An upgrade dropped the library (found 2026-12-01).** Nucleus `qed-host
  upgrade-ladder` wrote the unit with no `NUCLEUS_SAVINGS_*` and a manifest
  without the library's files, so a desk installed with `--savings-library`
  stopped paying authors after any upgrade. Fixed on a Nucleus branch
  (`LadderUpgrade.no_silent_savings_drop`), not yet deployed.
- **The v2 vault**, which splits at settlement, is not built.

## Published attribution, checked by the site (owner decision 2026-11-28)

The desk publishes each settled order's attribution in its signed delivery
record. It writes one `{"attribution": {order, authors, excluded}}` line per
order, and the signed summary carries them as `attributions`. Authors are
payee keys, never addresses.

The site recomputes the attribution with the same code
(`qed_savings::walk`, feature `walk`). It reads every settlement in chain
order from the artifacts, policies and statements it holds. Each order in
`market.json` gets `attribution.check`, which is one of:

- `agrees`;
- `mismatch`, with both author lists, and the page shows "attribution
  mismatch";
- `not recomputed`, when this artifact or an earlier one is not held.

A summary with no attributions serializes exactly as before. Two kinds of
older software read the new lines badly:

- A desk older than this change counts an attribution line as unreadable.
  It shows the line as unreadable; it does not hide it.
- A site older than this change refuses a summary that carries
  `attributions`, because the summary type is `deny_unknown_fields`.

Measured on the Base fixture (`a_tampered_published_attribution_is_flagged`):

- **Recomputation:** the site holds the artifact of all 11 settlements and
  recomputes every one.
- **Authors (corrected 2026-11-28):** the first settlement has no author.
  Each of the next ten has one. *I first wrote that this author was the
  authors' 1 USDC trade of the bounty. It is not.* The credited payee
  (`0xee71…`) is the first carrier, order `0x91e7…`: the first relayed
  trade on the earlier vault, which joins no post. All 11 settlements carry
  the same 285-byte artifact.

## The payout, wired

- **Referral in the journal.** The desk journals a signed order's referral
  as a `referred` line, just before its `signed` line, in the row's own
  journal. Journals written before this change have no such line and replay
  as before. The live S0001 and S0007 journals (`out`, `out-fmt2s`) replay
  unchanged; this repository does not hold them, so the test reads them
  from `QED_JOURNALS`.
- **Payment before `settled`.** When a checked settlement joins its row, the
  loop calls `Market::savings` before it journals `settled`. The call gets
  the post's cap and the journaled referral. It publishes the attribution
  and pays each share.
  - A share it pays, or finds already paid on the token, is journaled
    `paid`.
  - A share the wallet does not cover on top of the other rows'
    commitments is journaled `owed`. Every later step tries the owed shares
    first.
  - A crash anywhere pays nothing twice. The token holds each nonce
    (`Payout.paid_once`), and a `paid` line carries the share's nonce,
    checked when the line is read.
- **Authors.** The desk reads every `Settled` of the vaults in
  `NUCLEUS_SAVINGS_VAULTS` (`ADDRESS:FORM:FROM_BLOCK`, second or third form),
  merged in chain order. It takes artifacts and orders from `settle`
  calldata, and statements and published proofs from
  `NUCLEUS_SAVINGS_LIBRARY`, a directory in the site's input layout. Without
  both, no author is paid. `install-ladder` sets the library only when the
  scope equals the site's market vaults (owner decision 2026-11-28;
  `LadderDesk.savings_scope` in nucleus). On the Base fixture the desk, reading
  as it reads the chain, gives the site's numbers: 2 unknown and 9 crediting
  `0xee71…`, or 2 and 9 crediting no one with the bounty artifact published
  (`the_desk_and_the_site_agree_on_the_base_fixture`).

## No credit for public or self (owner decision 2026-11-28)

A declaration earns no author share when either of these holds:

- **(a) It was public before the settlement that introduced it.** "Public"
  means it is in one of three places:
  - any statement export the reader holds (public at every block);
  - the library exclusion set;
  - a proof file listed in `published.json` as `{artifact, policy,
    fromBlock}`, public from blocks after `fromBlock`.

  Such a declaration enters no index (`Savings.no_credit_for_public`,
  mutant S13). An earlier, non-public introducer keeps its credit.
- **(b) The would-be author is the settlement's seller, or the buyer who
  pays it.** Both are compared as payee keys (address and asset)
  (`Savings.no_self_credit`, mutant S14). A settlement whose buyer the
  published index elides cannot be checked for (b). It reads as unknown,
  and it still extends the index.

The desk and the site read the same files: `published.json` and
`artifacts/` in the library, or in the site's input.

Measured on the Base fixture
(`on_base_a_proof_published_before_its_first_settlement_earns_no_one_a_share`):

| `published.json` | settlements | unknown (buyer elided) | crediting `0xee71…` | crediting no one |
|---|---|---|---|---|
| absent | 11 | 2 | 9 | 0 |
| the bounty artifact from block 57,024,789 | 11 | 2 | 0 | 9 |

The authors' 1 USDC trade (`0xa2f1…`) is one of the two unknowns. It
credits no one in either row, and nothing credits it.

**What the rule does not settle on its own.** With no `published.json` the
nine later settlements still credit the first carrier, for two reasons:

- No statement carries the proof.
- The first carrier's payee is neither their buyer (`0x20f1…`, the bounty
  buyer with USDC) nor their seller. The authors' wallets are separate
  payees, and (b) compares payees, not owners.

So credit stops only if the proof file was public before block 57,024,790.
The proof (`suffix.ndjson`, with the same digests, and
`site/input/artifacts/ec7444….bin`) entered the public repository in its
first commit, 2026-11-12 22:52 −0500. Mapping that time to a Base block
takes a block-timestamp read, which this change did not make. The entry in
the table above is the test's assumption, not a measured block. The real
`published.json` entry, with the first block whose timestamp is at or
after that commit, is the authors' to write.

## One author, several wallets (owner decision 2026-11-29)

The owner's wallets count as one author. Rule (b) above compared payees, so
an owner with several wallets could take several author shares, and could be
credited by one of its own wallets selling or buying. Now both sides compare
**author identities**:

- **The map.** A private file, `qed-author-identities/1`, lists each
  identity's address and the wallets that count as it. The desk and the site
  read it from the path in `NUCLEUS_SAVINGS_IDENTITIES`. It names unpublished
  wallets, so it is never committed: the reader refuses a file inside a git
  work tree or one readable by anyone but its owner
  (`qed_savings::walk::identities::unfit`). A payee in no group is its own
  identity, and with the variable unset nothing changes.
- **The model (`Savings.lean`).**
  - `whoOf` maps a payee to its identity, and `authorsOf` lists identities.
  - The seller's and the buyer's identities are excluded (`no_self_credit`,
    restated).
  - `one_share_per_identity`: a record lists each identity once.
  - `identity_paid_once`: whatever wallets map to an identity, it is paid at
    most one `perAuthor`.
  - `per_author_antitone`: fewer authors never lowers anyone's share, so
    merging leaves every other author at least what it had.
  - Mutant S15 (`identity := false`, per wallet): the owner's two wallets
    take two of three shares (2 USDC of a 3 USDC pool) where the identity
    takes one of two (1.5), and the other author drops from 1.5 to 1.
- **Payout.** The desk pays an identity's share to the identity's address,
  by payee key for the order's asset, even when that address never settled
  anything.
- **Check.** The site recomputes the desk's published attribution with the
  same map when it holds it. Without it, a merged attribution reads as a
  mismatch, which is the honest result for a reader who cannot see the map.
  An outside reader cannot recompute the merge: the map is exactly what
  links the owner's wallets. A refused map file makes every check say so,
  rather than checking as if nothing were merged.
- **The owner buying.** When the paying buyer is one of the owner's
  wallets, none of the owner's wallets is an author of that settlement
  (`owner_buying_pays_owner_nothing`). Today every buyer is the owner's, so
  the owner's own lemmas earn nothing until someone else buys.

**Corrected assumption.** The brief said merging "never increases the total
paid". It can, by rounding: a 10-unit pool over three authors pays 9, over
two it pays 10 (`merging_can_raise_the_pool_paid`). What merging never does
is pay one identity twice or lower another author's share; the split's total
is the saving either way (`split_exact`).

**A model slip the examples caught.** The first version of `step` did not
carry `who` forward, so the map was lost after the first event and the
two-wallet example still listed both wallets. The `decide` examples failed
until `step` kept `who`.

### `published.json`, measured

`contracts/site/input/published.json` lists the bounty proof
(`ec7444…`, policy `0x91370b…`) as public from block **56,757,902**:

- The artifact entered the public repository in commit `53d6f1d`, author and
  committer time 1794541956 (2026-11-13 03:52:36Z).
- The first Base block with a timestamp at or after it is 56,757,902
  (1794541956); block 56,757,901 is 1794541955. Bisected over
  `eth_getBlockByNumber` on 2026-11-29.
- An earlier note gave 56,757,722, which is the block at 1794541920, 36
  seconds before this commit. Which commit that time came from was not
  recorded. Both blocks are before the first carrier's settlement
  (57,024,790), so the attribution is the same either way: the nine later
  settlements credit no one (`the_desk_and_the_site_agree_on_the_base_fixture`).
