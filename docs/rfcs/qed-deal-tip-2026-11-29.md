# QED: tip mode, a proven deal for a shopper

2026-11-29. Model: `proofs/commerce/DealTip.lean`. Nothing is built to it
yet: this RFC is for the owner to read before step 2 (the order program).

## What it is

A buyer wants an item: in the running example, a pair of running shoes in
one model, US 10.5 D, new. It will buy only at a true low, at or below the lowest price
for that item over the last two years. It posts that want with a cap, the
price it would pay with no help ($140).

A finder who knows a deal offers a **tip**:

- an **attested claim**: a TLS attestation showing that the retailer's own
  server displayed the item, size and condition, in stock, at price P,
  at time t, in a session the finder bound to this offer;
- a **commitment** `H(code)` to what the buyer needs in order to buy at P:
  a promo code, or the page's address when the price needs no code.

Tips go into the offer window of `Window.lean`. The window keeps the
lowest attested price, and the earliest of equal prices. The buyer funds
only the **finder's fee**: the referrer share of the saving `cap − P` that
`Savings.split` computes, 30 % rounded down. The finder is paid when it
reveals a code whose hash is the one it committed to, by the delivery
deadline. Past the deadline with nothing revealed, the fee goes back to the
buyer and the finder takes a strike.

With the shoe numbers (`DealTip.Examples`):

| | |
|---|---|
| cap | $140 |
| signed history's low over two years | $89 |
| attested price | $85 |
| saving | $55 |
| finder's fee (30 %) | $16.50 (`shoe_fee`: 1650 cents) |
| buyer pays | $85 at the retailer + $16.50 fee = $101.50, against $140 |

A $95 tip is refused, because it is not a low (`not_a_low`). A tip whose
attestation is two hours old is refused (`stale`), and so is a tip for the
wrong size (`wrong_size`). A reveal of the wrong code is not paid, and past
the deadline the fee is refunded with a strike to the finder
(`bad_reveal`). Of two tips, $85 and $80, the $80 tip wins
(`lower_wins`).

## The trust boundary

The model takes three things on trust, as parameters (`DealTip.Ctx`):

1. **`attested`**: that the attestation shows what the retailer's server
   sent. With TLSNotary this rests on the **notary**, the party that took
   part in the TLS session and signed the presentation. A notary that
   colludes with the finder can sign a page the retailer never served.
   The example `lying_notary_pays` shows this in the model: with an
   attestation check that accepts anything, a $1 claim is paid.
2. **`signed`**: that the price history carries its source's signature.
   Believing the low means believing that source.
3. **`hash`**: that the commitment binds one code (no collisions).

Every theorem is stated under these and says nothing more about the
retailer than they do. `trust_boundary` makes the dependency explicit: a
paid tip's claim is one `attested` accepted. What the model adds is the
protocol around the three: what is reviewed, what is paid, when, and to
whom.

Not covered by the model:
- whether the code still works when the buyer uses it (the attestation
  shows it worked at time t);
- the buyer's own purchase, delivery and returns;
- the retailer's terms (see "Before a live test").

## Theorems (`proofs/commerce/DealTip.lean`)

| theorem | says |
|---|---|
| `pays_only_proven_saving` | A paid tip passed review: attested, bound to this offer, the post's item, size and condition at an allowed retailer, fresh, priced under the cap and at or below the signed low over the span, from a history that reaches back the whole span. Its fee is the model's. |
| `fee_bounded_by_saving` | A funded fee is at most 30 % of `cap − P`. |
| `no_pay_without_reveal` | The step that pays is a reveal, by the deadline, of a code whose hash is the committed one, of a funded and unrefunded tip. |
| `bad_reveal_refunds` | A funded tip unrevealed past its deadline is refunded, and its finder takes a strike. |
| `no_pay_after_refund` | A refunded tip is never paid. |
| `lowest_attested_wins` | What the window signs for is `Window.signs_min` over what it was fed, and everything fed passed review. |
| `stale_attestation_refused` | A tip whose attestation is older than the post allows changes nothing. |
| `not_a_low_refused` | A tip above the signed low over the span changes nothing. This includes a span with no observations. |
| `trust_boundary` | A paid tip's claim is one `Ctx.attested` accepted. |

The model is the `Rule` with every switch in place. Each mutant turns off
one switch. Each has a `decide` example where it admits what the model
refuses, and a model example that refuses the same case:

| switch off | mutant admits | model example |
|---|---|---|
| `attest` | an unattested $1 claim, paid | `unattested_unpaid` |
| `session` | an attestation made for offer 1, under offer 3 | `session_bound` |
| `fit` | the wrong size | `wrong_size` |
| `fresh` | a two-hour-old attestation | `stale` |
| `low` | $95 against a $89 low | `not_a_low` |
| `feeSplit` | a fee of the whole $55 saving | `shoe_fee` |
| `reveal` | payment on funding alone | `fund_alone_unpaid` |
| `refund` | an unrevealed fee kept in escrow, no strike | `bad_reveal` |
| window `minimum` | the $85 tip funded over the $80 one | `lower_wins` |

`lake build` passes with all 15 modules. There is no `sorry`,
`native_decide` or `axiom`. Every theorem's axioms are pinned with
`#guard_msgs`: `propext` and `Quot.sound` only.

## Research, 2026-11-29

Sources are web search results from 2026-11-29. Several are secondary
(blogs, issue trackers), and that is marked where it matters.

### TLS attestation

| option | trust model | Rust verifier | in a zkVM | license / maturity |
|---|---|---|---|---|
| **TLSNotary** (MPC-TLS, notary-signed presentation) | A notary takes part in the TLS session; an offline presentation inherits trust in that notary. An interactive mode has no notary, but the verifier must be online during the session. | Yes. `Presentation::verify` is in the `tlsn` crates (Rust). | Reported running inside SP1 at about 30M cycles (a third-party project). vlayer runs web proofs on RISC Zero. | MIT / Apache-2.0. Pre-1.0: the roadmap puts 1.0 and crates.io publishing in H2 2026. |
| **vlayer** web proofs | TLSNotary underneath. vlayer runs its own notary, which "needs to be trusted". | Solidity verifier over a RISC Zero proof | Yes, by design (RISC Zero). | Live since 2025. The notary roadmap was not found. |
| **Reclaim** | Proxy witnesses, chosen at random and backed by economic incentives. The target server can detect the proxy. | Not found | Not found | Not checked |
| **Opacity** | TLSNotary MPC, with notaries in a TEE (SGX) and EigenLayer economic security | Not found | Not found | Not checked |
| **zkPass** | Proxy witness in production, MPC as a backup | Not found | Not found | Not checked |

Sources: [TLSNotary DefCon 2025 workshop](https://tlsnotary.org/blog/2025/08/07/defcon/),
[TLSNotary DevCon 2024 workshop](https://tlsnotary.org/blog/2024/11/14/devcon/),
[tlsnotary/tlsn](https://github.com/tlsnotary/tlsn) (license),
[tlsn in SP1, orc-zktls-oracle](https://github.com/felduque/orc-zktls-oracle),
[deterministic wasm presentation verifier PR](https://github.com/kynesyslabs/node/pull/1238),
[vlayer web proof architecture](https://vlayer-book-2k6sw4raf-vlayer.vercel.app/appendix/architecture/web_proof.html),
[vlayer web proofs](https://vlayer.xyz/blog/web-proofs-for-web3-applications-1),
[zkTLS explained (secondary)](https://bex.co/blog/2026/01/13/zktls-verifiable-web-data-zero-knowledge-proofs),
[Chung research note on zkPass (secondary)](https://chungdailynote.substack.com/p/chung-research-note-2-zkpass).

### Price history and retailers

A two-year low needs two years of signed price history. A third-party
history service fills that gap only if its terms allow republishing lows
derived from its data. Our own index, made of attested observations, has
no such constraint, but it can't certify a span longer than it has existed.
The model refuses a history that does not reach back the whole span
(`covers`), so a test on our own index posts a shorter span and states it,
for example "lowest since 2026-12-01".

Some retailers' promotional codes are personal and non-transferable. A tip
that reveals a **public sale page**, where the price needs no code, shares
no code. The smallest test uses such tips, at one retailer that discounts on
the page, chosen after the review below.

### Recommendation for the smallest test

- **Attestation:** TLSNotary presentations, verified in Rust (`tlsn`),
  first off-chain in the desk's review and later in a RISC Zero guest. The
  trust assumption, stated plainly: **the buyer trusts the notary not to
  collude with the finder.** For the test, the notary should be one the
  finder does not run.
- **History:** our own attested index, with its span stated.
- **Retailer:** one that discounts on the page with no code. Tips reveal the
  sale page's address, not a code.

## The vault: no new contract needed

`NucleusVault3` settles an order against the program the order itself
names:

- `contracts/vault/src/NucleusVault3.sol:69`: each order carries
  `bytes32 program` and `address verifier`, both signed into its digest
  (`:94`, `:180-182`);
- `:292-298`: `settle` computes `journalDigest = sha256(ACCEPTANCE_TAG,
  chainid, vault, digest, keccak256(artifact))` and calls
  `IProofVerifier3(o.verifier).verify(seal, o.program, journalDigest)`.

So a new zkVM guest settles in the existing vault if it commits that
journal. Its image ID goes in the order's `program`, and the RISC Zero
verifier the vault already uses checks it. The fee and refund paths are
the vault's own: `refund` after `deliverBy` (`:314-321`) is the model's
bad-reveal refund, and `feeOf` (`:200`, the deployment's `feeBps`) applies to the fee amount.

**Privacy caveat on the reveal:** `settle` puts the artifact in calldata,
so anything revealed there is public. A sale page's address can be public.
A code cannot, because publishing it is exactly the sharing most terms
forbid. For codes, the artifact would carry the code encrypted to the
buyer's key, and the guest would prove that the ciphertext decrypts to a
preimage of `H(code)`. That is heavier and is left out of the smallest
test.

**The buyer's address** never goes on-chain. Shipping is between the buyer
and the retailer; tip mode never needs it.

## Order of work to a live test

1. **This RFC and `DealTip.lean`** (done here).
2. **The claim predicate in Rust**, with golden tests replaying the
   `DealTip.Examples` table, and the TLSNotary presentation check in the
   desk's review (off-chain).
3. **The order program:** a RISC Zero guest that verifies the presentation
   (or takes the desk's verified claim as input, as a first, weaker tier
   that says so on its face), checks the predicate, checks
   `H(revealed) = commit`, and commits the vault's journal. Then an
   audit, and a new program ID.
4. **The index:** attested observations for one item at one retailer,
   signed by our source key.
5. **A live test:** one want, one tip, a small cap.

## Before a live test

The data source's terms, the chosen retailer's terms, the choice of notary,
and the proving cost of the new guest are reviewed first. No accounts, API
keys or purchases are made until then.
