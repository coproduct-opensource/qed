# QED: an outside buyer posts, through a hosted inbox

2026-11-29. Model: `proofs/commerce/Inbox.lean` (this change). It builds on
`Window.lean` (imported), `Savings.lean` (the referral salt) and the
contracts as deployed. No service and no page exists yet; this document is
the plan they will be built to.

## Why

The market index has never seen a poster or a buyer that is not one of ours
(`market-parties`, 2026-11-29: 26 posts and 13 funded orders, every poster
and buyer on our roster). A saving needs a buyer whose cap is what it would
pay anyway, and sellers who compete under it. Today posting a task needs our
command-line desk, a funded Base wallet and an iroh node that stays up to
answer offers. The smallest version that lets someone else post removes the
last two requirements without giving us their key or their money.

## What the contracts already fix

* **The poster is the sender.** `NucleusBoard.post` sets
  `posterOf[id] = msg.sender`, and only that address may `withdraw`
  (`contracts/board/src/NucleusBoard.sol:67-85`). When the buyer sends `post`
  from its own wallet, the post is the buyer's, not ours.
* **Only the buyer's signature over the exact order funds it.**
  `NucleusVault3.fund` passes the buyer's EIP-3009 receive authorization to
  the token: to the vault, for the exact amount, valid through the order's
  `fundBy`, with the order's digest as nonce
  (`contracts/vault/src/NucleusVault3.sol:228-283`). The vault judges no
  signature; the token does. An inbox that holds no key cannot fund, change
  the amount, or redirect the deposit.
* **The contact is separate from the key.** A post carries `buyerNode` and
  `buyerAddress` (where sellers send offers) and `buyerKeyBinding` (which key
  orders are bound to). The inbox can be the contact while the binding stays
  the buyer's.

## The flow

1. **Statement.** The buyer picks an open row from the catalogue, or uploads
   a Lean statement, which the existing statement build checks (it builds,
   only the permitted axioms, its SHA-256, BLAKE3 and size). The buyer sets
   the cap, the funding deadline and the delivery deadline.
2. **Wallet.** The page connects the buyer's wallet (EIP-1193) and checks
   that its USDC covers the cap and its ether covers the `post` gas.
3. **Post.** The buyer's wallet sends `post`. The buyer pays the gas (owner
   decision, 2026-11-28: buyers pay their own). `buyerNode` is the inbox.
4. **Window.** The inbox receives offers over iroh, reviews each with the
   desk's `review_only`, and runs `Window.lean`'s rule: the window opens at
   the first offer that passes review, closes `W` later or at the post's
   funding deadline, and the winner is the least amount that still passes
   review at the close, ties to the earliest.
5. **Signature.** The inbox notifies the buyer (web push). At
   `/desk/<task>` the buyer sees the winner and its review evidence, and
   signs the order and its EIP-3009 authorization in the wallet. The inbox
   relays that signature to the seller, who funds and delivers as today.
6. **Refund.** After the delivery deadline an undelivered order shows a
   refund action; only the buyer can send it.

A referral link on `/post` carries `(referrer, nonce)`. The seller binds it
into the order's salt as today (`keccak("NucleusReferralV1" ‖ referrer ‖
nonce)`), and the 30 % referrer share of any saving follows
(`Savings.referral_bound_before_funding`). The people who bring buyers are
paid from measured savings.

## What `Inbox.lean` proves

Per post, with the window exactly the desk's (`Inbox.win_reach`: the inbox's
window state is `Window.run` of its events):

| theorem | what it says |
|---|---|
| `inbox_never_signs` | everything relayed is a signature the buyer sent |
| `relays_only_the_window_winner` | the relayed digest is the window's winner (with `Window.signs_min`'s conclusion), and its signer is the post's poster |
| `one_relay_per_post` | at most one relay |
| `no_relay_after_fundBy` | a relay leaves at least `lead` seconds before the order's funding deadline |
| `expired_never_relays` | once the winner can no longer be funded in time, no step relays |
| `no_sign_request_before_close` | a winner exists only after the window closed (`Window.no_sign_before_close`) |
| `stale_signature_refused` | a signature over any other order, including one from a window that was discarded, is never relayed |
| `referral_survives_relay` | the relayed salt is the one the winner's digest commits to, so a bound referral reaches the seller unchanged |

Mutants, each refuted by `decide` (`Inbox.Examples`): the inbox relays a
signature of its own making (I1), any signer (I2), any digest (I3), a second
relay (I4), a relay too late to fund (I5), a relay with the inbox's own salt
(I6). Examples: one offer; two offers, the lower relayed and the signature
over the dearer refused; an early signature refused; a late signature
expires; a wrong signer refused; a superseded window's signature refused; a
second signature not relayed; a referral relayed unchanged.

What the model takes as given: review (`review_only`) is a predicate on
offers, as in `Window.lean`; the digest determines the salt (the vault's
digest is over the whole order, salt included), modelled as `Ctx.saltOf`;
the signer is recovered from the signature, outside the model.

## The inbox's own boundary

The inbox API is a boundary under the DPoP mandate. The buyer's browser
holds a non-exportable DPoP key; sign-in is a wallet signature over a
challenge that names that key's thumbprint, so the session is bound to both
the wallet and the DPoP key. Every request carries a fresh DPoP proof
(method, URI, freshness, replay). A copied session confers nothing. The
inbox's authority is narrow by construction: it can hold offers and relay a
signature the buyer made; it cannot sign, fund, withdraw or refund.

## Not in v0

* Buyers without a crypto wallet, and card payment.
* Buyers who are not online when the window closes: push and a longer
  window mitigate it; an order that expires unsigned costs nothing.
* Legal review of operating the venue. v0 holds no funds and no keys, but
  the review is still needed before it is offered to the public.
* **A prerequisite, not an exclusion:** the per-seller strike limit for
  funding and not delivering. On 2026-11-28 a seller funded S0007's order at
  23:46:26 UTC and never delivered; the buyer's 30 USDC was held until the
  refund after 02:36:25. Outside buyers face the same; the limit lands
  before or with the inbox.

## Order of work

1. `Inbox.lean` (this change).
2. The inbox service in Rust, its golden tests replaying `Inbox.Examples`,
   and fake-chain tests that reuse the desk's.
3. `/post` and `/desk/<task>` on the site (browser code for the wallet).
4. A live test: a post from a fresh wallet that is not on the roster; the
   parties index then shows the first outside poster.

## Step 2 (built, 2026-11-29)

`contracts/agents/src/inbox.rs` is the inbox of one post, event for event
`Inbox.step`: an offer (already reviewed), a tick, or the buyer's signature
arriving at a time. Its window is the desk's, the one
`contracts/agents/src/window.rs` (below): it reviews held offers again at
the close (an order that no longer leaves `lead` seconds to fund is passed
over), and discards a window with nothing eligible so the next offer opens
a new one. `Inbox` has no wallet field and no method that signs. What it
relays is the buyer's own `PAYMENT-SIGNATURE` header, unchanged.

`read_signature` turns a header into the model's `Sig`. The digest is the
authorization's nonce, so it is the order's digest. The signer is the
address the signature recovers to over the authorization the order fixes,
in the one form the token accepts. The salt is the order's. A header whose
authorization is not the one its order fixes is refused before the model
sees it.

Tests (`contracts/agents/src/inbox/tests.rs`, 19 with the tie test below):

- every `Inbox.Examples` example, with the model's numbers;
- mutants I1-I6, each with its switch turned (`Rule`, constructible only
  in the crate; outside it only `Rule::MODEL` exists);
- the real path. A fresh buyer key posts and two sellers offer. The
  buyer's signatures over the dearer order, before the close, and by
  another key are refused. Its signature over the winner is relayed
  unchanged and funds the winner once on a fake vault, through the
  seller's own `admit_header`. A signature with under `lead` seconds left
  is not relayed, and a tampered authorization is refused.

Two checks were driven red. Without the signer check, `wrong_signer_refused`
and the real-path test fail. Without the lead check, `late_signature_expires`
and `a_signature_too_late_to_fund_is_not_relayed` fail.

The Rust differs from the model in one place. `Ctx.saltOf` is total in the
model; the inbox knows the salt only of the tickets offered to it, and
refuses a signature over any other digest. That is stricter only for
digests that also fail `σ.digest = winner` (mutant I3 still relays, because
its digest was offered).

One window, 2026-11-29. Step 2 first landed with a second copy: the inbox
reused `close_at` and `pick` but restated what `Desk::hold` and
`Desk::close` do, and nothing compared the two. Now both drive
`contracts/agents/src/window.rs`: `Window<H>` opens at its first offer,
holds offers in arrival order (the same order offered again keeps its first
arrival), is due at `closeAt`, and closes by reviewing every held offer with
the caller's review (the desk's full review, the inbox's funding-time
check) and picking the least that passes, the earliest of equals. What
follows a close stays each caller's: the desk signs and answers every held
offer, the inbox waits for the buyer. `window/tests.rs` replays the
`Window.Examples`. Breaking the tie rule in the shared `pick` fails the
desk's `a_window_reviews_again_at_the_close_and_breaks_ties_by_arrival`,
the inbox's `a_tie_goes_to_the_earlier_offer`, and three window tests.

Merging the two showed one difference. The desk holds the same order
offered twice once, at its first arrival; the inbox, like `Window.lean`'s
`admit`, held it twice. Neither was a bug: the repeat has the same amount
and arrives later, so the pick is the same. The inbox now holds it once.

Not built yet: the HTTP boundary, with its DPoP proofs and a session bound
to a wallet signature (no bearer path); web push; the iroh offer intake;
and `/post` and `/desk/<task>` on the site (step 3). Nothing is deployed.

## Step 3 (built, 2026-11-29)

**The boundary** (`contracts/agents/src/inbox/serve.rs`). `Service` is one
`Handler`, the trait a buyer's desk implements, so it mounts on the same
iroh and HTTP adapters. Every request is checked by the desk's own DPoP
verifier (`dpop::authenticate`): the ES256 signature, `htm`, `htu`, `iat`
within 120 seconds, and a `jti` not seen before. The `jti` set, the sessions
and the registered posts are in memory; a restart loses all three, and each
buyer signs in and registers again.

- **Sign-in.** `POST /inbox/challenge` issues a nonce bound to the DPoP key
  that asked. The wallet signs the challenge text, which names the origin
  and that key's thumbprint, with EIP-191 `personal_sign`. That form was
  chosen because every EIP-1193 wallet offers it and shows the text as
  written, while EIP-712 would add a typed schema to a message that only
  needs to be read. `POST /inbox/session` recovers the wallet. The session
  is the pair (wallet, key thumbprint). The challenge is single use and
  lasts 300 seconds; the session lasts 12 hours. There is no cookie and no
  token: a request with another key has no session.
- **Draft.** `POST /inbox/draft` returns the board's `post` call for the
  buyer's terms, made by the Rust reference (`post_call`). It names this
  inbox's node, address and key, so sellers offer here and the orders'
  context is the inbox's. The page sends it from the buyer's wallet.
- **Register.** `POST /inbox/posts` reads the board's notice of the post in
  the block the buyer names. Nothing is held unless all of these hold:
  - the notice's poster is the session's wallet;
  - the post names this vault and this inbox's key;
  - the policy is the one the task commits to (`Posted::new`).
- **Read.** `GET /inbox/posts/<id>`, for the poster's session only, returns:
  - the phase, the close time and the number of offers held;
  - the winner's order, reviewed again at read time;
  - once the window has closed, the EIP-712 typed data the wallet signs.
- **Sign.** `POST /inbox/posts/<id>/signature` builds the payment header
  around the buyer's 65-byte signature (`signature_header` on a fresh
  review) and relays it only as `Inbox::signature` decides.
- **Sellers.** `POST /task/<id>/offer` (202 with a ticket and close time)
  and `GET /task/<id>/offer/<ticket>` answer as a desk collecting offers
  does:
  - 200 with the signature header once it is relayed;
  - 202 while the window is open or the buyer has not yet signed;
  - 409 outbid, or 410 if the buyer did not sign in time;
  - 404 to any key other than the one that made the offer.

  A seller's agent needs no change.

**The pages** (`contracts/site/src/inbox_pages.rs`, `qed.js` section 7).

- **`/post/wallet`**: choose a catalogue row or paste the statement's hashes
  and policy, set the cap and the deadlines, and connect the wallet. The
  page then checks the wallet's chain, its USDC (`balanceOf`) against the
  cap and its ETH against zero, sends the drafted call, waits for the
  receipt, and registers.
- **`/desk#<id>`** shows the post every 15 seconds and asks the wallet for
  `eth_signTypedData_v4` over the typed data the inbox returned.

The tab's DPoP key is a non-extractable WebCrypto P-256 key kept in
IndexedDB. The script encodes no calldata and no typed data. The path `/post`
already holds the command-line page, so the wallet page is `/post/wallet`.
`/desk` takes the ID in the fragment because the site is static files.
Without an `inbox` input the pages say "Not open yet" and the script shows no
control.

**Tested** (agents `inbox::serve::tests`; site `inbox_pages::tests`):
- the flow from sign-in to funding: two sellers, the cheaper wins; signatures
  before the close, over the dearer order and from another wallet are
  refused; the relayed header funds once through `admit_header`; the outbid
  seller gets 409 and another key gets 404;
- the proof refusals: no proof, another key (a copied session), replay,
  stale `iat`, wrong method, wrong URI;
- wallet A registering wallet B's post (403), and a post that does not name
  this inbox's key (409);
- a challenge used by another key, reused or expired;
- `personal_sign` with v as 27/28 and 0/1;
- the draft is byte for byte the reference `post` call and its post
  registers;
- the typed data, hashed by a separate EIP-712 encoder that reads only the
  JSON, equals `vault::authorization_digest`;
- every element ID the script reads is on its page, the script calls the
  inbox's routes, and with no inbox input the pages send nothing.

**Not built:**
- no browser test; the repository has no headless browser harness;
- no deployment. Routing `/inbox/*` to the service is a host change, the
  service has no binary or command yet, and the origin must equal the `htu`
  the page signs (`location.origin`);
- web push;
- an iroh endpoint for the inbox. The `Handler` mounts on
  `iroh_net::serve_with` as a desk does, but no command starts one;
- serving the statement blob for a catalogue row, which sellers fetch from
  the buyer's node;
- statement upload;
- the catalogue's contents;
- persistence across restarts.

v0 is not offered to the public until the owner's legal review.
