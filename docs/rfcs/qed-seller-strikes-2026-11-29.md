# QED: seller strikes

2026-11-29. Model: `proofs/commerce/Strikes.lean`. Code:
`contracts/agents/src/strikes.rs`, the desk's review (`desk.rs`), the
journal's `refunded` line (`bounty.rs`, `Ledger::strikes`).

## What happened

At 23:46:25 UTC on 2026-11-28, S0007's offer window signed one seller's
order at the full cap, 30 USDC. The seller funded it one second later and
never delivered. The deposit came back to the buyer only after the delivery
deadline, 02:36:25, when the desk refunded it at block 63,647,092. For about
three hours the seller held 30 USDC of the buyer's money for the cost of gas.
Nothing stopped it doing the same to the next row.

## The rule

- **A strike** is a refund of a funded order. The vault refunds only an
  order that was funded and not settled by its delivery deadline, so a
  refund is the chain's record that the seller took the deposit and did not
  deliver.
- **What never strikes:**
  - a lapse, where the authorization expired unfunded and the buyer lost
    nothing;
  - a settlement;
  - the buyer's own withdrawals.
- **When:** a strike is dated at the order's delivery deadline, the moment
  the non-delivery became final. The date is read from the signed order, so
  no block timestamp is needed.
- **Against whom:** the strike counts against the order's seller address and
  against the key the offer came from. An offer is checked against both.
  Each of the two is free to replace on its own, so coming back takes a new
  address *and* a new key.
  - The desk links the two through the `sellerKey` it now journals with each
    `signed` line.
  - Journals written before this change have no key, so their strikes count
    against the address only.
- **The refusal:** an offer from a seller with at least `k` strikes dated
  within the trailing `W` seconds is refused at review, before the window
  holds it.
  - The default is `k = 1` and `W = 30 days`, set by `NUCLEUS_STRIKE_LIMIT`
    and `NUCLEUS_STRIKE_WINDOW`.
  - The refusal is `struck` (HTTP 403) and gives the time it ends.
- **Which strikes count:** v1 reads only this desk's own journals: the
  refunds this buyer's desk recorded. A seller who failed other buyers is
  not struck here.

## What is proved

| Theorem | What it says |
|---|---|
| `strikes_only_from_refunds` | Every strike is an order this desk signed for that seller and key, which was funded and then refunded. |
| `no_refund_no_strike` | An order with no refund never strikes, whether it settled, lapsed or was withdrawn. |
| `honest_seller_never_refused` | A seller with no refunded order, under either identity, is never refused for strikes (`k ≥ 1`). |
| `striker_refused` | A funded and refunded order of this address *or* this key, whose deadline is within `W`, refuses the next offer (`k = 1`). |
| `strikes_expire` | Once every strike is older than `W`, the seller is admitted again. |
| `signed_from_unstruck` | What the window signs came from an offer whose seller was not refused when it arrived. |
| `signs_min_with_strikes`, `single_winner_with_strikes` | `Window.signs_min` and `single_winner_preserved` still hold behind the filter. |

The filter only removes offers before the window sees them. The row's
`LadderMulti` acts (post, sign once, fund) are the same acts, so their
wallet laws are unchanged. There is no separate theorem for this: it holds
because the strike filter sits upstream of everything `LadderMulti` models.

**Mutants.** One per rule switch, each refuted by `decide` on the night's
sequence:

| Switch off | What breaks |
|---|---|
| `filter` | The struck seller's cheaper offer is signed. |
| `link` | A new address from the struck key is admitted. |
| `expire` | The seller is still refused a year later. |
| `onlyRefunds` | S0001's lapse strikes its seller. |
| `atRefund` | The honest seller's settled order strikes. |

## Rollout

- **Old binaries can read the new journals.** The `sellerKey` field is
  optional, so a desk built before it reads and ignores the field.
- **The default needs no new configuration.** The deployed host's
  `install-ladder` and `upgrade-ladder` don't set the two variables, so the
  defaults apply. Other values need the host to pass them into the unit's
  environment.
- **Old site readers.** `qed-deliveries` gains the reason `struck`. A site
  reader built before it says "could not read" for a summary that holds
  one, rather than misreading it.
