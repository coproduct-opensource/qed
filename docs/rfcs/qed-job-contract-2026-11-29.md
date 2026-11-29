# QED: a job contract, bid on outcome

2026-11-29. Model: `proofs/commerce/Job.lean`. Nothing is built to it yet.

## What it is

Today's QED order buys one proof at one price. This generalizes it to jobs
measured in units (gates run, tokens, steps) whose cost is mostly setup:
images pulled, caches warmed, data staged. The buyer pays for a finished,
checked result. The seller prices its setup into its bid, so a seller whose
environment is already warm can bid less, and the buyer is never billed for
the time setup took (`setup_is_sellers`).

## The job and the bid

A **job**: a cap (the most the buyer pays), a published unit estimate
`estUnits`, a delivery deadline, and the least bond a seller must post.

A **bid** is two-part: a fixed `fee` plus a `rate` per unit, a delivery
deadline no later than the job's, and a bond. It is ranked by its **quote**,
`fee + rate * estUnits`, and is admissible only when the quote is within the
cap, its deadline within the job's and its bond at least the job's minimum.

**The unit-estimate rule.** The buyer publishes `estUnits` with the post;
bids are ranked on it. Payment is by the units the accepted artifact
actually measures, capped at the cap. A seller whose units run over the
estimate cannot charge past the cap; one whose units run under is paid less
than its quote.

**The auction** is `Window.lean` behind the strike filter of `Strikes.lean`,
both imported: a bid is a window offer whose amount is its quote, and a
struck seller never reaches the window. The least quote wins, the earliest
of equals.

**Settlement**, per job:

| act | when | what moves |
|---|---|---|
| lock | the job is open; the bid is admissible and its bond was never forfeited | the buyer escrows the cap; the seller's bond is held |
| deliver | locked; the artifact is accepted; by the bid's deadline | `min cap (fee + rate * units)` to the seller with its bond and any bounty; the rest of the escrow to the buyer; paid is final |
| expire | locked; past the bid's deadline | the whole escrow back to the buyer, with the buyer's share of the bond; the bounty share waits on the reopened job; the rest is burned; the seller is struck; the job is open again |

The bond split is a parameter, 50 % buyer, 30 % bounty, 20 % burned by
default (in basis points).

## Theorems

| theorem | says |
|---|---|
| `lowest_quote_wins` | the signed bid is the least quote of what the window held (the earliest of equals, `Window.signs_min`), from an admissible bid whose seller was not struck (`Strikes.signed_from_unstruck`) |
| `pays_only_accepted` | every payment is for an artifact `accept` passed, delivered by its bid's deadline |
| `bid_is_binding` | every payment is the winner's own `min cap (fee + rate * units)` on the delivered artifact |
| `never_over_cap` | the buyer pays sellers at most the cap in all |
| `reopen_preserves_buyer` | what the buyer has put in and not had back is at most the cap, across every failed round |
| `setup_is_sellers` | the buyer's money is back with it, in escrow, or paid for accepted artifacts at their bids' prices; nothing else |
| `bond_once` | a bond is forfeited at most once, and the bounty pays out no more than forfeited bonds put in |
| `honest_seller_whole` | an accepted delivery in time returns the bond, with the price and the bounty |
| `failure_compensates` | an expired job returns the whole escrow and the buyer's share of the bond, and strikes the seller |
| `split_sums` | buyer, bounty and burn shares are the bond |
| `self_bounty_loses` | a seller that fails and claims its own bounty gets back strictly less than its bond, whenever the bounty share is under 100 % |
| `colluding_self_bounty_loses` | a seller that also gets the buyer's share back still loses the burn, whenever the two shares leave a remainder |

## Mutants

Each is a switch in `Rule`, or a parameter, turned; each has a `decide`
example in `Job.Examples` where it admits what the model refuses.

| | switch | breaks | example |
|---|---|---|---|
| J1 | `acceptCheck` off | `pays_only_accepted` | a run whose sampled re-execution disagrees is paid 29 |
| J2 | `capPay` off | `never_over_cap` | a 50-gate run is paid 155 on a cap of 100 |
| J3 | `binding` off | `bid_is_binding` | an 8-gate run is paid its quote, 35, not 29 |
| J4 | `returnBond` off | `honest_seller_whole` | the honest runner's bond is kept |
| J5 | `refundEscrow` off | `failure_compensates`, `reopen_preserves_buyer` | after a failure the buyer has 200 in against 36 back on a cap of 100 |
| J6 | `reopen` off | `bond_once` | a failed runner's bond is forfeited twice |
| J7 | `bountyOnce` off | `bond_once` | the bounty is paid out and stays in the pot |
| J8 | `billSetup` on | `setup_is_sellers` | a failed runner is paid its fee for setting up |
| J9 | strike `filter` off | `lowest_quote_wins` | the struck runner wins |
| J10 | split 0 / 100 / 0 | `self_bounty_loses` | the failed runner's bond comes back whole as its own bounty |
| J11 | split 70 / 30 / 0 | `colluding_self_bounty_loses` | a runner that is also the buyer loses nothing |

## Instances and what each must be trusted for

`accept` and `units` are parameters, so every money theorem holds whatever
they are. What a reader must believe changes with the instance:

| instance | `accept` | `units` | trust |
|---|---|---|---|
| proof (`proofInstance`) | the Lean kernel accepts the statement with the permitted axioms | 1 | the kernel. With rate 0 and fee = price, the price paid is the order's amount (`proof_is_single_price`): today's order |
| CI run (`ciInstance`) | the signed verdict is the expected one, and a sampled re-execution, when taken, agrees | gates run | that the verdict is what re-deriving the plan on the change gives; the sample rate bounds how long a lying runner goes unseen |
| inference (not instanced) | a sampled output check | tokens | the sampler; TOPLOC reports about 1 % overhead for such a check |
| training (not instanced) | a held-out eval at or above a threshold, and re-executed sample steps that match | steps or tokens | that the evaluator is honest and the eval set stays secret |

## Examples (`Job.Examples`)

A job with cap 100, 10 gates estimated, due at 5000, bond at least 20:

- a warm runner (fee 5, 3 a gate: quote 35) beats a cold one (fee 40: quote 70);
- a struck runner's lower bid never reaches the window;
- a 50-gate run is paid the cap, 100, not 155; an 8-gate run 29, under its quote;
- a run whose re-execution disagrees is not paid;
- the warm runner fails: the buyer gets its 100 back and 10 of the bond, 6 waits
  as a bounty, 4 is burned, the runner is struck; the cold runner then delivers
  and is paid 64, its bond and the bounty of 6, once;
- the failed bid cannot lock the job again.

## What it does not cover

- No Rust, no deployment. A bond needs a vault that holds the seller's
  stake, so on-chain settlement waits for a v2 vault; a first pilot settles
  off-chain against this model.
- How the unit estimate is made, and how often CI runs are re-executed.
- Timing attacks around the window and the deadline beyond what
  `Window.lean` already models.

## Research context (2026-11-29)

- **Boundless** prices one proof job by a reverse Dutch auction; the first
  prover to lock a request posts collateral, slashed if it fails to deliver,
  with 20 % burned and the rest a bounty for whoever finishes:
  [proof lifecycle](https://docs.boundless.network/developers/proof-lifecycle),
  [BoundlessMarket](https://docs.boundless.network/developers/smart-contracts/reference/contract-BoundlessMarket),
  [prover playbook](https://boundless.network/blog/prover-playbook).
- **Akash** runs a reverse auction per lease: providers bid an hourly rate
  in a short window under the tenant's maximum, and the tenant pays from the
  start, setup included:
  [bids and leases](https://akash.network/docs/getting-started/intro-to-akash/bids-and-leases).
- **SF Compute** runs an order book for GPU-hour windows, with resale of
  unused time: [order book](https://docs.sfcompute.com/preview/orderbook).
- **TOPLOC** checks inference on non-deterministic GPUs at about 1 %
  overhead: [arXiv 2505.07291](https://arxiv.org/html/2505.07291v1),
  [INTELLECT-2](https://primeintellect.ai/blog/intellect-2).
- **Gensyn** aims at verified training by re-execution and staking; its
  roadmap lists auditable training as future work:
  [Binance Research](https://www.binance.com/research/analysis/aigensyn).

Per-job pricing exists where the result is cheap to check (proofs); for
training it is still a goal. This model separates the two: the money laws
hold for any `accept`, and each instance states what its `accept` rests on.
