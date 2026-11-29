import Std
import Window
import Strikes
set_option warningAsError true

/- A job contract: the buyer pays for a finished, checked result, never for
   the time it took to set up. A model; it signs nothing and moves no funds.
   docs/rfcs/qed-job-contract-2026-11-29.md.

   Today's QED order is one job of this shape: one proof, at one price. This
   file generalizes it to jobs measured in units (gates run, tokens, steps),
   so that work whose cost is mostly setup (images, caches, staged data) can
   be bought by outcome. The seller prices its setup into its bid; a seller
   whose environment is already warm can bid less.

   **A job** (`Job`): a cap (the most the buyer pays), a published unit
   estimate `estUnits`, a delivery deadline, and the least bond a seller must
   post. **A bid** (`Bid`) is two-part: a fixed `fee` and a `rate` per unit,
   a delivery deadline no later than the job's, and a bond. It is ranked by
   its **quote**, `fee + rate * estUnits`, and admissible only when the quote
   is within the cap, its deadline within the job's and its bond at least the
   job's minimum.

   **The auction** is the offer window of `Window.lean` behind the strike
   filter of `Strikes.lean`, both imported, not restated: a bid becomes a
   window offer whose amount is its quote, and a struck seller never reaches
   the window. The window signs for the least quote, the earliest of equals.

   **Settlement** (`St`, `step`), per job:
   * `lock b`: the winner posts its bond; the buyer escrows the cap.
   * `deliver a now`: an artifact accepted by `accept`, by the bid's deadline,
     is paid `min cap (fee + rate * units a)` from the escrow; the rest of the
     escrow goes back to the buyer, the bond back to the seller, and any
     bounty to the seller. Paid is final.
   * `expire now`: past the bid's deadline with nothing accepted, the escrow
     goes back to the buyer with the buyer's share of the bond; the bounty
     share of the bond waits for whoever delivers the reopened job; the rest
     is burned; the seller takes a strike, and the job is open again.

   **The unit-estimate rule.** The buyer publishes `estUnits` with the post,
   and bids are ranked by their quotes on it. Payment is by the units the
   accepted artifact actually measures, capped at the cap: a seller whose
   actual units run over the estimate cannot charge past the cap
   (`never_over_cap`), and one whose units run under is paid less than its
   quote (`bid_is_binding`).

   **What an instance must be trusted for.** `accept` and `units` are
   parameters (`Ctx`), so every money theorem below holds whatever they are.
   What changes from one kind of job to the next is only what a reader must
   believe about them:
   * a proof (`proofInstance`): the Lean kernel's acceptance of the statement
     with the permitted axioms; units are 1;
   * a CI run (`ciInstance`): that the signed verdict is what a re-derivation
     of the plan on the change gives, checked on a sampled re-execution;
     units are gates run;
   * inference and training (not instanced here): a sampled check of the
     outputs, and for training an evaluator and a held-out set that stay
     honest and secret.

   Core Lean only. No `sorry`, no `native_decide`, no `axiom`. -/
namespace Nucleus.ProofCommerce.Job

open Nucleus.ProofCommerce

structure Job where
  cap : Nat
  /-- The buyer's published estimate of the units the job takes. -/
  estUnits : Nat
  deliverBy : Nat
  bondMin : Nat
  deriving DecidableEq, Repr

/-- A two-part bid. `id` is its order's digest (the window's ticket). -/
structure Bid where
  id : Nat
  seller : Nat
  key : Nat
  fee : Nat
  rate : Nat
  deliverBy : Nat
  bond : Nat
  deriving DecidableEq, Repr

/-- What the bid is ranked by. -/
def quote (J : Job) (b : Bid) : Nat := b.fee + b.rate * J.estUnits

def admissible (J : Job) (b : Bid) : Bool :=
  decide (quote J b ≤ J.cap) && decide (b.deliverBy ≤ J.deliverBy) && decide (J.bondMin ≤ b.bond)

/-! ## The auction: the window behind the strike filter -/

inductive Ev where
  | bid (b : Bid) (at_ : Nat)
  | tick (now : Nat)

/-- The window offer a bid becomes: its quote is the amount. -/
def offerOf (J : Job) (W : Window.Params) (b : Bid) (t : Nat) : Window.Offer :=
  ⟨b.id, quote J b, t, W.fundBy⟩

/-- What the desk sees: admissible bids, with their sellers and keys, and
    the clock. -/
def toDesk (J : Job) (W : Window.Params) : List Ev → List Strikes.DEv
  | [] => []
  | .tick t :: rest => .tick t :: toDesk J W rest
  | .bid b t :: rest =>
    if admissible J b then .offer b.seller b.key (offerOf J W b t) :: toDesk J W rest
    else toDesk J W rest

/-- The auction: the strike filter, then the window. -/
def auction (SP : Strikes.Params) (W : Window.Params) (record : List Strikes.Ev) (J : Job)
    (es : List Ev) : Window.St :=
  Strikes.deskRun .model SP W record (toDesk J W es)

theorem toDesk_offer (J : Job) (W : Window.Params) :
    ∀ (es : List Ev) (seller key : Nat) (o : Window.Offer),
      Strikes.DEv.offer seller key o ∈ toDesk J W es →
      ∃ b t, Ev.bid b t ∈ es ∧ admissible J b = true ∧ b.seller = seller ∧ b.key = key ∧
        o = offerOf J W b t
  | [], _, _, _, h => by simp [toDesk] at h
  | .tick t :: rest, s, k, o, h => by
    simp only [toDesk, List.mem_cons, reduceCtorEq, false_or] at h
    obtain ⟨b, t', hm, ha, hs, hk, ho⟩ := toDesk_offer J W rest s k o h
    exact ⟨b, t', List.mem_cons_of_mem _ hm, ha, hs, hk, ho⟩
  | .bid b t :: rest, s, k, o, h => by
    simp only [toDesk] at h
    split at h
    · rename_i hb
      simp only [List.mem_cons, Strikes.DEv.offer.injEq] at h
      rcases h with ⟨h1, h2, h3⟩ | h
      · exact ⟨b, t, List.mem_cons_self, hb, h1.symm, h2.symm, h3⟩
      · obtain ⟨b', t', hm, ha, hs, hk, ho⟩ := toDesk_offer J W rest s k o h
        exact ⟨b', t', List.mem_cons_of_mem _ hm, ha, hs, hk, ho⟩
    · obtain ⟨b', t', hm, ha, hs, hk, ho⟩ := toDesk_offer J W rest s k o h
      exact ⟨b', t', List.mem_cons_of_mem _ hm, ha, hs, hk, ho⟩

/-- **The least quote wins**: what the auction signs for is the least of
    what the window held (the earliest of equals), and it came from an
    admissible bid whose seller was not struck when it arrived. -/
theorem lowest_quote_wins (SP : Strikes.Params) (W : Window.Params) (record : List Strikes.Ev)
    (J : Job) (es : List Ev) (g : Window.Offer) (hg : g ∈ (auction SP W record J es).signed) :
    (g ∈ (auction SP W record J es).held ∧ ∃ t, (auction SP W record J es).closedAt = some t ∧
        Window.eligible .model W t g = true ∧
        ∀ o ∈ (auction SP W record J es).held, Window.eligible .model W t o = true →
          g.amount ≤ o.amount ∧ (o.amount = g.amount → g.arrival ≤ o.arrival)) ∧
    ∃ b t, Ev.bid b t ∈ es ∧ admissible J b = true ∧ b.id = g.ticket ∧
      Strikes.refused .model SP record b.seller b.key t = false := by
  refine ⟨Strikes.signs_min_with_strikes SP W record _ g hg, ?_⟩
  obtain ⟨s, k, o, hm, ht, hr⟩ := Strikes.signed_from_unstruck SP W record _ g hg
  obtain ⟨b, t, hb, ha, hs, hk, ho⟩ := toDesk_offer J W es s k o hm
  subst hs hk ho
  exact ⟨b, t, hb, ha, ht, hr⟩

/-! ## Settlement -/

/-- How a forfeited bond is split, in basis points: the buyer's share and the
    bounty's; the rest is burned. -/
structure Split where
  buyerBp : Nat
  bountyBp : Nat
  deriving DecidableEq, Repr

/-- 50 % to the buyer, 30 % to the bounty, 20 % burned. -/
def Split.default : Split := ⟨5000, 3000⟩

def buyerShare (S : Split) (bond : Nat) : Nat := bond * S.buyerBp / 10000
def bountyShare (S : Split) (bond : Nat) : Nat := bond * S.bountyBp / 10000
def burnShare (S : Split) (bond : Nat) : Nat := bond - buyerShare S bond - bountyShare S bond

/-- The instance: what is accepted, how it is measured, how a bond splits. -/
structure Ctx (Art : Type) where
  accept : Art → Bool
  units : Art → Nat
  split : Split

inductive Phase where
  | open_
  | locked (b : Bid)
  | paid
  deriving DecidableEq, Repr

/-- One accepted delivery: the bid, the artifact, when, and what the buyer
    paid for it. -/
structure Del (Art : Type) where
  bid : Bid
  art : Art
  at_ : Nat
  price : Nat

structure St (Art : Type) where
  phase : Phase
  /-- The buyer's money held now. -/
  escrow : Nat
  /-- Everything the buyer put in, returned, and paid sellers. -/
  buyerIn : Nat
  buyerRefund : Nat
  buyerPaid : Nat
  /-- The bond shares the buyer received. -/
  buyerComp : Nat
  /-- The bounty waiting for whoever delivers next, and its totals. -/
  bounty : Nat
  bountyAccrued : Nat
  bountyPaid : Nat
  burned : Nat
  deliveries : List (Del Art)
  /-- What each seller received: price, bond back and bounty. -/
  sellerRecv : List (Nat × Nat)
  /-- The bids whose bonds were forfeited. -/
  forfeited : List Nat
  /-- The sellers struck (each a refund of a funded order, `Strikes.lean`). -/
  struck : List Nat

def init (Art : Type) : St Art := ⟨.open_, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], [], [], []⟩

inductive Act (Art : Type) where
  | lock (b : Bid)
  | deliver (a : Art) (now : Nat)
  | expire (now : Nat)

/-- The rules, as switches; the model is `Rule.model`. -/
structure Rule where
  /-- Off: any artifact is paid. -/
  acceptCheck : Bool := true
  /-- Off: the price is not capped. -/
  capPay : Bool := true
  /-- Off: the seller is paid its quote, whatever the artifact measures. -/
  binding : Bool := true
  /-- Off: an honest seller's bond is kept. -/
  returnBond : Bool := true
  /-- Off: a failed job's escrow is not returned. -/
  refundEscrow : Bool := true
  /-- Off: a failed job stays locked to its seller. -/
  reopen : Bool := true
  /-- Off: a paid bounty stays in the pot. -/
  bountyOnce : Bool := true
  /-- On: a failed seller is paid its fee for setting up. -/
  billSetup : Bool := false

def Rule.model : Rule := {}

def price (q : Rule) (C : Ctx Art) (J : Job) (b : Bid) (a : Art) : Nat :=
  let p := if q.binding then b.fee + b.rate * C.units a else quote J b
  if q.capPay then min J.cap p else p

def step (q : Rule) (C : Ctx Art) (J : Job) (s : St Art) : Act Art → St Art
  | .lock b =>
    match s.phase with
    | .open_ =>
      if admissible J b && !s.forfeited.contains b.id then
        { s with phase := .locked b, escrow := J.cap, buyerIn := s.buyerIn + J.cap }
      else s
    | _ => s
  | .deliver a now =>
    match s.phase with
    | .locked b =>
      if (!q.acceptCheck || C.accept a) && decide (now ≤ b.deliverBy) then
        let p := price q C J b a
        { s with
          phase := .paid
          escrow := 0
          buyerRefund := s.buyerRefund + (s.escrow - p)
          buyerPaid := s.buyerPaid + p
          deliveries := s.deliveries ++ [⟨b, a, now, p⟩]
          sellerRecv := s.sellerRecv ++
            [(b.seller, p + (if q.returnBond then b.bond else 0) + s.bounty)]
          bounty := if q.bountyOnce then 0 else s.bounty
          bountyPaid := s.bountyPaid + s.bounty }
      else s
    | _ => s
  | .expire now =>
    match s.phase with
    | .locked b =>
      if b.deliverBy < now then
        let setup := if q.billSetup then min s.escrow b.fee else 0
        { s with
          phase := if q.reopen then .open_ else .locked b
          escrow := if q.refundEscrow then 0 else s.escrow
          buyerRefund := s.buyerRefund + (if q.refundEscrow then s.escrow - setup else 0)
          buyerPaid := s.buyerPaid + setup
          buyerComp := s.buyerComp + buyerShare C.split b.bond
          bounty := s.bounty + bountyShare C.split b.bond
          bountyAccrued := s.bountyAccrued + bountyShare C.split b.bond
          burned := s.burned + burnShare C.split b.bond
          forfeited := s.forfeited ++ [b.id]
          struck := s.struck ++ [b.seller] }
      else s
    | _ => s

def run (q : Rule) (C : Ctx Art) (J : Job) (s : St Art) (es : List (Act Art)) : St Art :=
  es.foldl (step q C J) s

/-- What a delivery must be: accepted, in time, at the bid's own price. -/
def Del.ok (C : Ctx Art) (J : Job) (d : Del Art) : Prop :=
  C.accept d.art = true ∧ d.at_ ≤ d.bid.deliverBy ∧
    d.price = min J.cap (d.bid.fee + d.bid.rate * C.units d.art)

/-- The invariant of every reachable state. -/
structure Inv (C : Ctx Art) (J : Job) (s : St Art) : Prop where
  escrowPhase : s.escrow = (match s.phase with | .locked _ => J.cap | _ => 0)
  conserve : s.buyerIn = s.buyerRefund + s.buyerPaid + s.escrow
  paidSum : s.buyerPaid = (s.deliveries.map (·.price)).sum
  final : s.deliveries = [] ∨ (s.phase = .paid ∧ s.deliveries.length = 1)
  ok : ∀ d ∈ s.deliveries, d.ok C J
  fresh : ∀ b, s.phase = .locked b → b.id ∉ s.forfeited
  nodup : s.forfeited.Nodup
  bounty : s.bountyAccrued = s.bounty + s.bountyPaid

theorem inv_init (C : Ctx Art) (J : Job) : Inv C J (init Art) :=
  ⟨rfl, rfl, rfl, Or.inl rfl, by simp [init], by simp [init], List.nodup_nil, rfl⟩

theorem inv_step (C : Ctx Art) (J : Job) (s : St Art) (e : Act Art) (h : Inv C J s) :
    Inv C J (step .model C J s e) := by
  cases e with
  | lock b =>
    simp only [step]
    split
    · rename_i hp
      split
      · rename_i hok
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
          List.any_eq_false, beq_iff_eq] at hok
        have he := h.escrowPhase; rw [hp] at he; simp only at he
        have hd : s.deliveries = [] := by
          rcases h.final with hd | ⟨hpp, _⟩
          · exact hd
          · rw [hp] at hpp; cases hpp
        refine ⟨rfl, ?_, ?_, Or.inl hd, ?_, ?_, h.nodup, h.bounty⟩
        · have := h.conserve; simp only; omega
        · exact h.paidSum
        · rw [hd]; simp
        · intro b' hb'
          simp only [Phase.locked.injEq] at hb'
          subst hb'
          intro hm
          exact hok.2 _ hm rfl
      · exact h
    · exact h
  | deliver a now =>
    simp only [step]
    split
    · rename_i b hp
      split
      · rename_i hok
        simp only [Rule.model, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          decide_eq_true_eq] at hok
        have he := h.escrowPhase; rw [hp] at he; simp only at he
        have hd : s.deliveries = [] := by
          rcases h.final with hd | ⟨hpp, _⟩
          · exact hd
          · rw [hp] at hpp; cases hpp
        have hpc : price Rule.model C J b a ≤ J.cap := by
          simp only [price, Rule.model, ↓reduceIte]; exact Nat.min_le_left _ _
        have hpaid : s.buyerPaid = 0 := by rw [h.paidSum, hd]; rfl
        refine ⟨rfl, ?_, ?_, Or.inr ⟨rfl, by simp [hd]⟩, ?_, ?_, h.nodup, ?_⟩
        · have := h.conserve; simp only; omega
        · simp only [hd, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero]; omega
        · intro d hdm
          simp only [hd, List.nil_append, List.mem_singleton] at hdm
          subst hdm
          exact ⟨hok.1, hok.2, by simp [price, Rule.model]⟩
        · intro b' hb'; simp at hb'
        · simp only [Rule.model, ↓reduceIte]; have := h.bounty; omega
      · exact h
    · exact h
  | expire now =>
    simp only [step]
    split
    · rename_i b hp
      split
      · have he := h.escrowPhase; rw [hp] at he; simp only at he
        have hd : s.deliveries = [] := by
          rcases h.final with hd | ⟨hpp, _⟩
          · exact hd
          · rw [hp] at hpp; cases hpp
        refine ⟨by simp [Rule.model], ?_, ?_, Or.inl hd, ?_, ?_, ?_, ?_⟩
        · have := h.conserve; simp only [Rule.model, ↓reduceIte, Bool.false_eq_true]; omega
        · simp only [Rule.model, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact h.paidSum
        · rw [hd]; simp
        · intro b' hb'; simp [Rule.model] at hb'
        · rw [List.nodup_append]
          refine ⟨h.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
          intro x hx y hy
          simp only [List.mem_singleton] at hy
          subst hy
          intro hxy; subst hxy
          exact h.fresh b hp hx
        · simp only; have := h.bounty; omega
      · exact h
    · exact h

theorem inv_run (C : Ctx Art) (J : Job) : ∀ (es : List (Act Art)) (s : St Art),
    Inv C J s → Inv C J (run .model C J s es)
  | [], _, h => h
  | e :: es, s, h => inv_run C J es _ (inv_step C J s e h)

theorem reachable (C : Ctx Art) (J : Job) (es : List (Act Art)) :
    Inv C J (run .model C J (init Art) es) :=
  inv_run C J es _ (inv_init C J)

/-! ## Theorems -/

/-- **Only an accepted artifact is paid**, delivered by its bid's deadline. -/
theorem pays_only_accepted (C : Ctx Art) (J : Job) (es : List (Act Art)) :
    ∀ d ∈ (run .model C J (init Art) es).deliveries,
      C.accept d.art = true ∧ d.at_ ≤ d.bid.deliverBy :=
  fun d hd => ⟨((reachable C J es).ok d hd).1, ((reachable C J es).ok d hd).2.1⟩

/-- **The bid is binding**: a delivery is paid the winner's own two-part
    price on the units the artifact measures, capped at the cap. -/
theorem bid_is_binding (C : Ctx Art) (J : Job) (es : List (Act Art)) :
    ∀ d ∈ (run .model C J (init Art) es).deliveries,
      d.price = min J.cap (d.bid.fee + d.bid.rate * C.units d.art) :=
  fun d hd => ((reachable C J es).ok d hd).2.2

/-- **Never over the cap**: the buyer pays sellers at most the cap in all,
    however many units the artifact measures. -/
theorem never_over_cap (C : Ctx Art) (J : Job) (es : List (Act Art)) :
    (run .model C J (init Art) es).buyerPaid ≤ J.cap := by
  have h := reachable C J es
  rw [h.paidSum]
  rcases h.final with hd | ⟨_, hl⟩
  · rw [hd]; exact Nat.zero_le _
  · match hm : (run .model C J (init Art) es).deliveries, hl with
    | [d], _ =>
      have := (h.ok d (by rw [hm]; exact List.mem_singleton_self _)).2.2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, this]
      exact Nat.min_le_left _ _

/-- **A reopened job never asks the buyer for more**: what the buyer has put
    in and not had back is at most the cap, across every failed round. -/
theorem reopen_preserves_buyer (C : Ctx Art) (J : Job) (es : List (Act Art)) :
    (run .model C J (init Art) es).buyerIn ≤ (run .model C J (init Art) es).buyerRefund + J.cap := by
  have h := reachable C J es
  have hc := h.conserve
  have he := h.escrowPhase
  have hp := never_over_cap C J es
  have hz : (run .model C J (init Art) es).escrow = 0 ∨
      ((run .model C J (init Art) es).escrow = J.cap ∧ (run .model C J (init Art) es).buyerPaid = 0) := by
    revert he
    cases hph : (run .model C J (init Art) es).phase with
    | open_ => intro he; exact Or.inl he
    | paid => intro he; exact Or.inl he
    | locked b =>
      intro he
      refine Or.inr ⟨he, ?_⟩
      rw [h.paidSum]
      rcases h.final with hd | ⟨hpp, _⟩
      · rw [hd]; rfl
      · rw [hph] at hpp; cases hpp
  omega

/-- **Setup is the seller's**: everything the buyer has put in is back with
    it, held in escrow, or paid for accepted artifacts, each at its bid's
    price. No transition charges the buyer for anything else. -/
theorem setup_is_sellers (C : Ctx Art) (J : Job) (es : List (Act Art)) :
    let s := run .model C J (init Art) es
    s.buyerIn = s.buyerRefund + (s.deliveries.map (·.price)).sum + s.escrow ∧
      ∀ d ∈ s.deliveries, d.ok C J := by
  have h := reachable C J es
  exact ⟨by rw [← h.paidSum]; exact h.conserve, h.ok⟩

/-- **A bond is forfeited at most once**, and the bounty never pays out more
    than forfeited bonds put in. -/
theorem bond_once (C : Ctx Art) (J : Job) (es : List (Act Art)) :
    (run .model C J (init Art) es).forfeited.Nodup ∧
      (run .model C J (init Art) es).bountyPaid ≤ (run .model C J (init Art) es).bountyAccrued := by
  have h := reachable C J es
  exact ⟨h.nodup, by have := h.bounty; omega⟩

/-- **An honest seller is made whole**: delivering an accepted artifact in
    time returns its bond, with the price and the bounty. -/
theorem honest_seller_whole (C : Ctx Art) (J : Job) (s : St Art) (b : Bid) (a : Art) (now : Nat)
    (hp : s.phase = .locked b) (ha : C.accept a = true) (ht : now ≤ b.deliverBy) :
    (step .model C J s (.deliver a now)).sellerRecv =
      s.sellerRecv ++ [(b.seller, min J.cap (b.fee + b.rate * C.units a) + b.bond + s.bounty)] := by
  simp [step, hp, ha, ht, price, Rule.model]

/-- **A failed job compensates the buyer**: past the deadline with nothing
    accepted, the whole escrow goes back to the buyer, with the buyer's share
    of the bond, and the seller is struck. -/
theorem failure_compensates (C : Ctx Art) (J : Job) (s : St Art) (b : Bid) (now : Nat)
    (hp : s.phase = .locked b) (ht : b.deliverBy < now) :
    let s' := step .model C J s (.expire now)
    s'.buyerRefund = s.buyerRefund + s.escrow ∧ s'.escrow = 0 ∧
      s'.buyerComp = s.buyerComp + buyerShare C.split b.bond ∧ b.seller ∈ s'.struck ∧
      s'.phase = .open_ := by
  simp [step, hp, ht, Rule.model]

/-! ## The bond split -/

/-- **The split adds up**: buyer, bounty and burn are the bond, when the two
    shares together are at most the whole. -/
theorem split_sums (S : Split) (bond : Nat) (hs : S.buyerBp + S.bountyBp ≤ 10000) :
    buyerShare S bond + bountyShare S bond + burnShare S bond = bond := by
  have h1 : buyerShare S bond + bountyShare S bond ≤ bond := by
    unfold buyerShare bountyShare
    have := Nat.div_add_div_le_add_div (x := bond * S.buyerBp) (y := bond * S.bountyBp) (z := 10000)
    have h2 : (bond * S.buyerBp + bond * S.bountyBp) / 10000 ≤ bond := by
      rw [← Nat.mul_add]
      apply Nat.div_le_of_le_mul
      calc bond * (S.buyerBp + S.bountyBp) ≤ bond * 10000 := Nat.mul_le_mul_left _ hs
        _ = 10000 * bond := Nat.mul_comm _ _
    omega
  unfold burnShare; omega

/-- **Failing on purpose does not pay**: a seller that lets its job expire
    and then delivers the reopened job itself gets back only the bounty
    share of its bond, strictly less than the bond it lost, whenever the
    bounty is less than the whole bond. Delivering in time returns the bond
    whole (`honest_seller_whole`). -/
theorem self_bounty_loses (S : Split) (bond : Nat) (hb : 0 < bond) (hs : S.bountyBp < 10000) :
    bountyShare S bond < bond := by
  unfold bountyShare
  apply Nat.div_lt_of_lt_mul
  calc bond * S.bountyBp < bond * 10000 := Nat.mul_lt_mul_of_pos_left hs hb
    _ = 10000 * bond := Nat.mul_comm _ _

/-- **Collusion with the buyer does not pay either**: if the buyer's share
    comes back to the seller (the seller is the buyer, or pays it back),
    what the seller loses is the burn, which is positive whenever the two
    shares leave a remainder. This is what the burn is for. -/
theorem colluding_self_bounty_loses (S : Split) (bond : Nat)
    (hs : S.buyerBp + S.bountyBp < 10000) (hb : 10000 ≤ bond) :
    buyerShare S bond + bountyShare S bond < bond := by
  unfold buyerShare bountyShare
  have h1 := Nat.div_add_div_le_add_div (x := bond * S.buyerBp) (y := bond * S.bountyBp) (z := 10000)
  have h2 : (bond * S.buyerBp + bond * S.bountyBp) / 10000 < bond := by
    rw [← Nat.mul_add]
    apply Nat.div_lt_of_lt_mul
    calc bond * (S.buyerBp + S.bountyBp) < bond * 10000 :=
          Nat.mul_lt_mul_of_pos_left hs (by omega)
      _ = 10000 * bond := Nat.mul_comm _ _
  omega

end Nucleus.ProofCommerce.Job

/-! ## Instances, examples and mutants -/
namespace Nucleus.ProofCommerce.Job.Examples
open Nucleus.ProofCommerce.Job
open Nucleus.ProofCommerce

/-! ### The proof instance: today's QED order -/

/-- A proof artifact, with whether the kernel accepted it (a stub: the real
    check is the Lean kernel's, with the permitted axioms). -/
structure ProofArt where
  bytes : Nat
  kernelOk : Bool
  deriving DecidableEq, Repr

def proofInstance : Ctx ProofArt := ⟨(·.kernelOk), fun _ => 1, Split.default⟩

/-- **Today's order is the one-unit job**: with the rate 0 and the fee the
    order's amount, the price paid is the amount, whatever the artifact. -/
theorem proof_is_single_price (J : Job) (b : Bid) (a : ProofArt) (hr : b.rate = 0)
    (hc : b.fee ≤ J.cap) : price .model proofInstance J b a = b.fee := by
  simp [price, Rule.model, hr, Nat.min_eq_right hc]

/-! ### A CI-shaped instance -/

/-- A CI run's artifact: the verdict it signs, the gates it ran, and, when
    the run was sampled, the verdict a second runner re-derived. -/
structure CiArt where
  verdict : Nat
  gates : Nat
  reexec : Option Nat
  deriving DecidableEq, Repr

/-- Accepted when the verdict is the expected one and a sampled
    re-execution agrees with it. -/
def ciInstance (expected : Nat) : Ctx CiArt :=
  ⟨fun a => a.verdict == expected && (match a.reexec with | none => true | some v => v == a.verdict),
    (·.gates), Split.default⟩

/-! ### A job: cap 100, 10 gates estimated, due at 5000, bond at least 20 -/

def J : Job := ⟨100, 10, 5000, 20⟩
def W : Window.Params := ⟨600, 4000, 60⟩
def SP : Strikes.Params := ⟨1, 2592000⟩

/-- A warm runner (image and cache in place): fee 5, 3 a gate; quote 35. -/
def warm : Bid := ⟨1, 11, 21, 5, 3, 4000, 20⟩
/-- A cold runner, the same rate, fee 40 for its setup; quote 70; due 4800. -/
def cold : Bid := ⟨2, 12, 22, 40, 3, 4800, 20⟩
/-- A runner struck for a refunded job last week. -/
def struckBid : Bid := ⟨3, 13, 23, 1, 1, 4000, 20⟩
def record : List Strikes.Ev := [.signed 99 13 23 1000, .funded 99, .refunded 99]

def winner (es : List Ev) : List Nat := (auction SP W record J es).signed.map (·.ticket)

theorem quotes : quote J warm = 35 ∧ quote J cold = 70 := by decide

/-- The warm runner wins: its setup costs it less, so it bids less. -/
theorem warm_beats_cold :
    winner [.bid cold 100, .bid warm 200, .tick 800] = [1] := by decide

/-- The struck runner bids least and is never in the window. -/
theorem struck_refused :
    winner [.bid struckBid 100, .bid cold 200, .tick 800] = [2] := by decide

/-- A bid whose quote is over the cap is not admissible. -/
theorem over_cap_bid_refused : admissible J ⟨4, 14, 24, 90, 3, 4000, 20⟩ = false := by decide

def C : Ctx CiArt := ciInstance 1
/-- An accepted run of 50 gates: five times the estimate. -/
def big : CiArt := ⟨1, 50, none⟩
/-- An accepted run of 8 gates, re-executed and agreeing. -/
def small : CiArt := ⟨1, 8, some 1⟩
/-- A run whose sampled re-execution disagrees. -/
def bad : CiArt := ⟨1, 8, some 0⟩

def settle (q : Rule) (es : List (Act CiArt)) : St CiArt := run q C J (init CiArt) es

/-- 50 gates at 3 plus 5 is 155; the buyer pays the cap, 100. -/
theorem over_estimate_capped :
    (settle .model [.lock warm, .deliver big 3000]).buyerPaid = 100 := by decide

/-- 8 gates: 29, under the quote of 35; 71 of the escrow goes back. -/
theorem under_estimate_pays_less :
    (settle .model [.lock warm, .deliver small 3000]).buyerPaid = 29 ∧
      (settle .model [.lock warm, .deliver small 3000]).buyerRefund = 71 := by decide

/-- A run that fails its re-execution is not paid; the job stays locked. -/
theorem disagreeing_run_unpaid :
    (settle .model [.lock warm, .deliver bad 3000]).buyerPaid = 0 ∧
      (settle .model [.lock warm, .deliver bad 3000]).phase = .locked warm := by decide

/-- The warm runner fails: the buyer has its 100 back and 10 of the bond;
    6 waits as a bounty and 4 is burned; the runner is struck. The cold
    runner then delivers 8 gates: it is paid 64, its bond, and the bounty of
    6, once. -/
def failThenCold : List (Act CiArt) :=
  [.lock warm, .expire 4001, .lock cold, .deliver small 4500]

theorem fail_then_bounty :
    let s := settle .model failThenCold
    s.buyerComp = 10 ∧ s.burned = 4 ∧ s.bountyAccrued = 6 ∧ s.bountyPaid = 6 ∧ s.bounty = 0 ∧
      s.buyerPaid = 64 ∧ s.buyerIn = 200 ∧ s.buyerRefund = 136 ∧ s.struck = [11] ∧
      s.sellerRecv = [(12, 64 + 20 + 6)] := by decide

/-- The failed runner cannot lock the job again with the same bid. -/
theorem forfeited_bid_cannot_relock :
    (settle .model [.lock warm, .expire 4001, .lock warm]).phase = .open_ := by decide

/-! ### Mutants: each theorem with one switch turned -/

/-- J1, against `pays_only_accepted`: the disagreeing run is paid. -/
theorem mutant_acceptCheck_pays_unaccepted :
    (settle { acceptCheck := false } [.lock warm, .deliver bad 3000]).buyerPaid = 29 := by decide

/-- J2, against `never_over_cap`: the 50-gate run is paid 155. -/
theorem mutant_capPay_over_cap :
    (settle { capPay := false } [.lock warm, .deliver big 3000]).buyerPaid = 155 := by decide

/-- J3, against `bid_is_binding`: the 8-gate run is paid the quote, 35. -/
theorem mutant_binding_pays_quote :
    (settle { binding := false } [.lock warm, .deliver small 3000]).buyerPaid = 35 := by decide

/-- J4, against `honest_seller_whole`: the honest runner's bond is kept. -/
theorem mutant_returnBond_keeps_bond :
    (settle { returnBond := false } [.lock warm, .deliver small 3000]).sellerRecv = [(11, 29)] := by
  decide

/-- J5, against `failure_compensates` and `reopen_preserves_buyer`: the
    escrow is not returned, and the reopened job asks the buyer for the cap
    again: 200 in, 64 paid, nothing back but the change. -/
theorem mutant_refundEscrow_keeps_escrow :
    let s := settle { refundEscrow := false } failThenCold
    s.buyerIn = 200 ∧ s.buyerRefund = 36 ∧ s.buyerIn > s.buyerRefund + J.cap := by decide

/-- J6, against `bond_once`: the job stays locked to the failed runner, and
    its bond is forfeited twice. -/
theorem mutant_reopen_forfeits_twice :
    (settle { reopen := false } [.lock warm, .expire 4001, .expire 4002]).forfeited = [1, 1] := by
  decide

/-- J7, against `bond_once`'s bounty half: the paid bounty stays in the pot. -/
theorem mutant_bountyOnce_pays_twice :
    let s := settle { bountyOnce := false } failThenCold
    s.bountyPaid + s.bounty > s.bountyAccrued := by decide

/-- J8, against `setup_is_sellers`: the failed runner is paid its fee of 5
    for setting up, for no accepted artifact. -/
theorem mutant_billSetup_charges_setup :
    let s := settle { billSetup := true } [.lock warm, .expire 4001]
    s.buyerPaid = 5 ∧ s.deliveries.length = 0 := by decide

/-- J9, against `lowest_quote_wins`'s strike half: without the filter the
    struck runner wins. -/
theorem mutant_filter_signs_struck :
    (Strikes.deskRun { filter := false } SP W record
      (toDesk J W [.bid struckBid 100, .bid cold 200, .tick 800])).signed.map (·.ticket) = [3] := by
  decide

/-- J10, against `self_bounty_loses`: a split that pays the whole bond to
    the bounty lets a runner fail and claim its own bond back. -/
theorem mutant_all_bounty_break_even : bountyShare ⟨0, 10000⟩ 20 = 20 := by decide

/-- J11, against `colluding_self_bounty_loses`: with no burn, a runner that
    gets the buyer's share back loses nothing. -/
theorem mutant_no_burn_break_even :
    buyerShare ⟨7000, 3000⟩ 20 + bountyShare ⟨7000, 3000⟩ 20 = 20 := by decide

end Nucleus.ProofCommerce.Job.Examples

namespace Nucleus.ProofCommerce.Job
/-- info: 'Nucleus.ProofCommerce.Job.lowest_quote_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowest_quote_wins
/-- info: 'Nucleus.ProofCommerce.Job.pays_only_accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pays_only_accepted
/-- info: 'Nucleus.ProofCommerce.Job.bid_is_binding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bid_is_binding
/-- info: 'Nucleus.ProofCommerce.Job.never_over_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms never_over_cap
/-- info: 'Nucleus.ProofCommerce.Job.reopen_preserves_buyer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reopen_preserves_buyer
/-- info: 'Nucleus.ProofCommerce.Job.setup_is_sellers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms setup_is_sellers
/-- info: 'Nucleus.ProofCommerce.Job.bond_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bond_once
/-- info: 'Nucleus.ProofCommerce.Job.honest_seller_whole' depends on axioms: [propext] -/
#guard_msgs in #print axioms honest_seller_whole
/-- info: 'Nucleus.ProofCommerce.Job.failure_compensates' depends on axioms: [propext] -/
#guard_msgs in #print axioms failure_compensates
/-- info: 'Nucleus.ProofCommerce.Job.split_sums' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms split_sums
/-- info: 'Nucleus.ProofCommerce.Job.self_bounty_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms self_bounty_loses
/-- info: 'Nucleus.ProofCommerce.Job.colluding_self_bounty_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms colluding_self_bounty_loses
end Nucleus.ProofCommerce.Job
