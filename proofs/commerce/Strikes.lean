import Std
import Window
set_option warningAsError true

/- Seller strikes: a seller that took an order's deposit and never
   delivered is refused for a while. A model of the strike check in
   `contracts/agents/src/strikes.rs` and `desk.rs`; it signs nothing and
   moves no funds.

   What happened (2026-11-29): S0007's offer window signed one seller's
   order at 23:46:25 UTC; the seller funded it one second later and never
   delivered. The deposit was the buyer's again only after the delivery
   deadline (02:36:25), when the desk refunded it (block 63,647,092). For
   those three hours the seller held 30 USDC of the buyer's at the cost of
   gas, and nothing stopped it doing the same to the next row.

   A **strike** is a refund of a funded order: the vault refunds only an
   order that was funded and not settled by its delivery deadline
   (`NucleusVault3.refund`), so a refund is the chain's record that this
   seller took the deposit and did not deliver. Nothing else strikes:
   - a lapse (the authorization expired unfunded) costs the buyer nothing;
   - a settlement is a delivery;
   - the buyer's own acts (a withdrawal) are not the seller's.
   A strike is dated at the order's delivery deadline, the moment the
   non-delivery became final; it is read from the order the desk signed,
   so no block time is needed.

   **Who is struck.** An offer carries two identities: the order's seller
   address (the vault pays it) and the key the offer came from (the DPoP key
   iroh authenticated). Each costs nothing to replace on its own. A strike
   counts against both, and an offer is checked against both, so coming back
   needs a new address *and* a new key; the desk links the two from the
   offer it signed. (A seller that replaces both is a new seller to this
   check; the window bounds what it can take to one post at a time.)

   **The rule.** An offer from a seller with at least `k` strikes dated
   within the trailing `W` seconds is refused before it enters the window.
   Proposed defaults: `k = 1`, `W = 30 days`. The filter only removes
   offers before `Window.lean` sees them, so what the window signs is still
   its least passing offer (`Window.signs_min`), at most one per window
   (`Window.single_winner_preserved`), hence at most one `.offer` act per
   row in `LadderMulti.lean`; its wallet laws (`no_overcommit`, a row's
   funds) are about acts the filter does not touch. -/
namespace Nucleus.ProofCommerce.Strikes

open Nucleus.ProofCommerce

/-- What the desk's journals and the vault say about orders. Identities and
    digests are numbers. -/
inductive Ev where
  /-- The desk signed order `d` for `seller`, offered from `key`, with
      delivery deadline `deliverBy`. -/
  | signed (d seller key deliverBy : Nat)
  | funded (d : Nat)
  | settled (d : Nat)
  | refunded (d : Nat)
  /-- The authorization expired unfunded. -/
  | lapsed (d : Nat)
  /-- The buyer withdrew a post. -/
  | withdrawn (task : Nat)
  deriving DecidableEq, Repr

structure Strike where
  seller : Nat
  key : Nat
  /-- The order's delivery deadline. -/
  due : Nat
  deriving DecidableEq, Repr

structure Params where
  /-- `k`: strikes within the window that refuse a seller. -/
  limit : Nat
  /-- `W`: how long a strike counts, in seconds. -/
  window : Nat

/-- The rules, as switches; the model is `Rule.model`. -/
structure Rule where
  /-- Off: a lapsed order strikes too. -/
  onlyRefunds : Bool := true
  /-- Off: an order strikes when it is funded, settled or not. -/
  atRefund : Bool := true
  /-- Off: a strike counts against the address only, not the key. -/
  link : Bool := true
  /-- Off: strikes never expire. -/
  expire : Bool := true
  /-- Off: the desk does not refuse struck sellers. -/
  filter : Bool := true

def Rule.model : Rule := {}

/-- Whether order `d` strikes its seller. -/
def strikes (r : Rule) (es : List Ev) (d : Nat) : Bool :=
  (es.contains (.funded d) && (!r.atRefund || es.contains (.refunded d)))
    || (!r.onlyRefunds && es.contains (.lapsed d))

/-- Every strike in `es`. -/
def strikesOf (r : Rule) (es : List Ev) : List Strike :=
  es.filterMap fun
    | .signed d seller key deliverBy =>
      if strikes r es d then some ⟨seller, key, deliverBy⟩ else none
    | _ => none

def hits (r : Rule) (s : Strike) (seller key : Nat) : Bool :=
  s.seller == seller || (r.link && s.key == key)

def live (r : Rule) (P : Params) (now : Nat) (s : Strike) : Bool :=
  !r.expire || decide (now < s.due + P.window)

/-- The strikes that count against an offer from `seller` and `key` at `now`. -/
def count (r : Rule) (P : Params) (es : List Ev) (seller key now : Nat) : Nat :=
  (strikesOf r es).countP fun s => hits r s seller key && live r P now s

/-- The desk's check, before the window holds an offer. -/
def refused (r : Rule) (P : Params) (es : List Ev) (seller key now : Nat) : Bool :=
  r.filter && decide (P.limit ≤ count r P es seller key now)

/-! ## The desk: offers carry identities; the filter sits in front of the window -/

inductive DEv where
  | offer (seller key : Nat) (o : Window.Offer)
  | tick (now : Nat)

/-- What the window sees: offers from struck sellers are dropped. -/
def toWindow (r : Rule) (P : Params) (es : List Ev) : List DEv → List Window.Ev
  | [] => []
  | .tick t :: rest => .tick t :: toWindow r P es rest
  | .offer s k o :: rest =>
    if refused r P es s k o.arrival then toWindow r P es rest
    else .offer o :: toWindow r P es rest

def deskRun (r : Rule) (P : Params) (W : Window.Params) (es : List Ev) (ds : List DEv) :
    Window.St :=
  Window.run .model W Window.init (toWindow r P es ds)

/-! ## Theorems -/

theorem mem_strikesOf {r : Rule} {es : List Ev} {s : Strike} :
    s ∈ strikesOf r es ↔ ∃ d, Ev.signed d s.seller s.key s.due ∈ es ∧ strikes r es d = true := by
  unfold strikesOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hs⟩
    cases e with
    | signed d seller key dl =>
      simp only at hs
      split at hs
      · rename_i h; cases hs; exact ⟨d, he, h⟩
      · cases hs
    | _ => simp at hs
  · rintro ⟨d, he, h⟩
    exact ⟨_, he, by simp [h]⟩

/-- **Only refunds strike**: every strike is an order the desk signed for
    that seller and key, which the vault funded and then refunded. -/
theorem strikes_only_from_refunds {es : List Ev} {s : Strike}
    (h : s ∈ strikesOf .model es) :
    ∃ d, Ev.signed d s.seller s.key s.due ∈ es ∧ Ev.funded d ∈ es ∧ Ev.refunded d ∈ es := by
  obtain ⟨d, hs, hk⟩ := mem_strikesOf.mp h
  simp [strikes, Rule.model] at hk
  exact ⟨d, hs, hk.1, hk.2⟩

/-- **A settlement, a lapse or a withdrawal never strikes**: an order with
    no refund is not a strike, whatever else happened to it. -/
theorem no_refund_no_strike {es : List Ev} {d : Nat} (h : Ev.refunded d ∉ es) :
    strikes .model es d = false := by
  simp [strikes, Rule.model, h]

theorem refused_model {P : Params} {es : List Ev} {seller key now : Nat} :
    refused .model P es seller key now = decide (P.limit ≤ count .model P es seller key now) :=
  rfl

theorem count_zero {r : Rule} {P : Params} {es : List Ev} {seller key now : Nat}
    (h : ∀ s ∈ strikesOf r es, (hits r s seller key && live r P now s) = false) :
    count r P es seller key now = 0 := by
  unfold count
  rw [List.countP_eq_zero]
  intro s hs; simp [h s hs]

/-- **An honest seller is never refused**: if no order of this address or
    key was refunded, it has no strike and the check passes (`k ≥ 1`). -/
theorem honest_seller_never_refused {P : Params} (hk : 0 < P.limit) {es : List Ev}
    {seller key now : Nat}
    (honest : ∀ d sel ky dl, Ev.signed d sel ky dl ∈ es → Ev.refunded d ∈ es →
      sel ≠ seller ∧ ky ≠ key) :
    refused .model P es seller key now = false := by
  have hz : count .model P es seller key now = 0 := by
    apply count_zero
    intro s hs
    obtain ⟨d, hsg, _, hr⟩ := strikes_only_from_refunds hs
    have ⟨h1, h2⟩ := honest d s.seller s.key s.due hsg hr
    simp [hits, Rule.model, h1, h2]
  rw [refused_model, hz]
  exact decide_eq_false (by omega)

/-- **A striker is refused**: an order of this address or this key that was
    funded and refunded, its deadline within `W`, refuses the next offer
    from either (`k = 1`). -/
theorem striker_refused {P : Params} (hk : P.limit ≤ 1) {es : List Ev}
    {d sel ky dl seller key now : Nat}
    (hs : Ev.signed d sel ky dl ∈ es) (hf : Ev.funded d ∈ es) (hr : Ev.refunded d ∈ es)
    (who : sel = seller ∨ ky = key) (recent : now < dl + P.window) :
    refused .model P es seller key now = true := by
  have hm : (⟨sel, ky, dl⟩ : Strike) ∈ strikesOf .model es :=
    mem_strikesOf.mpr ⟨d, hs, by simp [strikes, Rule.model, hf, hr]⟩
  have hpos : 0 < count .model P es seller key now := by
    unfold count
    apply List.countP_pos_iff.mpr
    refine ⟨_, hm, ?_⟩
    rcases who with h | h <;> simp [hits, live, Rule.model, h, recent]
  rw [refused_model]
  exact decide_eq_true (by omega)

/-- **Strikes expire**: once every strike against this address and key is
    older than `W`, the seller is admitted again (`k ≥ 1`). -/
theorem strikes_expire {P : Params} (hk : 0 < P.limit) {es : List Ev} {seller key now : Nat}
    (old : ∀ s ∈ strikesOf .model es, hits .model s seller key = true → s.due + P.window ≤ now) :
    refused .model P es seller key now = false := by
  have hz : count .model P es seller key now = 0 := by
    apply count_zero
    intro s hs
    by_cases hh : hits .model s seller key = true
    · have := old s hs hh
      simp [live, Rule.model]
      intro _; omega
    · simp at hh; simp [hh]
  rw [refused_model, hz]
  exact decide_eq_false (by omega)

/-! ### The filter in front of the window -/

theorem pick_mem (r : Window.Rule) : ∀ (l : List Window.Offer) (g : Window.Offer),
    Window.pick r l = some g → g ∈ l
  | [], _, h => by simp [Window.pick] at h
  | o :: rest, g, h => by
    simp only [Window.pick] at h
    cases hp : Window.pick r rest with
    | none => rw [hp] at h; cases h; exact List.mem_cons_self
    | some b =>
      rw [hp] at h
      simp only at h
      split at h
      · cases h; exact List.mem_cons_self
      · split at h
        · cases h; exact List.mem_cons_of_mem _ (pick_mem r rest _ hp)
        · cases h; exact List.mem_cons_self

/-- What `Window.admit` holds or has signed was there before, or is the
    offer admitted. -/
theorem admit_tickets (r : Window.Rule) (W : Window.Params) (t : Window.St) (o g : Window.Offer)
    (hg : g ∈ (Window.admit r W t o).held ++ (Window.admit r W t o).signed) :
    g ∈ t.held ++ t.signed ∨ g.ticket = o.ticket := by
  unfold Window.admit at hg
  repeat' split at hg
  all_goals
    first
    | exact Or.inl hg
    | (simp only [List.mem_append, List.mem_singleton] at hg; grind)

/-- What the window holds or signs carries a ticket some admitted offer
    carried. -/
theorem tickets_from (W : Window.Params) (T : Nat → Prop) :
    ∀ (es : List Window.Ev) (s : Window.St),
      (∀ g ∈ s.held ++ s.signed, T g.ticket) → (∀ o, Window.Ev.offer o ∈ es → T o.ticket) →
      ∀ g ∈ (Window.run .model W s es).held ++ (Window.run .model W s es).signed, T g.ticket
  | [], s, hs, _ => by simpa [Window.run] using hs
  | e :: rest, s, hs, he => by
    have hclose : ∀ t : Window.St, (∀ g ∈ t.held ++ t.signed, T g.ticket) →
        ∀ g ∈ (Window.close .model W t).held ++ (Window.close .model W t).signed, T g.ticket := by
      intro t ht g hg
      unfold Window.close at hg
      split at hg
      · split at hg
        · rename_i g' hp
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | hg | hg
          · exact ht g (List.mem_append_left _ hg)
          · exact ht g (List.mem_append_right _ hg)
          · subst hg
            have := pick_mem _ _ _ hp
            exact ht _ (List.mem_append_left _ (List.mem_filter.mp this).1)
        · simp only [List.mem_append, List.not_mem_nil, false_or] at hg
          exact ht g (List.mem_append_right _ hg)
      · exact ht g hg
    have step_ok : ∀ g ∈ (Window.step .model W s e).held ++ (Window.step .model W s e).signed,
        T g.ticket := by
      cases e with
      | tick t =>
        exact hclose _ (fun g hg => hs g (by simpa using hg))
      | offer o =>
        have hc := hclose { s with now := max s.now o.arrival } (fun g hg => hs g (by simpa using hg))
        have ho : T o.ticket := he o List.mem_cons_self
        intro g hg
        simp only [Window.step] at hg
        rcases admit_tickets _ _ _ o g hg with h | h
        · exact hc g h
        · rw [h]; exact ho
    exact tickets_from W T rest _ step_ok (fun o ho => he o (List.mem_cons_of_mem _ ho))

theorem toWindow_offer {r : Rule} {P : Params} {es : List Ev} :
    ∀ (ds : List DEv) (o : Window.Offer), Window.Ev.offer o ∈ toWindow r P es ds →
      ∃ seller key, DEv.offer seller key o ∈ ds ∧ refused r P es seller key o.arrival = false
  | [], _, h => by simp [toWindow] at h
  | .tick t :: rest, o, h => by
    simp only [toWindow, List.mem_cons, reduceCtorEq, false_or] at h
    obtain ⟨s, k, hm, hr⟩ := toWindow_offer rest o h
    exact ⟨s, k, List.mem_cons_of_mem _ hm, hr⟩
  | .offer s k o' :: rest, o, h => by
    simp only [toWindow] at h
    split at h
    · obtain ⟨s', k', hm, hr⟩ := toWindow_offer rest o h
      exact ⟨s', k', List.mem_cons_of_mem _ hm, hr⟩
    · rename_i hno
      simp only [List.mem_cons, Window.Ev.offer.injEq] at h
      rcases h with h | h
      · subst h; exact ⟨s, k, List.mem_cons_self, by simpa using hno⟩
      · obtain ⟨s', k', hm, hr⟩ := toWindow_offer rest o h
        exact ⟨s', k', List.mem_cons_of_mem _ hm, hr⟩

/-- **Nothing struck is signed**: the order the desk signs for came from an
    offer whose seller was not refused when it arrived. -/
theorem signed_from_unstruck (P : Params) (W : Window.Params) (es : List Ev) (ds : List DEv)
    (g : Window.Offer) (hg : g ∈ (deskRun .model P W es ds).signed) :
    ∃ seller key o, DEv.offer seller key o ∈ ds ∧ o.ticket = g.ticket ∧
      refused .model P es seller key o.arrival = false := by
  have := tickets_from W
    (fun t => ∃ seller key o, DEv.offer seller key o ∈ ds ∧ o.ticket = t ∧
      refused .model P es seller key o.arrival = false)
    (toWindow .model P es ds) Window.init (by simp [Window.init])
    (fun o ho => by
      obtain ⟨s, k, hm, hr⟩ := toWindow_offer ds o ho
      exact ⟨s, k, o, hm, rfl, hr⟩)
    g (List.mem_append_right _ hg)
  exact this

/-- **The window's laws hold behind the filter**: what is signed is the
    least of what the window held, and at most one offer is signed. -/
theorem signs_min_with_strikes (P : Params) (W : Window.Params) (es : List Ev) (ds : List DEv)
    (g : Window.Offer) (hg : g ∈ (deskRun .model P W es ds).signed) :
    let s := deskRun .model P W es ds
    g ∈ s.held ∧ ∃ t, s.closedAt = some t ∧ Window.eligible .model W t g = true ∧
      ∀ o ∈ s.held, Window.eligible .model W t o = true →
        g.amount ≤ o.amount ∧ (o.amount = g.amount → g.arrival ≤ o.arrival) :=
  Window.signs_min W _ g hg

theorem single_winner_with_strikes (P : Params) (W : Window.Params) (es : List Ev)
    (ds : List DEv) : (deskRun .model P W es ds).signed.length ≤ 1 :=
  Window.single_winner_preserved W _

end Nucleus.ProofCommerce.Strikes

/-! ## Examples and mutants

The night of 2026-11-29, in seconds. S0007's order (digest 78) was signed
for seller 7 offering from key 5, delivery deadline 1795919785 (02:36:25
UTC); it was funded and refunded. S0001's order (digest 6) was signed for
seller 3 and lapsed unfunded. An honest seller 9 (key 4) settled order 11.
`k = 1`, `W = 30 days`. -/
namespace Nucleus.ProofCommerce.Strikes.Examples
open Nucleus.ProofCommerce.Strikes

def P : Params := ⟨1, 2592000⟩
def night : List Ev :=
  [.signed 6 3 2 1795917984, .lapsed 6,
   .signed 78 7 5 1795919785, .funded 78, .refunded 78,
   .signed 11 9 4 1795000000, .funded 11, .settled 11, .withdrawn 7]

/-- The next morning the same seller offers on another row: refused. -/
theorem s0007_seller_refused : refused .model P night 7 5 1795920600 = true := by decide
/-- A new address from the same key: still refused (the strike is linked). -/
theorem same_key_new_address_refused : refused .model P night 8 5 1795920600 = true := by decide
/-- The same address from a new key: refused. -/
theorem same_address_new_key_refused : refused .model P night 7 6 1795920600 = true := by decide
/-- The honest seller who settled: admitted. -/
theorem honest_admitted : refused .model P night 9 4 1795920600 = false := by decide
/-- S0001's seller, whose order lapsed unfunded: no strike. -/
theorem lapse_no_strike : refused .model P night 3 2 1795920600 = false := by decide
/-- Thirty days after the deadline: admitted again. -/
theorem after_window_admitted : refused .model P night 7 5 (1795919785 + 2592000) = false := by
  decide

/-- One window: the struck seller offers 25 at 100, the honest one 30 at 200.
    The model holds only the honest offer and signs it. -/
def W : Window.Params := ⟨600, 1796000000, 60⟩
def morning : List DEv :=
  [.offer 7 5 ⟨1, 25, 1795920100, 1795999000⟩, .offer 9 4 ⟨2, 30, 1795920200, 1795999000⟩,
   .tick 1795920800]
def signedTickets (r : Rule) : List Nat := (deskRun r P W night morning).signed.map (·.ticket)
theorem honest_signed : signedTickets .model = [2] := by decide

/-! Mutants: each switch off admits what the model refuses. -/
/-- `filter` off: the struck seller's cheaper offer is signed. Breaks
    `signed_from_unstruck` and `striker_refused`. -/
theorem mutant_filter_signs_striker : signedTickets { filter := false } = [1] := by decide
/-- `link` off: a new address from the struck key is admitted. Breaks
    `striker_refused` (the `ky = key` case). -/
theorem mutant_link_admits_key : refused { link := false } P night 8 5 1795920600 = false := by
  decide
/-- `expire` off: still refused a year later. Breaks `strikes_expire`. -/
theorem mutant_expire_never_forgives :
    refused { expire := false } P night 7 5 1827455785 = true := by decide
/-- `onlyRefunds` off: S0001's lapse strikes its seller. Breaks
    `strikes_only_from_refunds`. -/
theorem mutant_lapse_strikes : refused { onlyRefunds := false } P night 3 2 1795920600 = true := by
  decide
/-- `atRefund` off: the honest seller's settled order strikes. Breaks
    `honest_seller_never_refused`. -/
theorem mutant_funding_strikes_honest :
    refused { atRefund := false } P night 9 4 1795920600 = true := by decide

end Nucleus.ProofCommerce.Strikes.Examples

/-! Axiom audit: every theorem rests on the standard axioms only. -/
open Nucleus.ProofCommerce.Strikes
/-- info: 'Nucleus.ProofCommerce.Strikes.strikes_only_from_refunds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms strikes_only_from_refunds
/-- info: 'Nucleus.ProofCommerce.Strikes.no_refund_no_strike' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_refund_no_strike
/-- info: 'Nucleus.ProofCommerce.Strikes.honest_seller_never_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms honest_seller_never_refused
/-- info: 'Nucleus.ProofCommerce.Strikes.striker_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms striker_refused
/-- info: 'Nucleus.ProofCommerce.Strikes.strikes_expire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strikes_expire
/-- info: 'Nucleus.ProofCommerce.Strikes.signed_from_unstruck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signed_from_unstruck
/-- info: 'Nucleus.ProofCommerce.Strikes.signs_min_with_strikes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms signs_min_with_strikes
/-- info: 'Nucleus.ProofCommerce.Strikes.single_winner_with_strikes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms single_winner_with_strikes
