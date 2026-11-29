import Window
import Savings
set_option warningAsError true

/- Tip mode: a finder proves that a retailer's own page showed an item, in
   the buyer's size, at a price at or below a signed price history's low,
   and is paid a share of the saving only once the buyer holds what it
   needs to buy at that price. A model of the protocol in
   docs/rfcs/qed-deal-tip-2026-11-29.md; nothing is built to it yet, and it
   moves no funds.

   The buyer posts a want: an item, a size, a condition, the retailers it
   accepts, and its cap (the price it would pay with no help). A finder
   offers a tip: an attested claim (the retailer, item, size, condition,
   price and time a TLS session with the retailer disclosed, bound to the
   offer), and a commitment `H(code)` to what the buyer needs to buy at
   that price: a promo code, or the page's address when the deal needs no
   code. Tips are reviewed on arrival; the ones that pass go into the
   offer window of `Window.lean`, which keeps the least price, of equals
   the earliest. The buyer funds only the finder's fee: the referrer share
   of the saving `cap − price`, as `Savings.split` computes it (30 %,
   rounded down). The finder is paid when it reveals a code whose hash is
   the one it committed to, by the delivery deadline. Past the deadline,
   unrevealed, the fee goes back to the buyer and the finder takes a
   strike.

   **The trust boundary.** Whether the retailer really showed the claim is
   `Ctx.attested`: an abstract predicate, here a parameter. In a build it
   is the check of a TLS attestation (a notary-signed TLSNotary
   presentation, say), and believing it means believing the notary did not
   collude with the finder. Every theorem below that speaks of what the
   retailer showed holds under that predicate and no further; the example
   `lying_notary_pays` shows that a predicate that accepts everything pays
   for a claim the retailer never made. The same holds of the history's
   signature (`Ctx.signed`) and of the hash (`Ctx.hash`, whose collisions
   would let a finder reveal another code). What the model adds is the
   protocol around those three: what is reviewed, what is paid, when, and
   to whom.

   What the model does not cover: whether the code still works when the
   buyer uses it (the attestation shows it worked at the attestation's
   time), the buyer's own purchase, delivery and returns of the item, and
   the retailer's terms on sharing codes (RFC, legal items). -/
namespace Nucleus.ProofCommerce.DealTip

/-- What an attested TLS session with the retailer disclosed. `session` is
    the value the finder bound into the session (the offer's ticket), so an
    attestation made for one offer cannot be replayed under another. -/
structure Claim where
  retailer : Nat
  item : Nat
  size : Nat
  cond : Nat
  price : Nat
  seen : Nat
  session : Nat
  deriving DecidableEq, Repr

/-- A finder's tip: its ticket (the order's digest), the finder, the claim
    and the attestation it comes from, the code commitment, its arrival and
    the latest time the buyer can fund its order. -/
structure Tip where
  ticket : Nat
  finder : Nat
  claim : Claim
  pres : Nat
  commit : Nat
  arrival : Nat
  fundBy : Nat
  deriving DecidableEq, Repr

/-- A price history: who signed it and its observations, (time, price). -/
structure Hist where
  source : Nat
  obs : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The buyer's want. `span` is how far back the low is taken (two years
    is 63,072,000 seconds); `fresh` is how old an attestation may be when
    its tip arrives; `win` the offer window's parameters. -/
structure Post where
  cap : Nat
  item : Nat
  size : Nat
  cond : Nat
  retailers : List Nat
  fresh : Nat
  span : Nat
  source : Nat
  win : Window.Params
  deliverBy : Nat

/-- The three things the model takes on trust (see the trust boundary
    above). -/
structure Ctx where
  /-- The attestation `pres` shows the retailer disclosed the claim. -/
  attested : Nat → Claim → Bool
  /-- The history carries its source's signature. -/
  signed : Hist → Bool
  hash : Nat → Nat

/-- The least of a list. -/
def least : List Nat → Option Nat
  | [] => none
  | x :: xs => some ((least xs).elim x (min x))

/-- The history's low between `lo` and `hi`. -/
def lowOf (h : Hist) (lo hi : Nat) : Option Nat :=
  least ((h.obs.filter fun o => decide (lo ≤ o.1) && decide (o.1 ≤ hi)).map (·.2))

/-- The history reaches back to `lo`: a history shorter than the span
    cannot certify a low over it. -/
def covers (h : Hist) (lo : Nat) : Bool := h.obs.any fun o => decide (o.1 ≤ lo)

/-- The rules, as switches; the model is `Rule.model`. -/
structure Rule where
  /-- Off: the claim need not be attested. -/
  attest : Bool := true
  /-- Off: the attestation need not be bound to this offer. -/
  session : Bool := true
  /-- Off: item, size, condition and retailer are not checked. -/
  fit : Bool := true
  /-- Off: an attestation of any age is accepted. -/
  fresh : Bool := true
  /-- Off: the price need not be at or below the signed history's low. -/
  low : Bool := true
  /-- Off: the fee is the whole saving, not the referrer share. -/
  feeSplit : Bool := true
  /-- Off: the fee is paid at funding, before any reveal. -/
  reveal : Bool := true
  /-- Off: an unrevealed fee stays in escrow and no strike is taken. -/
  refund : Bool := true
  /-- The offer window's own rules. -/
  win : Window.Rule := {}

def Rule.model : Rule := {}

/-- The environment of one post. -/
structure Env where
  ctx : Ctx
  post : Post
  hist : Hist

/-- The low the claim is held to at `now`. -/
def lowAt (e : Env) (now : Nat) : Option Nat := lowOf e.hist (now - e.post.span) now

/-- **The claim predicate**: a tip passes review at its arrival. -/
def claimOk (r : Rule) (e : Env) (t : Tip) : Bool :=
  (!r.attest || e.ctx.attested t.pres t.claim)
  && (!r.session || t.claim.session == t.ticket)
  && (!r.fit || (t.claim.item == e.post.item && t.claim.size == e.post.size
        && t.claim.cond == e.post.cond && e.post.retailers.contains t.claim.retailer))
  && (!r.fresh || (decide (t.claim.seen ≤ t.arrival) && decide (t.arrival - t.claim.seen ≤ e.post.fresh)))
  && decide (t.claim.price < e.post.cap)
  && (!r.low || (e.ctx.signed e.hist && e.hist.source == e.post.source
        && covers e.hist (t.arrival - e.post.span)
        && (match lowAt e t.arrival with
            | some l => decide (t.claim.price ≤ l)
            | none => false)))

/-- The finder's fee for a tip at `price`: the referrer share of the
    saving, from `Savings.split`. -/
def fee (r : Rule) (e : Env) (price : Nat) : Nat :=
  if r.feeSplit then (Savings.split .model e.post.cap price true 0).referrer
  else e.post.cap - price

/-- The tip as the window holds it: its amount is the attested price, so
    the window's least is the lowest price. -/
def toW (t : Tip) : Window.Offer := ⟨t.ticket, t.claim.price, t.arrival, t.fundBy⟩

inductive Ev where
  | offer (t : Tip)
  | tick (now : Nat)
  | fund (ticket now : Nat)
  | reveal (ticket code now : Nat)
  | expire (now : Nat)

structure St where
  win : Window.St
  /-- What was fed to the window, in order (a ghost of `win`). -/
  fed : List Window.Ev
  /-- The tips that passed review. -/
  tips : List Tip
  /-- The funded tip and its fee. -/
  funded : Option (Nat × Nat)
  paid : Option Nat
  refunded : Bool
  strikes : List Nat

def init : St := ⟨Window.init, [], [], none, none, false, []⟩

def findTip (s : St) (tk : Nat) : Option Tip := s.tips.find? (·.ticket == tk)

/-- The window's one signed offer, if any. -/
def winner (s : St) : Option Window.Offer :=
  match s.win.signed with
  | [g] => some g
  | _ => none

/-- The tip a `fund` of ticket `tk` at `n` funds: nothing funded yet, the
    window signed for `tk`, and its order still fundable. -/
def fundable (s : St) (tk n : Nat) : Option Tip :=
  if s.funded = none then
    match winner s with
    | some g => if g.ticket = tk ∧ n ≤ g.fundBy then findTip s tk else none
    | none => none
  else none

/-- Whether a reveal of `c` for `tk` at `n` pays: the funded tip, not yet
    paid nor refunded, by the deadline, and the code's hash is the one the
    tip committed to. -/
def revealable (e : Env) (s : St) (tk c n : Nat) : Bool :=
  match s.funded, findTip s tk with
  | some (tk', _), some t =>
    s.paid.isNone && !s.refunded && tk == tk' && decide (n ≤ e.post.deliverBy)
      && e.ctx.hash c == t.commit
  | _, _ => false

/-- The funded ticket an `expire` at `n` refunds: unpaid, unrefunded, past
    the deadline. -/
def expirable (r : Rule) (e : Env) (s : St) (n : Nat) : Option Nat :=
  match s.funded with
  | some (tk, _) =>
    if s.paid.isNone && !s.refunded && r.refund && decide (e.post.deliverBy < n) then some tk
    else none
  | none => none

def step (r : Rule) (e : Env) (s : St) : Ev → St
  | .offer t =>
    if claimOk r e t then
      { s with win := Window.step r.win e.post.win s.win (.offer (toW t)),
               fed := s.fed ++ [.offer (toW t)], tips := s.tips ++ [t] }
    else s
  | .tick n =>
    { s with win := Window.step r.win e.post.win s.win (.tick n), fed := s.fed ++ [.tick n] }
  | .fund tk n =>
    match fundable s tk n with
    | some t =>
      { s with funded := some (tk, fee r e t.claim.price),
               paid := if r.reveal then s.paid else some tk }
    | none => s
  | .reveal tk c n => if revealable e s tk c n then { s with paid := some tk } else s
  | .expire n =>
    match expirable r e s n with
    | some tk =>
      { s with refunded := true,
               strikes := (findTip s tk).elim s.strikes (fun t => t.finder :: s.strikes) }
    | none => s

def run (r : Rule) (e : Env) (s : St) (es : List Ev) : St := es.foldl (step r e) s

/-! ## Invariant -/

structure Inv (e : Env) (s : St) : Prop where
  /-- The window is what it was fed. -/
  win : s.win = Window.run .model e.post.win Window.init s.fed
  /-- Every offer fed to the window is a tip that passed review. -/
  fed : ∀ w, Window.Ev.offer w ∈ s.fed → ∃ t ∈ s.tips, toW t = w
  /-- Every tip kept passed review. -/
  tips : ∀ t ∈ s.tips, claimOk .model e t = true
  /-- A funded tip was kept, and its fee is the model's. -/
  funded : ∀ tk f, s.funded = some (tk, f) →
    ∃ t, findTip s tk = some t ∧ f = fee .model e t.claim.price
  /-- Only a funded tip is paid. -/
  paid : ∀ tk, s.paid = some tk → ∃ f, s.funded = some (tk, f)

theorem findTip_spec {s : St} {tk : Nat} {t : Tip} (h : findTip s tk = some t) :
    t ∈ s.tips ∧ t.ticket = tk := by
  unfold findTip at h
  have m := List.mem_of_find?_eq_some h
  have p := List.find?_some h
  exact ⟨m, by simpa using p⟩

theorem find_append {l : List Tip} (tk : Nat) (t : Tip) (k : List Tip)
    (h : l.find? (·.ticket == tk) = some t) : (l ++ k).find? (·.ticket == tk) = some t := by
  rw [List.find?_append, h]; rfl

theorem fundable_spec {s : St} {tk n : Nat} {t : Tip} (h : fundable s tk n = some t) :
    s.funded = none ∧ findTip s tk = some t := by
  unfold fundable at h
  by_cases hf : s.funded = none
  · simp only [hf, ↓reduceIte] at h
    refine ⟨hf, ?_⟩
    cases hw : winner s with
    | none => simp [hw] at h
    | some g =>
      simp only [hw] at h
      split at h
      · exact h
      · simp at h
  · simp [hf] at h

theorem revealable_spec {e : Env} {s : St} {tk c n : Nat} (h : revealable e s tk c n = true) :
    ∃ f t, s.funded = some (tk, f) ∧ findTip s tk = some t ∧ s.paid = none ∧
      s.refunded = false ∧ n ≤ e.post.deliverBy ∧ e.ctx.hash c = t.commit := by
  unfold revealable at h
  cases hf : s.funded with
  | none => rw [hf] at h; simp at h
  | some p =>
    obtain ⟨tk', f⟩ := p
    cases ht : findTip s tk with
    | none => rw [hf, ht] at h; simp at h
    | some t =>
      rw [hf, ht] at h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', beq_iff_eq,
        decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hp, hr⟩, rfl⟩, hn⟩, hc⟩ := h
      exact ⟨f, t, rfl, rfl, hp, hr, hn, hc⟩

theorem expirable_spec {r : Rule} {e : Env} {s : St} {n tk : Nat} (h : expirable r e s n = some tk) :
    ∃ f, s.funded = some (tk, f) ∧ s.paid = none := by
  unfold expirable at h
  cases hf : s.funded with
  | none => rw [hf] at h; simp at h
  | some p =>
    obtain ⟨tk', f⟩ := p
    simp only [hf] at h
    split at h
    · rename_i c
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at c
      exact ⟨f, rfl, c.1.1.1⟩
    · simp at h

theorem inv_init (e : Env) : Inv e init := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp [init]

theorem inv_step (e : Env) (s : St) (ev : Ev) (h : Inv e s) : Inv e (step .model e s ev) := by
  cases ev with
  | offer t =>
    by_cases ok : claimOk .model e t = true
    · simp only [step, ok, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Window.run, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [h.win]; rfl
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨t', ht', e'⟩ := h.fed w hw
          exact ⟨t', List.mem_append_left _ ht', e'⟩
        · simp only [List.mem_singleton, Window.Ev.offer.injEq] at hw
          exact ⟨t, List.mem_append_right _ (List.mem_singleton_self _), hw.symm⟩
      · intro t' ht'
        rcases List.mem_append.mp ht' with ht' | ht'
        · exact h.tips t' ht'
        · simp only [List.mem_singleton] at ht'; subst ht'; exact ok
      · intro tk f hf
        obtain ⟨t', ht', hf'⟩ := h.funded tk f hf
        exact ⟨t', find_append tk t' [t] ht', hf'⟩
      · exact h.paid
    · have nok : claimOk .model e t = false := by simpa using ok
      simp only [step, nok]; exact h
  | tick n =>
    refine ⟨?_, ?_, h.tips, h.funded, h.paid⟩
    · simp only [step, Window.run, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [h.win]; rfl
    · intro w hw
      simp only [step] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact h.fed w hw
      · simp at hw
  | fund tk n =>
    cases hx : fundable s tk n with
    | none => simp only [step, hx]; exact h
    | some t =>
      have ⟨hfd, ht⟩ := fundable_spec hx
      simp only [step, hx, Rule.model, ↓reduceIte]
      refine ⟨h.win, h.fed, h.tips, ?_, ?_⟩
      · intro tk' f hf
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact ⟨t, ht, rfl⟩
      · intro tk' hp
        obtain ⟨f, hf⟩ := h.paid tk' hp
        rw [hfd] at hf; simp at hf
  | reveal tk c n =>
    by_cases hx : revealable e s tk c n = true
    · obtain ⟨f, t, hf, _, _, _, _, _⟩ := revealable_spec hx
      simp only [step, hx, ↓reduceIte]
      refine ⟨h.win, h.fed, h.tips, h.funded, ?_⟩
      intro tk' hp
      simp only [Option.some.injEq] at hp; subst hp
      exact ⟨f, hf⟩
    · simp [step, hx]; exact h
  | expire n =>
    cases hx : expirable .model e s n with
    | none => simp only [step, hx]; exact h
    | some tk => simp only [step, hx]; exact ⟨h.win, h.fed, h.tips, h.funded, h.paid⟩

theorem inv_run (e : Env) : ∀ (es : List Ev) (s : St), Inv e s → Inv e (run .model e s es)
  | [], _, h => h
  | ev :: es, s, h => inv_run e es _ (inv_step e s ev h)

theorem reachable (e : Env) (es : List Ev) : Inv e (run .model e init es) :=
  inv_run e es init (inv_init e)

/-! ## Theorems -/

/-- What `claimOk` under the model says, conjunct by conjunct. -/
theorem claimOk_parts (e : Env) (t : Tip) (h : claimOk .model e t = true) :
    e.ctx.attested t.pres t.claim = true ∧ t.claim.session = t.ticket ∧
      t.claim.item = e.post.item ∧ t.claim.size = e.post.size ∧ t.claim.cond = e.post.cond ∧
      t.claim.retailer ∈ e.post.retailers ∧
      t.claim.seen ≤ t.arrival ∧ t.arrival - t.claim.seen ≤ e.post.fresh ∧
      t.claim.price < e.post.cap ∧
      e.ctx.signed e.hist = true ∧ e.hist.source = e.post.source ∧
      covers e.hist (t.arrival - e.post.span) = true ∧
      ∃ l, lowAt e t.arrival = some l ∧ t.claim.price ≤ l := by
  simp only [claimOk, Rule.model, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨ha, hs⟩, ⟨⟨⟨hi, hz⟩, hc⟩, hr⟩⟩, ⟨hat, hfr⟩⟩, hp⟩, ⟨⟨⟨hsg, hsrc⟩, hcov⟩, hlow⟩⟩ := h
  refine ⟨ha, hs, hi, hz, hc, by simpa using hr, hat, hfr, hp, hsg, hsrc, hcov, ?_⟩
  revert hlow
  cases lowAt e t.arrival with
  | none => simp
  | some l => intro hl; exact ⟨l, rfl, by simpa using hl⟩

/-- **The trust boundary.** Everything the protocol knows of what the
    retailer showed is the attestation: a paid tip's claim is one
    `Ctx.attested` accepted. No theorem here says more of the retailer than
    that predicate does (see `lying_notary_pays`). -/
theorem trust_boundary (e : Env) (es : List Ev) (tk : Nat)
    (hp : (run .model e init es).paid = some tk) :
    ∃ t ∈ (run .model e init es).tips, t.ticket = tk ∧ e.ctx.attested t.pres t.claim = true := by
  have h := reachable e es
  obtain ⟨f, hf⟩ := h.paid tk hp
  obtain ⟨t, ht, _⟩ := h.funded tk f hf
  have ⟨m, tkk⟩ := findTip_spec ht
  exact ⟨t, m, tkk, (claimOk_parts e t (h.tips t m)).1⟩

/-- **Pays only a proven saving.** A paid tip passed review: under the
    attestation, the retailer showed the post's item, size and condition,
    at an allowed retailer, recently enough, bound to this offer, at a
    price under the cap and at or below the signed history's low over the
    span, a history that reaches back the whole span. Its fee is the
    referrer share of `cap − price`. -/
theorem pays_only_proven_saving (e : Env) (es : List Ev) (tk : Nat)
    (hp : (run .model e init es).paid = some tk) :
    ∃ t ∈ (run .model e init es).tips, t.ticket = tk ∧ claimOk .model e t = true ∧
      (run .model e init es).funded = some (tk, fee .model e t.claim.price) ∧
      t.claim.price < e.post.cap ∧ ∃ l, lowAt e t.arrival = some l ∧ t.claim.price ≤ l := by
  have h := reachable e es
  obtain ⟨f, hf⟩ := h.paid tk hp
  obtain ⟨t, ht, hfe⟩ := h.funded tk f hf
  have ⟨m, tkk⟩ := findTip_spec ht
  have ok := h.tips t m
  have parts := claimOk_parts e t ok
  exact ⟨t, m, tkk, ok, by rw [hf, hfe], parts.2.2.2.2.2.2.2.2.1, parts.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **The fee is bounded by the saving**: at most 30 % of `cap − price`. -/
theorem fee_bounded_by_saving (e : Env) (es : List Ev) (tk f : Nat)
    (hf : (run .model e init es).funded = some (tk, f)) :
    ∃ t ∈ (run .model e init es).tips, t.ticket = tk ∧ t.claim.price < e.post.cap ∧
      f * 10000 ≤ 3000 * (e.post.cap - t.claim.price) := by
  have h := reachable e es
  obtain ⟨t, ht, hfe⟩ := h.funded tk f hf
  have ⟨m, tkk⟩ := findTip_spec ht
  refine ⟨t, m, tkk, (claimOk_parts e t (h.tips t m)).2.2.2.2.2.2.2.2.1, ?_⟩
  subst hfe
  simp only [fee, Rule.model, ↓reduceIte, Savings.split_model, ↓reduceIte]
  have := Nat.div_mul_le_self ((e.post.cap - t.claim.price) * 3000) 10000
  rw [Nat.mul_comm 3000]
  exact this

/-- **No pay without the reveal**: the step that pays a tip is a reveal, by
    the delivery deadline, of a code whose hash is the one the tip
    committed to, and the fee was funded and not refunded. -/
theorem no_pay_without_reveal (e : Env) (s : St) (ev : Ev) (tk : Nat)
    (h0 : s.paid = none) (h1 : (step .model e s ev).paid = some tk) :
    ∃ c n t, ev = .reveal tk c n ∧ findTip s tk = some t ∧ e.ctx.hash c = t.commit ∧
      n ≤ e.post.deliverBy ∧ s.refunded = false ∧ ∃ f, s.funded = some (tk, f) := by
  cases ev with
  | offer t =>
    by_cases ok : claimOk .model e t = true
    · simp [step, ok, h0] at h1
    · simp [step, ok, h0] at h1
  | tick n => simp only [step] at h1; rw [h0] at h1; simp at h1
  | fund tk' n =>
    cases hx : fundable s tk' n with
    | none => simp only [step, hx] at h1; rw [h0] at h1; simp at h1
    | some t => simp only [step, hx, Rule.model, ↓reduceIte] at h1; rw [h0] at h1; simp at h1
  | reveal tk' c n =>
    by_cases hx : revealable e s tk' c n = true
    · simp only [step, hx, ↓reduceIte, Option.some.injEq] at h1; subst h1
      obtain ⟨f, t, hf, ht, _, hr, hn, hc⟩ := revealable_spec hx
      exact ⟨c, n, t, rfl, ht, hc, hn, hr, f, hf⟩
    · simp [step, hx, h0] at h1
  | expire n =>
    cases hx : expirable .model e s n with
    | none => simp only [step, hx] at h1; rw [h0] at h1; simp at h1
    | some tk' => simp only [step, hx] at h1; rw [h0] at h1; simp at h1

/-- **A bad reveal refunds**: a funded tip still unrevealed when its
    deadline has passed is refunded to the buyer, and its finder takes a
    strike. -/
theorem bad_reveal_refunds (e : Env) (s : St) (tk f n : Nat) (t : Tip)
    (hf : s.funded = some (tk, f)) (hp : s.paid = none) (hr : s.refunded = false)
    (ht : findTip s tk = some t) (late : e.post.deliverBy < n) :
    (step .model e s (.expire n)).refunded = true ∧
      t.finder ∈ (step .model e s (.expire n)).strikes := by
  have hx : expirable .model e s n = some tk := by
    simp [expirable, hf, hp, hr, Rule.model, late]
  simp [step, hx, ht]

/-- Once refunded, a tip is never paid. -/
theorem no_pay_after_refund (e : Env) (s : St) (ev : Ev)
    (h0 : s.paid = none) (hr : s.refunded = true) : (step .model e s ev).paid = none := by
  cases ev with
  | offer t =>
    by_cases ok : claimOk .model e t = true
    · simp [step, ok, h0]
    · simp [step, ok, h0]
  | tick n => exact h0
  | fund tk n =>
    cases hx : fundable s tk n with
    | none => simp only [step, hx]; exact h0
    | some t => simp only [step, hx, Rule.model, ↓reduceIte]; exact h0
  | reveal tk c n =>
    by_cases hx : revealable e s tk c n = true
    · obtain ⟨_, _, _, _, _, hr', _, _⟩ := revealable_spec hx
      rw [hr] at hr'; simp at hr'
    · simp [step, hx, h0]
  | expire n =>
    cases hx : expirable .model e s n with
    | none => simp only [step, hx]; exact h0
    | some tk => simp only [step, hx]; exact h0

/-- **The lowest attested price wins**: what the window signs for is the
    least price among the tips that passed review and still could be
    funded at the close (of equals, the earliest): `Window.signs_min` over
    what the window was fed, and everything fed passed review. -/
theorem lowest_attested_wins (e : Env) (es : List Ev) (g : Window.Offer)
    (hg : g ∈ (run .model e init es).win.signed) :
    let s := run .model e init es
    let w := Window.run .model e.post.win Window.init s.fed
    (g ∈ w.held ∧ ∃ t, w.closedAt = some t ∧ Window.eligible .model e.post.win t g = true ∧
      ∀ o ∈ w.held, Window.eligible .model e.post.win t o = true →
        g.amount ≤ o.amount ∧ (o.amount = g.amount → g.arrival ≤ o.arrival)) ∧
    ∀ o, Window.Ev.offer o ∈ s.fed → ∃ t ∈ s.tips, claimOk .model e t = true ∧ toW t = o := by
  intro s w
  have h := reachable e es
  have hg' : g ∈ (Window.run .model e.post.win Window.init s.fed).signed := by
    rw [← h.win]; exact hg
  refine ⟨Window.signs_min e.post.win s.fed g hg', fun o ho => ?_⟩
  obtain ⟨t, ht, he⟩ := h.fed o ho
  exact ⟨t, ht, h.tips t ht, he⟩

/-- **A stale attestation is refused**: a tip whose attestation is older
    than the post allows on arrival changes nothing. -/
theorem stale_attestation_refused (e : Env) (s : St) (t : Tip)
    (stale : e.post.fresh < t.arrival - t.claim.seen) : step .model e s (.offer t) = s := by
  have : claimOk .model e t = false := by
    cases hc : claimOk .model e t with
    | false => rfl
    | true => have := (claimOk_parts e t hc).2.2.2.2.2.2.2.1; omega
  simp [step, this]

/-- **Not a low is refused**: a tip priced above the signed history's low
    over the span, or with no observation in it, changes nothing. -/
theorem not_a_low_refused (e : Env) (s : St) (t : Tip)
    (above : ∀ l, lowAt e t.arrival = some l → l < t.claim.price) :
    step .model e s (.offer t) = s := by
  have : claimOk .model e t = false := by
    cases hc : claimOk .model e t with
    | false => rfl
    | true =>
      obtain ⟨l, hl, hle⟩ := (claimOk_parts e t hc).2.2.2.2.2.2.2.2.2.2.2.2
      have := above l hl; omega
  simp [step, this]

end Nucleus.ProofCommerce.DealTip

/-! ## Worked examples: the running-shoe want, in cents and seconds -/
namespace Nucleus.ProofCommerce.DealTip.Examples
open Nucleus.ProofCommerce.DealTip

/-- Two years, in seconds. -/
def twoYears : Nat := 63072000
def now : Nat := 70000000

/-- Retailer 7 is allowed; item 1, US 10.5 (105), new (1); cap $140; the
    window 600 s; delivery (the reveal) within a day. -/
def post : Post :=
  ⟨14000, 1, 105, 1, [7], 3600, twoYears, 5, ⟨600, now + 100000, 60⟩, now + 86400⟩

/-- The source's signed history: $110 before the span, $89 a year ago,
    $120 last month. Its low over the span is $89. -/
def hist : Hist := ⟨5, [(5000000, 11000), (now - 31536000, 8900), (now - 2592000, 12000)]⟩

/-- An honest context: attestation 100 shows only the claim `shown`;
    the hash adds 1000. -/
def shown : Claim := ⟨7, 1, 105, 1, 8500, now - 60, 1⟩
def ctx : Ctx := ⟨fun p c => p == 100 && c == shown, fun h => h.source == 5, (· + 1000)⟩
def env : Env := ⟨ctx, post, hist⟩

/-- The finder 9's tip at $85, code 42 committed. -/
def tip : Tip := ⟨1, 9, shown, 100, 1042, now, now + 100000⟩

def happy : List Ev := [.offer tip, .tick (now + 600), .fund 1 (now + 700), .reveal 1 42 (now + 1000)]

/-- Admitted and paid; the fee is 30 % of the $55 saving, $16.50. -/
theorem shoe_paid : (run .model env init happy).paid = some 1 := by decide
theorem shoe_fee : (run .model env init happy).funded = some (1, 1650) := by decide

/-- $95 is not a low ($89): refused. -/
def at95 : Claim := { shown with price := 9500 }
def ctx95 : Ctx := { ctx with attested := fun p c => p == 100 && c == at95 }
theorem not_a_low : (run .model ⟨ctx95, post, hist⟩ init
    [.offer { tip with claim := at95 }, .tick (now + 600)]).tips = [] := by decide

/-- An attestation two hours old: refused. -/
def old : Claim := { shown with seen := now - 7200 }
def ctxOld : Ctx := { ctx with attested := fun p c => p == 100 && c == old }
theorem stale : (run .model ⟨ctxOld, post, hist⟩ init [.offer { tip with claim := old }]).tips = [] := by
  decide

/-- The wrong size (US 10, 100): refused. -/
def size10 : Claim := { shown with size := 100 }
def ctx10 : Ctx := { ctx with attested := fun p c => p == 100 && c == size10 }
theorem wrong_size : (run .model ⟨ctx10, post, hist⟩ init [.offer { tip with claim := size10 }]).tips = [] := by
  decide

/-- A bad reveal (code 41) is not paid; past the deadline the fee is
    refunded and finder 9 takes a strike. -/
def bad : List Ev :=
  [.offer tip, .tick (now + 600), .fund 1 (now + 700), .reveal 1 41 (now + 1000), .expire (now + 86401)]
theorem bad_reveal :
    (run .model env init bad).paid = none ∧ (run .model env init bad).refunded = true ∧
      (run .model env init bad).strikes = [9] := by decide

/-- Two tips: $85 and $80 from finder 8; the lower wins and is funded. -/
def shown80 : Claim := { shown with price := 8000, session := 2 }
def ctx2 : Ctx := { ctx with attested := fun p c => (p == 100 && c == shown) || (p == 101 && c == shown80) }
def tip80 : Tip := ⟨2, 8, shown80, 101, 1043, now + 10, now + 100000⟩
def two : List Ev := [.offer tip, .offer tip80, .tick (now + 600), .fund 2 (now + 700)]
theorem lower_wins : (run .model ⟨ctx2, post, hist⟩ init two).funded = some (2, 1800) := by decide

/-- **`lying_notary_pays`**: the trust boundary, shown. A context whose
    attestation check accepts anything pays a tip at $1 the retailer never
    showed. -/
def lie : Claim := { shown with price := 100 }
def liar : Ctx := { ctx with attested := fun _ _ => true }
theorem lying_notary_pays :
    (run .model ⟨liar, post, hist⟩ init
      [.offer { tip with claim := lie }, .tick (now + 600), .fund 1 (now + 700), .reveal 1 42 (now + 1000)]).paid
      = some 1 := by decide

/-- The model refuses each case a mutant below admits. -/
theorem unattested_unpaid :
    (run .model env init
      [.offer { tip with claim := lie }, .tick (now + 600), .fund 1 (now + 700), .reveal 1 42 (now + 1000)]).paid
      = none := by decide
theorem session_bound : (run .model env init [.offer { tip with ticket := 3 }]).tips = [] := by decide
theorem fund_alone_unpaid :
    (run .model env init [.offer tip, .tick (now + 600), .fund 1 (now + 700)]).paid = none := by decide

/-! ### Mutants: each theorem with one switch turned -/

/-- `attest` off breaks `pays_only_proven_saving`/`trust_boundary`: an
    unattested claim at $1 is paid. -/
theorem mutant_attest :
    (run { attest := false } env init
      [.offer { tip with claim := lie }, .tick (now + 600), .fund 1 (now + 700), .reveal 1 42 (now + 1000)]).paid
      = some 1 := by decide

/-- `session` off: an attestation made for offer 1 is admitted under
    offer 3. -/
theorem mutant_session :
    (run { session := false } env init [.offer { tip with ticket := 3 }]).tips.length = 1 := by decide

/-- `fit` off breaks `pays_only_proven_saving`: the wrong size is
    admitted. -/
theorem mutant_matches :
    (run { fit := false } ⟨ctx10, post, hist⟩ init [.offer { tip with claim := size10 }]).tips.length = 1 := by
  decide

/-- `fresh` off breaks `stale_attestation_refused`. -/
theorem mutant_fresh :
    (run { fresh := false } ⟨ctxOld, post, hist⟩ init [.offer { tip with claim := old }]).tips.length = 1 := by
  decide

/-- `low` off breaks `not_a_low_refused`: $95 is admitted. -/
theorem mutant_low :
    (run { low := false } ⟨ctx95, post, hist⟩ init [.offer { tip with claim := at95 }]).tips.length = 1 := by
  decide

/-- `feeSplit` off breaks `fee_bounded_by_saving`: the fee is the whole
    $55 saving, above 30 % of it. -/
theorem mutant_feeSplit :
    (run { feeSplit := false } env init happy).funded = some (1, 5500) ∧ ¬ (5500 * 10000 ≤ 3000 * 5500) := by
  decide

/-- `reveal` off breaks `no_pay_without_reveal`: funding alone pays. -/
theorem mutant_reveal :
    (run { reveal := false } env init [.offer tip, .tick (now + 600), .fund 1 (now + 700)]).paid = some 1 := by
  decide

/-- `refund` off breaks `bad_reveal_refunds`: the fee stays in escrow and no
    strike is taken. -/
theorem mutant_refund :
    (run { refund := false } env init bad).refunded = false ∧ (run { refund := false } env init bad).strikes = [] := by
  decide

/-- The window's `minimum` off breaks `lowest_attested_wins`: the $85 tip,
    first held, is funded over the $80 one. -/
theorem mutant_minimum :
    (run { win := { minimum := false } } ⟨ctx2, post, hist⟩ init two).funded = none ∧
      (run { win := { minimum := false } } ⟨ctx2, post, hist⟩ init
        [.offer tip, .offer tip80, .tick (now + 600), .fund 1 (now + 700)]).funded = some (1, 1650) := by
  decide

end Nucleus.ProofCommerce.DealTip.Examples

/-! ## Axiom guards: no theorem rests on more than `propext` and `Quot.sound` -/
namespace Nucleus.ProofCommerce.DealTip
/-- info: 'Nucleus.ProofCommerce.DealTip.trust_boundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms trust_boundary
/-- info: 'Nucleus.ProofCommerce.DealTip.pays_only_proven_saving' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pays_only_proven_saving
/-- info: 'Nucleus.ProofCommerce.DealTip.fee_bounded_by_saving' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fee_bounded_by_saving
/-- info: 'Nucleus.ProofCommerce.DealTip.no_pay_without_reveal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_pay_without_reveal
/-- info: 'Nucleus.ProofCommerce.DealTip.no_pay_after_refund' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_pay_after_refund
/-- info: 'Nucleus.ProofCommerce.DealTip.lowest_attested_wins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lowest_attested_wins
/-- info: 'Nucleus.ProofCommerce.DealTip.stale_attestation_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stale_attestation_refused
/-- info: 'Nucleus.ProofCommerce.DealTip.not_a_low_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_a_low_refused
/-- info: 'Nucleus.ProofCommerce.DealTip.bad_reveal_refunds' depends on axioms: [propext] -/
#guard_msgs in #print axioms bad_reveal_refunds
end Nucleus.ProofCommerce.DealTip
