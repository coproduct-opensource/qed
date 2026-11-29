import Std
import Window
set_option warningAsError true

/- The hosted inbox of one post an outside buyer made: what the service
   behind `qed.coproduct.dev/post` may do with the offers for that post, and
   with the buyer's signature. A model; it signs nothing and moves no funds.
   docs/rfcs/qed-outside-buyer-inbox-2026-11-29.md.

   The buyer sends `post` from its own wallet, so the board's poster is the
   buyer (`NucleusBoard.sol:67-85`: `posterOf[id] = msg.sender`, and only
   the poster may withdraw). The buyer's USDC moves only by an EIP-3009
   authorization whose nonce is the order's digest (`NucleusVault3.sol:
   236-283`), so only the buyer's own signature over the exact order can fund
   it. The inbox holds no key. What it does:
   * collects the offers for the post and runs the desk's window on them
     (`Window.lean`, imported, not restated): the lowest that still passes
     review at the close, ties to the earliest;
   * then waits for the buyer's signature over that winner, and relays it to
     the seller, once, while the order can still be funded;
   * refuses every other signature: before the close, for another order,
     by another signer, a second one, or too late to fund.

   Phases, derived from the state (`phase`): watching (no offer held),
   collecting (a window open), awaiting (a winner and no relay yet), relayed,
   and expired (a winner whose order can no longer be funded in time).

   Offers reach the inbox already reviewed: the predicate is the desk's
   `review_only`, which this file takes as given, as `Window.lean` does. An
   offer's ticket is its order's digest. The digest commits to the order's
   salt, so the salt is a function of the ticket here (`Ctx.saltOf`), and a
   referral bound in the salt (`keccak("NucleusReferralV1" ‖ referrer ‖
   nonce)`, `Savings.lean`) is a fact about the ticket (`Ctx.ref`).

   Core Lean only. No `sorry`, no `native_decide`, no `axiom`. -/
namespace Nucleus.ProofCommerce.Inbox

open Nucleus.ProofCommerce

/-- A buyer's signature over an order, as the inbox receives it: the digest
    signed, who signed (recovered from the signature), and the order's salt. -/
structure Sig where
  digest : Nat
  signer : Nat
  salt : Nat
  deriving DecidableEq, Repr

/-- What the inbox serves: the window's parameters, the post's poster (the
    buyer), the salt each digest commits to, and the referral preimage. -/
structure Ctx where
  P : Window.Params
  poster : Nat
  saltOf : Nat → Nat
  ref : Nat → Nat → Nat

inductive Ev where
  /-- An offer that passed review. -/
  | offer (o : Window.Offer)
  | tick (now : Nat)
  /-- The buyer's signature arrives at `at`. -/
  | sig (s : Sig) (at_ : Nat)

structure St where
  /-- The window, exactly as the desk runs it. -/
  win : Window.St
  /-- Every signature the buyer sent, in order. -/
  received : List Sig
  /-- What the inbox relayed to the seller, with the time. -/
  relayed : List (Sig × Nat)

def init : St := ⟨Window.init, [], []⟩

/-- The rules, as switches; the model is `Rule.model`. -/
structure Rule where
  /-- On: the inbox relays a signature of its own making at the close. -/
  forge : Bool := false
  /-- On: any signer's signature is relayed. -/
  anySigner : Bool := false
  /-- On: a signature over any order is relayed. -/
  anyDigest : Bool := false
  /-- On: a second signature is relayed. -/
  many : Bool := false
  /-- On: a signature is relayed whatever the time left to fund. -/
  late : Bool := false
  /-- Off: the relay carries the inbox's own salt, not the signed one. -/
  keepSalt : Bool := true

def Rule.model : Rule := {}

/-- The salt a rewriting inbox would put in (the `keepSalt` mutant). -/
def inboxSalt : Nat := 0

/-- The window event an inbox event drives. -/
def proj : Ev → Window.Ev
  | .offer o => .offer o
  | .tick t => .tick t
  | .sig _ t => .tick t

/-- Whether a signature is relayed, in the state after its arrival. -/
def relayOk (q : Rule) (C : Ctx) (s : St) (σ : Sig) : Bool :=
  (q.many || s.relayed.isEmpty) &&
  match s.win.signed with
  | [g] =>
    (q.anyDigest || σ.digest == g.ticket) && (q.anySigner || σ.signer == C.poster)
      && σ.salt == C.saltOf σ.digest
      && (q.late || decide (s.win.now + C.P.lead ≤ g.fundBy))
  | _ => false

def step (q : Rule) (C : Ctx) (s : St) : Ev → St
  | .offer o => { s with win := Window.step .model C.P s.win (.offer o) }
  | .tick t =>
    let s1 := { s with win := Window.step .model C.P s.win (.tick t) }
    if q.forge then
      match s1.win.signed, s1.relayed with
      | [g], [] => { s1 with relayed := [(⟨g.ticket, C.poster, C.saltOf g.ticket⟩, s1.win.now)] }
      | _, _ => s1
    else s1
  | .sig σ t =>
    let s1 := { s with win := Window.step .model C.P s.win (.tick t), received := s.received ++ [σ] }
    if relayOk q C s1 σ then
      let out : Sig := if q.keepSalt then σ else { σ with salt := inboxSalt }
      { s1 with relayed := s1.relayed ++ [(out, s1.win.now)] }
    else s1

def run (q : Rule) (C : Ctx) (s : St) (es : List Ev) : St := es.foldl (step q C) s

/-- The signatures the buyer sent in `es`. -/
def sigs : List Ev → List Sig
  | [] => []
  | .sig σ _ :: es => σ :: sigs es
  | _ :: es => sigs es

inductive Phase where
  | watching
  | collecting
  | awaiting
  | relayed
  | expired
  deriving DecidableEq, Repr

def phase (C : Ctx) (s : St) : Phase :=
  match s.win.signed, s.relayed with
  | [], _ => if s.win.held.isEmpty then .watching else .collecting
  | _, _ :: _ => .relayed
  | g :: _, [] => if s.win.now + C.P.lead ≤ g.fundBy then .awaiting else .expired

/-! ## The window inside is the desk's -/

theorem step_win (q : Rule) (C : Ctx) (s : St) (e : Ev) :
    (step q C s e).win = Window.step .model C.P s.win (proj e) := by
  cases e with
  | offer o => rfl
  | tick t =>
    simp only [step, proj]
    split
    · split <;> rfl
    · rfl
  | sig σ t =>
    simp only [step, proj]
    split <;> rfl

theorem run_win (q : Rule) (C : Ctx) : ∀ (es : List Ev) (s : St),
    (run q C s es).win = Window.run .model C.P s.win (es.map proj)
  | [], _ => rfl
  | e :: es, s => by
    simp only [run, List.foldl_cons, List.map_cons, Window.run] at *
    rw [← step_win]
    exact run_win q C es (step q C s e)

theorem win_reach (q : Rule) (C : Ctx) (es : List Ev) :
    (run q C init es).win = Window.run .model C.P Window.init (es.map proj) :=
  run_win q C es init

theorem run_snoc (q : Rule) (C : Ctx) (s : St) (es : List Ev) (e : Ev) :
    run q C s (es ++ [e]) = step q C (run q C s es) e := by
  simp [run, List.foldl_append]

theorem admit_signed (P : Window.Params) (v : Window.St) (o : Window.Offer) :
    (Window.admit .model P v o).signed = v.signed ∧ (Window.admit .model P v o).now = v.now := by
  unfold Window.admit
  simp only [Window.Rule.model, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> (try split) <;> exact ⟨rfl, rfl⟩

theorem close_signed (P : Window.Params) (v : Window.St) :
    (∃ l, (Window.close .model P v).signed = v.signed ++ l) ∧ (Window.close .model P v).now = v.now := by
  simp only [Window.close]
  split
  · split
    · exact ⟨⟨[_], rfl⟩, rfl⟩
    · exact ⟨⟨[], by simp⟩, rfl⟩
  · exact ⟨⟨[], by simp⟩, rfl⟩

/-- The window's `signed` only grows, and its clock never goes back. -/
theorem window_step_facts (P : Window.Params) (w : Window.St) (e : Window.Ev) :
    (∃ l, (Window.step .model P w e).signed = w.signed ++ l) ∧ w.now ≤ (Window.step .model P w e).now := by
  cases e with
  | tick t =>
    obtain ⟨⟨l, hl⟩, hn⟩ := close_signed P { w with now := max w.now t }
    refine ⟨⟨l, ?_⟩, ?_⟩
    · show (Window.close .model P _).signed = _; rw [hl]
    · show w.now ≤ (Window.close .model P _).now; rw [hn]; exact Nat.le_max_left _ _
  | offer o =>
    obtain ⟨⟨l, hl⟩, hn⟩ := close_signed P { w with now := max w.now o.arrival }
    obtain ⟨as, an⟩ := admit_signed P (Window.close .model P { w with now := max w.now o.arrival }) o
    refine ⟨⟨l, ?_⟩, ?_⟩
    · show (Window.admit .model P (Window.close .model P _) o).signed = _; rw [as, hl]
    · show w.now ≤ (Window.admit .model P (Window.close .model P _) o).now
      rw [an, hn]; exact Nat.le_max_left _ _

theorem received_reach (q : Rule) (C : Ctx) : ∀ (es : List Ev) (s : St),
    (run q C s es).received = s.received ++ sigs es
  | [], s => by simp [run, sigs]
  | e :: es, s => by
    have ih := received_reach q C es (step q C s e)
    simp only [run, List.foldl_cons] at ih ⊢
    rw [ih]
    cases e with
    | offer o => simp [step, sigs]
    | tick t =>
      simp only [step, sigs]
      split
      · split <;> rfl
      · rfl
    | sig σ t =>
      simp only [step, sigs]
      split <;> simp

/-! ## The invariant -/

/-- What every relay in a reachable state satisfies. -/
structure Inv (C : Ctx) (s : St) : Prop where
  one : s.relayed.length ≤ 1
  each : ∀ p ∈ s.relayed, p.1 ∈ s.received ∧ p.1.signer = C.poster ∧
    p.1.salt = C.saltOf p.1.digest ∧ p.2 ≤ s.win.now ∧
    ∃ g, s.win.signed = [g] ∧ p.1.digest = g.ticket ∧ p.2 + C.P.lead ≤ g.fundBy

theorem window_run_snoc (P : Window.Params) (ws : List Window.Ev) (x : Window.Ev) :
    Window.run .model P Window.init (ws ++ [x]) = Window.step .model P (Window.run .model P Window.init ws) x := by
  simp [Window.run, List.foldl_append]

/-- One step keeps the invariant, from a state whose window the desk's
    window reaches. -/
theorem inv_step (C : Ctx) (s : St) (ws : List Window.Ev)
    (hw : s.win = Window.run .model C.P Window.init ws) (ih : Inv C s) (e : Ev) :
    Inv C (step .model C s e) := by
  have hw' : (step .model C s e).win = Window.run .model C.P Window.init (ws ++ [proj e]) := by
    rw [step_win, window_run_snoc, hw]
  have one_win := Window.single_winner_preserved C.P (ws ++ [proj e])
  rw [← hw'] at one_win
  obtain ⟨grows, mono⟩ := window_step_facts C.P s.win (proj e)
  rw [← step_win .model C s e] at grows mono
  have keep : ∀ g, s.win.signed = [g] → (step .model C s e).win.signed = [g] := by
    intro g hg
    obtain ⟨l, hl⟩ := grows
    rw [hg] at hl
    rw [hl] at one_win ⊢
    cases l with
    | nil => rfl
    | cons x xs => simp at one_win
  have recv : s.received ⊆ (step .model C s e).received := by
    have h1 := received_reach .model C [e] s
    simp only [run, List.foldl_cons, List.foldl_nil] at h1
    rw [h1]; exact List.subset_append_left _ _
  have old : ∀ p ∈ s.relayed,
      p.1 ∈ (step .model C s e).received ∧ p.1.signer = C.poster ∧
        p.1.salt = C.saltOf p.1.digest ∧ p.2 ≤ (step .model C s e).win.now ∧
        ∃ g, (step .model C s e).win.signed = [g] ∧ p.1.digest = g.ticket ∧
          p.2 + C.P.lead ≤ g.fundBy := by
    intro p hp
    obtain ⟨r, sg, sl, le, g, hg, d, f⟩ := ih.each p hp
    exact ⟨recv r, sg, sl, Nat.le_trans le mono, g, keep g hg, d, f⟩
  cases e with
  | offer o => exact ⟨by simpa [step] using ih.one, by simpa [step] using old⟩
  | tick t =>
    exact ⟨by simpa [step, Rule.model] using ih.one, by simpa [step, Rule.model] using old⟩
  | sig σ t =>
    simp only [step] at old ⊢
    split
    · rename_i ok
      simp only [relayOk, Rule.model, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff] at ok
      obtain ⟨empty, rest⟩ := ok
      refine ⟨by simp [empty], ?_⟩
      intro p hp
      simp only [empty, List.nil_append, List.mem_singleton] at hp
      subst hp
      split at rest
      · rename_i g hg
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at rest
        obtain ⟨⟨⟨d, sg⟩, sl⟩, f⟩ := rest
        exact ⟨List.mem_append_right _ (List.mem_singleton_self _), sg, sl, Nat.le_refl _,
          g, hg, d, f⟩
      · simp at rest
    · rename_i nok
      simp only [nok] at old
      exact ⟨ih.one, old⟩

theorem inv_run (C : Ctx) : ∀ (es : List Ev) (s : St) (ws : List Window.Ev),
    s.win = Window.run .model C.P Window.init ws → Inv C s → Inv C (run .model C s es)
  | [], _, _, _, h => h
  | e :: es, s, ws, hw, h => by
    have hw' : (step .model C s e).win = Window.run .model C.P Window.init (ws ++ [proj e]) := by
      rw [step_win, window_run_snoc, hw]
    exact inv_run C es (step .model C s e) (ws ++ [proj e]) hw' (inv_step C s ws hw h e)

theorem inv_reach (C : Ctx) (es : List Ev) : Inv C (run .model C init es) :=
  inv_run C es init [] rfl ⟨by simp [init], by simp [init]⟩

/-! ## Theorems -/

/-- **The inbox never signs**: everything it relayed is a signature the
    buyer sent. -/
theorem inbox_never_signs (C : Ctx) (es : List Ev) :
    ∀ p ∈ (run .model C init es).relayed, p.1 ∈ sigs es := by
  intro p hp
  have := ((inv_reach C es).each p hp).1
  rw [received_reach] at this
  simpa [init] using this

/-- **Only the window's winner is relayed, signed by the poster**: the
    relayed digest is the order the desk's window signs for (the least of
    the offers that still passed review at its close, the earliest of
    equals), and its signer is the post's poster. -/
theorem relays_only_the_window_winner (C : Ctx) (es : List Ev) :
    ∀ p ∈ (run .model C init es).relayed, p.1.signer = C.poster ∧
      ∃ g, (Window.run .model C.P Window.init (es.map proj)).signed = [g] ∧
        p.1.digest = g.ticket ∧
        let w := Window.run .model C.P Window.init (es.map proj)
        g ∈ w.held ∧ ∃ t, w.closedAt = some t ∧ Window.eligible .model C.P t g = true ∧
          ∀ o ∈ w.held, Window.eligible .model C.P t o = true →
            g.amount ≤ o.amount ∧ (o.amount = g.amount → g.arrival ≤ o.arrival) := by
  intro p hp
  obtain ⟨_, sg, _, _, g, hg, d, _⟩ := (inv_reach C es).each p hp
  rw [win_reach] at hg
  refine ⟨sg, g, hg, d, ?_⟩
  exact Window.signs_min C.P (es.map proj) g (by rw [hg]; exact List.mem_singleton_self _)

/-- **One relay per post.** -/
theorem one_relay_per_post (C : Ctx) (es : List Ev) :
    (run .model C init es).relayed.length ≤ 1 :=
  (inv_reach C es).one

/-- **No relay once the order cannot be funded in time**: a relay leaves
    the seller at least `lead` seconds before the order's funding deadline;
    from then on the post is expired, not awaiting. -/
theorem no_relay_after_fundBy (C : Ctx) (es : List Ev) :
    ∀ p ∈ (run .model C init es).relayed, ∃ g,
      (run .model C init es).win.signed = [g] ∧ p.2 + C.P.lead ≤ g.fundBy := by
  intro p hp
  obtain ⟨_, _, _, _, g, hg, _, f⟩ := (inv_reach C es).each p hp
  exact ⟨g, hg, f⟩

/-- **No signature is asked for before the close**: the inbox has a winner
    to ask the buyer about only once the desk's window has closed, `W` after
    its first offer or at the post's funding deadline (`Window.no_sign_before_close`). -/
theorem no_sign_request_before_close (C : Ctx) (es : List Ev)
    (hne : (run .model C init es).win.signed ≠ []) :
    ∃ f t, (run .model C init es).win.first = some f ∧
      (run .model C init es).win.closedAt = some t ∧ min (f + C.P.window) C.P.fundBy ≤ t := by
  rw [win_reach] at hne ⊢
  exact Window.no_sign_before_close C.P (es.map proj) hne

/-- **A stale signature is refused**: a signature over an order that is not
    the window's winner (another offer, or one from a window that closed with
    nothing eligible and was discarded) is never relayed. -/
theorem stale_signature_refused (C : Ctx) (es : List Ev) (σ : Sig)
    (h : ∀ g ∈ (run .model C init es).win.signed, σ.digest ≠ g.ticket) :
    ∀ t, (σ, t) ∉ (run .model C init es).relayed := by
  intro t hp
  obtain ⟨_, _, _, _, g, hg, d, _⟩ := (inv_reach C es).each _ hp
  exact h g (by rw [hg]; exact List.mem_singleton_self _) d

/-- **The referral survives the relay**: the relayed salt is the one the
    winning order's digest commits to, so a referrer bound in it
    (`Savings.referral_bound_before_funding`) is the one the seller funds. -/
theorem referral_survives_relay (C : Ctx) (es : List Ev) :
    ∀ p ∈ (run .model C init es).relayed, ∃ g,
      (run .model C init es).win.signed = [g] ∧ p.1.salt = C.saltOf g.ticket ∧
        ∀ referrer nonce, C.ref referrer nonce = C.saltOf g.ticket →
          p.1.salt = C.ref referrer nonce := by
  intro p hp
  obtain ⟨_, _, sl, _, g, hg, d, _⟩ := (inv_reach C es).each p hp
  refine ⟨g, hg, by rw [sl, d], fun r n e => by rw [sl, d, e]⟩

/-- A step adds at most relays made at its own time. -/
theorem step_relayed (C : Ctx) (s : St) (e : Ev) :
    ∀ p ∈ (step .model C s e).relayed, p ∈ s.relayed ∨ p.2 = (step .model C s e).win.now := by
  intro p hp
  cases e with
  | offer o => exact .inl (by simpa [step] using hp)
  | tick t => exact .inl (by simpa [step, Rule.model] using hp)
  | sig σ t =>
    simp only [step] at hp ⊢
    split at hp
    · rename_i ok
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | hp
      · exact .inl hp
      · right; simp only [ok, ↓reduceIte, hp]
    · left; exact hp

/-- **An expired post never relays**: once the winner's order can no longer
    be funded in time, no later step relays it. -/
theorem expired_never_relays (C : Ctx) (es : List Ev)
    (hx : phase C (run .model C init es) = .expired) (e : Ev) :
    (step .model C (run .model C init es) e).relayed = [] := by
  have inv := inv_reach C (es ++ [e])
  rw [run_snoc] at inv
  generalize hs : run .model C init es = s at *
  obtain ⟨⟨l, hl⟩, mono⟩ := window_step_facts C.P s.win (proj e)
  rw [← step_win .model C s e] at hl mono
  simp only [phase] at hx
  split at hx
  · split at hx <;> simp at hx
  · simp at hx
  · rename_i g rest hsig hrel
    split at hx
    · simp at hx
    · rename_i late
      cases hr : (step .model C s e).relayed with
      | nil => rfl
      | cons p ps =>
        exfalso
        have hp : p ∈ (step .model C s e).relayed := by rw [hr]; exact List.mem_cons_self
        obtain ⟨_, _, _, _, g', hg', _, f⟩ := inv.each p hp
        rw [hsig, hg'] at hl
        simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨hgg, _⟩ := hl
        subst hgg
        rcases step_relayed C s e p hp with h | h
        · rw [hrel] at h; simp at h
        · omega

end Nucleus.ProofCommerce.Inbox

/-! ## Examples and mutants

A 10-minute window on a post whose funding deadline is 10000, 60 s left to
relay `fund`. The poster is 77; a digest `t` commits to salt `t + 1000`, and
a referral `(r, n)` is the salt `r * 100 + n`. -/
namespace Nucleus.ProofCommerce.Inbox.Examples
open Nucleus.ProofCommerce.Inbox
open Nucleus.ProofCommerce

def C : Ctx := ⟨⟨600, 10000, 60⟩, 77, fun t => t + 1000, fun r n => r * 100 + n⟩
def A : Window.Offer := ⟨1, 30, 100, 9000⟩
def B : Window.Offer := ⟨2, 25, 200, 9000⟩
def good (t : Nat) : Sig := ⟨t, 77, t + 1000⟩

def relayed (q : Rule) (es : List Ev) : List Nat :=
  (run q C init es).relayed.map (·.1.digest)

/-- One offer: closed at 700, the buyer signs at 710, relayed. -/
def one : List Ev := [.offer A, .tick 700, .sig (good 1) 710]
theorem one_offer : relayed .model one = [1] ∧ phase C (run .model C init one) = .relayed := by
  decide

/-- Two offers: the lower, B, wins; the buyer's signature over A is refused,
    its signature over B relayed. -/
def two : List Ev := [.offer A, .offer B, .tick 700, .sig (good 1) 705, .sig (good 2) 710]
theorem two_offers_lower_wins : relayed .model two = [2] := by decide

/-- Before the close, nothing is asked and a signature is refused. -/
theorem early_signature_refused :
    relayed .model [.offer A, .sig (good 1) 650] = [] ∧
      phase C (run .model C init [.offer A, .sig (good 1) 650]) = .collecting := by decide

/-- The buyer signs at 8950: 60 s before A's 9000 is 8940, too late. -/
def late : List Ev := [.offer A, .tick 700, .sig (good 1) 8950]
theorem late_signature_expires :
    relayed .model late = [] ∧ phase C (run .model C init late) = .expired := by decide

/-- Another key signs A: refused, still awaiting. -/
def wrong : List Ev := [.offer A, .tick 700, .sig ⟨1, 78, 1001⟩ 710]
theorem wrong_signer_refused :
    relayed .model wrong = [] ∧ phase C (run .model C init wrong) = .awaiting := by decide

/-- A window closed with nothing eligible and was discarded; the signature
    over its offer is refused, the next window's winner relayed. -/
def superseded : List Ev :=
  [.offer ⟨1, 30, 100, 650⟩, .tick 700, .sig (good 1) 705, .offer ⟨5, 28, 800, 9000⟩,
    .tick 1400, .sig (good 5) 1410]
theorem superseded_window_refused : relayed .model superseded = [5] := by decide

/-- A second signature over the winner: not relayed again. -/
theorem second_signature_not_relayed :
    relayed .model (one ++ [.sig (good 1) 720]) = [1] := by decide

/-- A referral (3, 1) is the salt 3 * 100 + 1 = 301. Here every digest
    commits to salt 301, so the winning order carries that referral, and the
    relay carries it unchanged. -/
def R : Ctx := ⟨⟨600, 10000, 60⟩, 77, fun _ => 301, fun r n => r * 100 + n⟩
theorem referral_relayed :
    ((run .model R init [.offer A, .tick 700, .sig ⟨1, 77, 301⟩ 710]).relayed.map (·.1.salt))
      = [R.ref 3 1] := by decide

/-! ### Mutants: each theorem with one switch turned -/

/-- I1, against `inbox_never_signs`: the inbox relays at the close with no
    signature received. -/
theorem mutant_forge_breaks_inbox_never_signs :
    relayed { forge := true } [.offer A, .tick 700] = [1] ∧
      sigs [.offer A, .tick 700] = [] := by decide

/-- I2, against `relays_only_the_window_winner`: key 78 is relayed. -/
theorem mutant_anySigner_breaks_relays_only_the_window_winner :
    (run { anySigner := true } C init wrong).relayed.map (·.1.signer) = [78] := by decide

/-- I3, against `stale_signature_refused`: the signature over A, not the
    winner, is relayed. -/
theorem mutant_anyDigest_breaks_stale_signature_refused :
    relayed { anyDigest := true } two = [1] := by decide

/-- I4, against `one_relay_per_post`. -/
theorem mutant_many_breaks_one_relay_per_post :
    relayed { many := true } (one ++ [.sig (good 1) 720]) = [1, 1] := by decide

/-- I5, against `no_relay_after_fundBy`: relayed at 8950, 10 s before 9000. -/
theorem mutant_late_breaks_no_relay_after_fundBy :
    (run { late := true } C init late).relayed.map (·.2) = [8950] ∧ 8950 + C.P.lead > A.fundBy := by
  decide

/-- I6, against `referral_survives_relay`: the relay carries the inbox's
    salt, not the one bound to the referral. -/
theorem mutant_keepSalt_breaks_referral_survives_relay :
    ((run { keepSalt := false } R init [.offer A, .tick 700, .sig ⟨1, 77, 301⟩ 710]).relayed.map
      (·.1.salt)) = [inboxSalt] ∧ inboxSalt ≠ R.ref 3 1 := by decide

end Nucleus.ProofCommerce.Inbox.Examples

namespace Nucleus.ProofCommerce.Inbox
/-- info: 'Nucleus.ProofCommerce.Inbox.inbox_never_signs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inbox_never_signs
/-- info: 'Nucleus.ProofCommerce.Inbox.relays_only_the_window_winner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms relays_only_the_window_winner
/-- info: 'Nucleus.ProofCommerce.Inbox.one_relay_per_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_relay_per_post
/-- info: 'Nucleus.ProofCommerce.Inbox.no_relay_after_fundBy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_relay_after_fundBy
/-- info: 'Nucleus.ProofCommerce.Inbox.no_sign_request_before_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_sign_request_before_close
/-- info: 'Nucleus.ProofCommerce.Inbox.stale_signature_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stale_signature_refused
/-- info: 'Nucleus.ProofCommerce.Inbox.referral_survives_relay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms referral_survives_relay
/-- info: 'Nucleus.ProofCommerce.Inbox.expired_never_relays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms expired_never_relays
end Nucleus.ProofCommerce.Inbox
