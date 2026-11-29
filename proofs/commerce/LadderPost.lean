import Std
set_option warningAsError true

/- One ladder post: `nucleus-buyer post-tasks` with one task file and one
   journal, and the two commands that finish what it leaves,
   `task-withdraw` and `task-refund`. A model; it moves no funds.
   docs/rfcs/qed-nucleus-merge-ladder-2026-11-14.md, section 10.

   The journal is the standing bounty's (contracts/agents/src/bounty.rs,
   `Ledger::apply`), run as a one-shot: at most one post, ever. `open_` and
   `posted` are the ledger's `open` and `posted`; every guard below is a
   guard of `Ledger::apply` or of `step`, and the one guard the bounty does
   not have, `posted = 0` on an intent, is `Limits::posts = Some 1`.

   What the model keeps that a process loses on a crash is the journal and
   the chain. What it loses is `fresh`: whether this process journaled the
   intent and has not yet sent the post. A restarted process never sends a
   post for an intent it finds in the journal; it asks the board, and the
   buyer's pending nonce, and records `posted` or `abandoned`. A transient
   error while posting is treated the same way as a crash.

   The board's ID is a function of the task, and the task carries a fresh
   salt, so a new intent's ID is not on the board (`fresh` premise of
   `intent`). One nonce lane per wallet: a post transaction in flight is
   mined or dropped, never both, and nothing is sent from the buyer while it
   is in flight (`inflight`).

   A signed order carries its own funding deadline, the seller's choice
   within the post's (`desk.rs`, `Refused::LateFunding`), and the vault
   refuses to fund it after that (`NucleusVault3.sol` `fund`,
   `if (block.timestamp > o.fundBy) revert FundingExpired()`). An order that
   lapses unfunded therefore never funds, but the post it answered is still
   live on the board until its own deadline. Since 2026-11-28 a lapse
   reopens the post (`lapsed`), so a later offer for it is signed for. Until
   then a lapse closed the journal while the post stayed live: S0001's order
   lapsed at block 63,588,597, the row stopped at its post limit, and at
   23:33 UTC an offer that won its window for that post was dropped ("no row
   of this desk holds task"). `live_post_is_served` is what that broke. -/
namespace Nucleus.ProofCommerce.LadderPost

/-- What the journal has open (`bounty::Open`, with `none` for nothing). -/
inductive Open where
  | none
  | intent (id : Nat)
  | posted (id : Nat)
  | signed (id : Nat)
  deriving DecidableEq

/-- The vault's phase of the one order the desk signed for. -/
inductive Phase where
  | empty
  | funded
  | settled
  | refunded
  deriving DecidableEq

/-- Fixed by the task file and by the chain's price when the process starts. -/
structure Terms where
  /-- The post's price cap, in token units. -/
  cap : Nat
  /-- Wei the buyer must hold before posting: its own `post`, `withdraw`,
      `refund` and `claim` at the price read then (`tasks::LADDER_GAS`). -/
  gasNeed : Nat
  fundBy : Nat
  deliverBy : Nat

structure State where
  open_ : Open
  /-- `posted` lines in the journal (`Ledger::posted`). -/
  posted : Nat
  /-- This buyer's posts on the board: ID and whether withdrawn. -/
  board : List (Nat × Bool)
  /-- A post transaction sent and neither mined nor dropped. -/
  inflight : Option Nat
  /-- Lost on a crash: this process journaled the open intent and has not
      sent its post yet. -/
  fresh : Bool
  phase : Phase
  /-- What a refund booked to the buyer and no claim has paid. -/
  owed : Nat
  now : Nat
  usdc : Nat
  eth : Nat
  /-- The funding deadline of the order last signed for (its `fundBy`). -/
  orderBy : Nat
  /-- The funding deadlines of the orders that lapsed: each is past. -/
  stale : List Nat

def State.onBoard (s : State) (id : Nat) : Prop := ∃ w, (id, w) ∈ s.board

def withdrawIn (id : Nat) (board : List (Nat × Bool)) : List (Nat × Bool) :=
  board.map fun e => if e.1 = id then (e.1, true) else e

inductive Step (k : Terms) : State → State → Prop where
  /-- Journal the intent. The one-shot limit (`posted = 0`) and gap 3's
      wallet check (`Stop::Wallet`, `Stop::Gas`) are its guards. -/
  | intent (s : State) (id : Nat)
      (idle : s.open_ = .none) (first : s.posted = 0)
      (new : ¬ s.onBoard id)
      (tokens : k.cap ≤ s.usdc) (gas : k.gasNeed ≤ s.eth) :
      Step k s { s with open_ := .intent id, fresh := true }
  /-- Send the post, once, from the process that journaled the intent. -/
  | send (s : State) (id : Nat)
      (open_ : s.open_ = .intent id) (here : s.fresh = true) (quiet : s.inflight = none) :
      Step k s { s with inflight := some id, fresh := false }
  | mine (s : State) (id : Nat) (sent : s.inflight = some id) :
      Step k s { s with inflight := none, board := (id, false) :: s.board }
  | drop (s : State) (id : Nat) (sent : s.inflight = some id) :
      Step k s { s with inflight := none }
  /-- A crash, or a transient error while posting. -/
  | crash (s : State) : Step k s { s with fresh := false }
  /-- The board holds the intent's task: journal it posted. -/
  | found (s : State) (id : Nat)
      (open_ : s.open_ = .intent id) (there : (id, false) ∈ s.board) :
      Step k s { s with open_ := .posted id, posted := s.posted + 1 }
  /-- Not on the board and nothing pending from the buyer: the intent is
      dropped. Only a process that did not just journal it may decide so. -/
  | abandon (s : State) (id : Nat)
      (open_ : s.open_ = .intent id) (gone : ¬ s.onBoard id)
      (quiet : s.inflight = none) (restarted : s.fresh = false) :
      Step k s { s with open_ := .none }
  /-- `task-withdraw`, or the funding deadline with nothing signed. -/
  | withdraw (s : State) (id : Nat)
      (open_ : s.open_ = .posted id) (live : (id, false) ∈ s.board) :
      Step k s { s with open_ := .none, board := withdrawIn id s.board }
  /-- The desk signs the first passing offer (journaled before it leaves). -/
  | sign (s : State) (id by_ : Nat) (within : by_ ≤ k.fundBy) (open_ : s.open_ = .posted id) :
      Step k s { s with open_ := .signed id, phase := .empty, orderBy := by_ }
  /-- The seller's `fund`: the deposit leaves the buyer's wallet. -/
  | fund (s : State) (empty : s.phase = .empty) (inTime : s.now ≤ s.orderBy)
      (covered : k.cap ≤ s.usdc) :
      Step k s { s with phase := .funded, usdc := s.usdc - k.cap }
  | settle (s : State) (funded : s.phase = .funded) (inTime : s.now ≤ k.deliverBy) :
      Step k s { s with phase := .settled }
  /-- `task-refund`, or `post-tasks` itself: open to the buyer only after the
      delivery deadline, on a funded order. -/
  | refund (s : State) (id : Nat) (open_ : s.open_ = .signed id)
      (funded : s.phase = .funded) (late : k.deliverBy < s.now) :
      Step k s { s with phase := .refunded, owed := s.owed + k.cap }
  | claim (s : State) :
      Step k s { s with owed := 0, usdc := s.usdc + s.owed }
  | settled (s : State) (id : Nat) (open_ : s.open_ = .signed id)
      (done : s.phase = .settled) :
      Step k s { s with open_ := .none }
  | refunded (s : State) (id : Nat) (open_ : s.open_ = .signed id)
      (done : s.phase = .refunded) (paid : s.owed = 0) :
      Step k s { s with open_ := .none }
  /-- The signed order went unfunded past its own deadline: the vault will
      never fund it, and the post it answered is open again. -/
  | lapsed (s : State) (id : Nat) (open_ : s.open_ = .signed id)
      (empty : s.phase = .empty) (late : s.orderBy < s.now) :
      Step k s { s with open_ := .posted id, stale := s.orderBy :: s.stale }
  | tick (s : State) (n : Nat) : Step k s { s with now := s.now + n }
  /-- `task-withdraw` on a journal whose order has ended: nothing is open,
      the order settled or was refunded and claimed, and the post it
      answered is still live on the board. Since 2026-11-29 (S0007: its
      order was refunded undelivered at block 63,647,092 and the row stopped
      at its refund limit, leaving the post live until 3 December with
      nothing serving it). Before then `task-withdraw` withdrew only a
      journaled `posted`. -/
  | withdrawEnded (s : State) (id : Nat) (idle : s.open_ = .none)
      (live : (id, false) ∈ s.board)
      (ended : s.phase = .settled ∨ (s.phase = .refunded ∧ s.owed = 0)) :
      Step k s { s with board := withdrawIn id s.board }

/-- A fresh journal: nothing open, nothing posted, nothing in flight. -/
def initial (usdc eth now : Nat) : State :=
  { open_ := .none, posted := 0, board := [], inflight := none, fresh := false,
    phase := .empty, owed := 0, now, usdc, eth, orderBy := 0, stale := [] }

inductive Reachable (k : Terms) (start : State) : State → Prop where
  | start : Reachable k start start
  | next {s t : State} : Reachable k start s → Step k s t → Reachable k start t

/-- What holds in every reachable state. -/
structure Inv (s : State) : Prop where
  /-- Posts on the board plus a post in flight: at most one. -/
  one : s.board.length + (if s.inflight.isSome then 1 else 0) ≤ 1
  /-- A post in flight belongs to the open intent. -/
  flight : ∀ id, s.inflight = some id → s.open_ = .intent id
  /-- A process holding a fresh intent has sent nothing and sees nothing. -/
  fresh : s.fresh = true → s.inflight = none ∧ s.board = [] ∧ ∃ id, s.open_ = .intent id
  /-- Before the first `posted` line, whatever the board holds is the open
      intent's. -/
  before : s.posted = 0 → ∀ e ∈ s.board, s.open_ = .intent e.1
  /-- An intent is open only before the first post. -/
  intentFirst : ∀ id, s.open_ = .intent id → s.posted = 0
  /-- Posted and signed come after the post. -/
  after : ∀ id, (s.open_ = .posted id ∨ s.open_ = .signed id) → 1 ≤ s.posted
  /-- A journaled, unsigned post is live on the board. -/
  live : ∀ id, s.open_ = .posted id → (id, false) ∈ s.board
  /-- The journal counts at most one post. -/
  atMostOne : s.posted ≤ 1
  /-- A signed-for post is live on the board too: nothing withdraws it. -/
  slive : ∀ id, s.open_ = .signed id → (id, false) ∈ s.board
  /-- A live post no funded, settled or refunded order has answered is the
      journal's open intent, post or signed order: the desk still serves it. -/
  served : ∀ id, (id, false) ∈ s.board → s.phase = .empty →
    s.open_ = .intent id ∨ s.open_ = .posted id ∨ s.open_ = .signed id
  /-- Every lapsed order's funding deadline is past. -/
  staleLate : ∀ d ∈ s.stale, d < s.now

theorem initial_inv (usdc eth now : Nat) : Inv (initial usdc eth now) := by
  constructor <;> simp [initial]

theorem length_withdrawIn (id : Nat) (b : List (Nat × Bool)) :
    (withdrawIn id b).length = b.length := by
  simp [withdrawIn]

theorem Inv.board_le {s : State} (h : Inv s) : s.board.length ≤ 1 := by
  have := h.one
  split at this <;> omega

theorem board_one {b : List (Nat × Bool)} {a x : Nat × Bool} (h : b.length ≤ 1)
    (ha : a ∈ b) (hx : x ∈ b) : x = a := by
  cases b with
  | nil => simp at ha
  | cons y rest =>
    cases rest with
    | nil => simp at ha hx; rw [ha, hx]
    | cons z rest' => simp at h

theorem step_inv {k : Terms} {s t : State} (h : Inv s) (step : Step k s t) : Inv t := by
  cases step with
  | intent id idle first new tokens gas =>
      have board : s.board = [] := by
        cases hb : s.board with
        | nil => rfl
        | cons e rest =>
            have := h.before first e (by simp [hb])
            rw [idle] at this; cases this
      have flight : s.inflight = none := by
        cases hf : s.inflight with
        | none => rfl
        | some x => have := h.flight x hf; rw [idle] at this; cases this
      constructor
      · simp [board, flight]
      · intro x hx; simp [flight] at hx
      · intro _; exact ⟨flight, board, id, rfl⟩
      · intro _ e he; simp [board] at he
      · intro _ _; exact first
      · intro x hx; simp at hx
      · intro x hx; simp at hx
      · simp [first]
      · intro x hx; simp at hx
      · intro x hx; simp [board] at hx
      · exact h.staleLate
  | send id open_ here quiet =>
      obtain ⟨_, board, _⟩ := h.fresh here
      constructor
      · simp [board]
      · intro x hx; simp at hx; subst hx; exact open_
      · intro hf; simp at hf
      · intro hp e he; simp [board] at he
      · intro x hx; exact h.intentFirst x hx
      · intro x hx; exact h.after x hx
      · intro x hx; exact h.live x hx
      · exact h.atMostOne
      · exact h.slive
      · exact h.served
      · exact h.staleLate
  | mine id sent =>
      have one := h.one
      simp [sent] at one
      have openI := h.flight id sent
      have notFresh : s.fresh = false := by
        cases hf : s.fresh with
        | false => rfl
        | true => have := (h.fresh hf).1; rw [sent] at this; cases this
      constructor
      · simp [one]
      · intro x hx; simp at hx
      · intro hf; simp [notFresh] at hf
      · intro _ e he
        simp [one] at he
        subst he; exact openI
      · intro x hx; exact h.intentFirst x hx
      · intro x hx; exact h.after x hx
      · intro x hx; rw [openI] at hx; cases hx
      · exact h.atMostOne
      · intro x hx; rw [openI] at hx; cases hx
      · intro x hx _
        simp [one] at hx
        subst hx; exact Or.inl openI
      · exact h.staleLate
  | drop id sent =>
      have openI := h.flight id sent
      have notFresh : s.fresh = false := by
        cases hf : s.fresh with
        | false => rfl
        | true => have := (h.fresh hf).1; rw [sent] at this; cases this
      constructor
      · have := h.one; simp [sent] at this; simp [this]
      · intro x hx; simp at hx
      · intro hf; simp [notFresh] at hf
      · exact h.before
      · intro x hx; exact h.intentFirst x hx
      · intro x hx; exact h.after x hx
      · intro x hx; rw [openI] at hx; cases hx
      · exact h.atMostOne
      · exact h.slive
      · exact h.served
      · exact h.staleLate
  | crash =>
      constructor
      · exact h.one
      · exact h.flight
      · intro hf; simp at hf
      · exact h.before
      · exact h.intentFirst
      · exact h.after
      · exact h.live
      · exact h.atMostOne
      · exact h.slive
      · exact h.served
      · exact h.staleLate
  | found id open_ there =>
      have zero := h.intentFirst id open_
      have flight : s.inflight = none := by
        cases hf : s.inflight with
        | none => rfl
        | some x =>
            have one := h.one
            simp [hf] at one
            rw [one] at there; simp at there
      constructor
      · have := h.one; simp [flight] at this ⊢; exact this
      · intro x hx; simp [flight] at hx
      · intro hf
        have := (h.fresh hf).2.1
        rw [this] at there; simp at there
      · intro hp; simp at hp
      · intro x hx; simp at hx
      · intro x _; simp
      · intro x hx; simp at hx; subst hx; exact there
      · simp [zero]
      · intro x hx; simp at hx
      · intro x hx _
        have e := h.before zero _ hx
        rw [open_] at e
        cases e
        exact Or.inr (Or.inl rfl)
      · exact h.staleLate
  | abandon id open_ gone quiet restarted =>
      have zero := h.intentFirst id open_
      have board : s.board = [] := by
        cases hb : s.board with
        | nil => rfl
        | cons e rest =>
            have hi := h.before zero e (by simp [hb])
            rw [open_] at hi
            cases hi
            exact absurd ⟨e.2, by simp [hb]⟩ gone
      constructor
      · simp [board, quiet]
      · intro x hx; simp [quiet] at hx
      · intro hf; simp [restarted] at hf
      · intro _ e he; simp [board] at he
      · intro x hx; simp at hx
      · intro x hx; simp at hx
      · intro x hx; simp at hx
      · exact h.atMostOne
      · intro x hx; simp at hx
      · intro x hx; simp [board] at hx
      · exact h.staleLate
  | withdraw id open_ live =>
      have one := h.after id (Or.inl open_)
      have flight : s.inflight = none := by
        cases hf : s.inflight with
        | none => rfl
        | some x => have := h.flight x hf; rw [open_] at this; cases this
      constructor
      · have := h.one; simp [flight, length_withdrawIn] at this ⊢; exact this
      · intro x hx; simp [flight] at hx
      · intro hf
        have := h.fresh hf
        obtain ⟨_, _, y, hy⟩ := this
        rw [open_] at hy; cases hy
      · intro hp; exact absurd (show s.posted = 0 from hp) (by omega)
      · intro x hx; simp at hx
      · intro x hx; simp at hx
      · intro x hx; simp at hx
      · exact h.atMostOne
      · intro x hx; simp at hx
      · intro x hx _
        exfalso
        simp only [withdrawIn, List.mem_map] at hx
        obtain ⟨e, he, hee⟩ := hx
        have := board_one h.board_le live he
        subst this
        simp at hee
      · exact h.staleLate
  | sign id by_ within open_ =>
      have one := h.after id (Or.inl open_)
      have lv := h.live id open_
      constructor
      · exact h.one
      · intro x hx; have := h.flight x hx; rw [open_] at this; cases this
      · intro hf
        obtain ⟨_, _, y, hy⟩ := h.fresh hf
        rw [open_] at hy; cases hy
      · intro hp; exact absurd (show s.posted = 0 from hp) (by omega)
      · intro x hx; simp at hx
      · intro x _; exact one
      · intro x hx; simp at hx
      · exact h.atMostOne
      · intro x hx; simp at hx; subst hx; exact lv
      · intro x hx _
        have := board_one h.board_le lv hx
        simp at this; subst this
        exact Or.inr (Or.inr rfl)
      · exact h.staleLate
  | fund empty inTime covered =>
      exact ⟨h.one, h.flight, h.fresh, h.before, h.intentFirst, h.after, h.live, h.atMostOne,
        h.slive, fun _ _ hp => by simp at hp, h.staleLate⟩
  | settle funded inTime =>
      exact ⟨h.one, h.flight, h.fresh, h.before, h.intentFirst, h.after, h.live, h.atMostOne,
        h.slive, fun _ _ hp => by simp at hp, h.staleLate⟩
  | refund id open_ funded late =>
      exact ⟨h.one, h.flight, h.fresh, h.before, h.intentFirst, h.after, h.live, h.atMostOne,
        h.slive, fun _ _ hp => by simp at hp, h.staleLate⟩
  | claim =>
      exact ⟨h.one, h.flight, h.fresh, h.before, h.intentFirst, h.after, h.live, h.atMostOne,
        h.slive, h.served, h.staleLate⟩
  | tick n =>
      exact ⟨h.one, h.flight, h.fresh, h.before, h.intentFirst, h.after, h.live, h.atMostOne,
        h.slive, h.served, fun d hd => Nat.lt_of_lt_of_le (h.staleLate d hd) (Nat.le_add_right _ _)⟩
  | settled id open_ done =>
      have one := h.after id (Or.inr open_)
      have flight : s.inflight = none := by
        cases hf : s.inflight with
        | none => rfl
        | some x => have := h.flight x hf; rw [open_] at this; cases this
      constructor
      · exact h.one
      · intro x hx; simp [flight] at hx
      · intro hf
        obtain ⟨_, _, y, hy⟩ := h.fresh hf
        rw [open_] at hy; cases hy
      · intro hp; exact absurd (show s.posted = 0 from hp) (by omega)
      · intro x hx; simp at hx
      · intro x hx; simp at hx
      · intro x hx; simp at hx
      · exact h.atMostOne
      · intro x hx; simp at hx
      · intro x _ hp; simp [done] at hp
      · exact h.staleLate
  | refunded id open_ done paid =>
      have one := h.after id (Or.inr open_)
      have flight : s.inflight = none := by
        cases hf : s.inflight with
        | none => rfl
        | some x => have := h.flight x hf; rw [open_] at this; cases this
      constructor
      · exact h.one
      · intro x hx; simp [flight] at hx
      · intro hf
        obtain ⟨_, _, y, hy⟩ := h.fresh hf
        rw [open_] at hy; cases hy
      · intro hp; exact absurd (show s.posted = 0 from hp) (by omega)
      · intro x hx; simp at hx
      · intro x hx; simp at hx
      · intro x hx; simp at hx
      · exact h.atMostOne
      · intro x hx; simp at hx
      · intro x _ hp; simp [done] at hp
      · exact h.staleLate
  | lapsed id open_ empty late =>
      have one := h.after id (Or.inr open_)
      have lv := h.slive id open_
      have flight : s.inflight = none := by
        cases hf : s.inflight with
        | none => rfl
        | some x => have := h.flight x hf; rw [open_] at this; cases this
      constructor
      · exact h.one
      · intro x hx; simp [flight] at hx
      · intro hf
        obtain ⟨_, _, y, hy⟩ := h.fresh hf
        rw [open_] at hy; cases hy
      · intro hp; exact absurd (show s.posted = 0 from hp) (by omega)
      · intro x hx; simp at hx
      · intro x _; exact one
      · intro x hx; simp at hx; subst hx; exact lv
      · exact h.atMostOne
      · intro x hx; simp at hx
      · intro x hx _
        have := board_one h.board_le lv hx
        simp at this; subst this
        exact Or.inr (Or.inl rfl)
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with hd | hd
        · subst hd; exact late
        · exact h.staleLate d hd
  | withdrawEnded id idle live ended =>
      have flight : s.inflight = none := by
        cases hf : s.inflight with
        | none => rfl
        | some x => have := h.flight x hf; rw [idle] at this; cases this
      have notFresh : s.fresh = false := by
        cases hf : s.fresh with
        | false => rfl
        | true =>
            obtain ⟨_, _, y, hy⟩ := h.fresh hf
            rw [idle] at hy; cases hy
      have posted1 : s.posted ≠ 0 := fun hp => by
        have := h.before hp _ live
        rw [idle] at this; cases this
      constructor
      · have := h.one; simp [flight, length_withdrawIn] at this ⊢; exact this
      · intro x hx; simp [flight] at hx
      · intro hf; simp [notFresh] at hf
      · intro hp; exact absurd hp posted1
      · intro x hx; rw [idle] at hx; cases hx
      · intro x hx; rw [idle] at hx; simp at hx
      · intro x hx; rw [idle] at hx; cases hx
      · exact h.atMostOne
      · intro x hx; rw [idle] at hx; cases hx
      · intro x hx _
        exfalso
        simp only [withdrawIn, List.mem_map] at hx
        obtain ⟨e, he, hee⟩ := hx
        have := board_one h.board_le live he
        subst this
        simp at hee
      · exact h.staleLate

theorem reachable_inv {k : Terms} {usdc eth now : Nat} {s : State}
    (r : Reachable k (initial usdc eth now) s) : Inv s := by
  induction r with
  | start => exact initial_inv usdc eth now
  | next _ step ih => exact step_inv ih step

/-- **No double post.** Whatever crashes, restarts, dropped transactions
    and resumptions happen, this buyer's board never holds two posts from
    one journal. -/
theorem at_most_one_post {k : Terms} {usdc eth now : Nat} {s : State}
    (r : Reachable k (initial usdc eth now) s) : s.board.length ≤ 1 := by
  have := (reachable_inv r).one
  omega

/-- The journal counts at most one post. -/
theorem posted_at_most_once {k : Terms} {usdc eth now : Nat} {s : State}
    (r : Reachable k (initial usdc eth now) s) : s.posted ≤ 1 :=
  (reachable_inv r).atMostOne

/-- **Gap 1: an orphaned post can be withdrawn.** A journaled post nobody
    has been signed for is live on the board, so `task-withdraw` is enabled,
    after any crash. -/
theorem journaled_post_is_withdrawable {k : Terms} {usdc eth now : Nat} {s : State}
    (r : Reachable k (initial usdc eth now) s) {id : Nat} (posted : s.open_ = .posted id) :
    ∃ t, Step k s t ∧ (id, true) ∈ t.board ∧ t.open_ = .none := by
  have live := (reachable_inv r).live id posted
  refine ⟨_, Step.withdraw s id posted live, ?_, rfl⟩
  simp only [withdrawIn, List.mem_map]
  exact ⟨(id, false), live, by simp⟩

/-- **Gap 2: a funded order past its delivery deadline can be refunded**, by
    the buyer alone, and only then. -/
theorem late_funded_order_is_refundable {k : Terms} {s : State} {id : Nat}
    (open_ : s.open_ = .signed id) (funded : s.phase = .funded) (late : k.deliverBy < s.now) :
    ∃ t, Step k s t ∧ t.phase = .refunded ∧ t.owed = s.owed + k.cap :=
  ⟨_, Step.refund s id open_ funded late, rfl, rfl⟩

theorem refund_only_late_and_funded {k : Terms} {s t : State} (step : Step k s t)
    (was : s.phase ≠ .refunded) (now_ : t.phase = .refunded) :
    s.phase = .funded ∧ k.deliverBy < s.now := by
  cases step with
  | refund _ _ funded late => exact ⟨funded, late⟩
  | sign => simp at now_
  | fund => simp at now_
  | settle => simp at now_
  | _ => exact absurd now_ was

/-- **Gap 3: nothing is posted from a wallet that cannot pay.** Every intent
    was journaled with the cap in tokens and the gas need in ether. -/
theorem intent_only_when_covered {k : Terms} {s t : State} (step : Step k s t) {id : Nat}
    (before : s.open_ ≠ .intent id) (after : t.open_ = .intent id) :
    k.cap ≤ s.usdc ∧ k.gasNeed ≤ s.eth := by
  cases step with
  | intent _ _ _ _ tokens gas => exact ⟨tokens, gas⟩
  | _ => first | exact absurd after before | simp at after | (simp at after; exact absurd after before)


/-- **A live post is served.** Whatever lapses, crashes and restarts happen,
    a post on the board that no funded, settled or refunded order has
    answered is the journal's open intent, post or signed order: the desk
    signs for an offer for it, or follows the order it signed. -/
theorem live_post_is_served {k : Terms} {usdc eth now : Nat} {s : State}
    (r : Reachable k (initial usdc eth now) s) {id : Nat} (live : (id, false) ∈ s.board)
    (empty : s.phase = .empty) :
    s.open_ = .intent id ∨ s.open_ = .posted id ∨ s.open_ = .signed id :=
  (reachable_inv r).served id live empty

theorem step_mono {k : Terms} {s t : State} (step : Step k s t) :
    s.now ≤ t.now ∧ ∀ d ∈ s.stale, d ∈ t.stale := by
  cases step <;> first
    | exact ⟨Nat.le_refl _, fun _ hd => hd⟩
    | exact ⟨Nat.le_add_right _ _, fun _ hd => hd⟩
    | exact ⟨Nat.le_refl _, fun _ hd => List.mem_cons_of_mem _ hd⟩

/-- **A lapsed order never funds.** Its funding deadline is past now and at
    every later time, and the vault refuses `fund` past an order's `fundBy`
    (`NucleusVault3.sol`, `FundingExpired`). So reopening the post never
    leaves two fundable orders for it: only the order signed last can be. -/
theorem stale_unfundable {k : Terms} {usdc eth now : Nat} {s t : State}
    (r : Reachable k (initial usdc eth now) s) (later : Reachable k s t) {d : Nat}
    (hd : d ∈ s.stale) : d ∈ t.stale ∧ d < t.now := by
  have base := (reachable_inv r).staleLate d hd
  induction later with
  | start => exact ⟨hd, base⟩
  | next _ step ih =>
    obtain ⟨m, st⟩ := step_mono step
    exact ⟨st d ih.1, Nat.lt_of_lt_of_le ih.2 m⟩

/-- **A lapse reopens the post.** An order unfunded past its own deadline
    leaves the post open, and a later offer for it within the post's
    deadline is signed for. -/
theorem lapse_reopens {k : Terms} {s : State} {id : Nat} (open_ : s.open_ = .signed id)
    (empty : s.phase = .empty) (late : s.orderBy < s.now) :
    ∃ t, Step k s t ∧ t.open_ = .posted id ∧
      ∀ by_, by_ ≤ k.fundBy → ∃ u, Step k t u ∧ u.open_ = .signed id ∧ u.orderBy = by_ :=
  ⟨_, Step.lapsed s id open_ empty late, rfl,
    fun by_ within => ⟨_, Step.sign _ id by_ within rfl, rfl, rfl⟩⟩

/-- **A withdrawal never pulls a post out from under an order.** Whatever
    step takes a live post off the board, nothing was signed for it then:
    either the journal had the post open and unsigned (`withdraw`), or
    nothing was open and the order that answered it had settled, or had
    been refunded and claimed (`withdrawEnded`). A signed order, whether
    fundable inside its window or funded and awaiting delivery, is never
    left without its post. -/
theorem withdraw_ended_only_after_end {k : Terms} {usdc eth now : Nat} {s t : State}
    (r : Reachable k (initial usdc eth now) s) (step : Step k s t) {id : Nat}
    (was : (id, false) ∈ s.board) (gone : (id, true) ∈ t.board) :
    (∀ x, s.open_ ≠ .signed x) ∧
      (s.open_ = .posted id ∨
        (s.open_ = .none ∧ (s.phase = .settled ∨ (s.phase = .refunded ∧ s.owed = 0)))) := by
  have h := reachable_inv r
  have same : (id, true) ∈ s.board → False := fun hg => by
    have := board_one h.board_le was hg; simp at this
  have byWithdraw : ∀ x, (id, true) ∈ withdrawIn x s.board → x = id := by
    intro x hg
    simp only [withdrawIn, List.mem_map] at hg
    obtain ⟨e, he, hee⟩ := hg
    have := board_one h.board_le was he
    subst this
    by_cases hx : id = x
    · exact hx.symm
    · simp [hx] at hee
  cases step with
  | mine x sent =>
      exfalso
      have one := h.one
      simp [sent] at one
      rw [one] at was; simp at was
  | withdraw x open_ live =>
      have := byWithdraw x gone; subst this
      exact ⟨fun y hy => (by rw [open_] at hy; cases hy), Or.inl open_⟩
  | withdrawEnded x idle live ended =>
      have := byWithdraw x gone; subst this
      exact ⟨fun y hy => (by rw [idle] at hy; cases hy), Or.inr ⟨idle, ended⟩⟩
  | _ => exact (same gone).elim

/-- **An ended order's post is withdrawn.** With nothing open and the order
    settled, or refunded and claimed, `task-withdraw` is enabled, and after
    it no post of this journal is live. -/
theorem ended_post_is_withdrawn {k : Terms} {usdc eth now : Nat} {s : State}
    (r : Reachable k (initial usdc eth now) s) {id : Nat} (idle : s.open_ = .none)
    (live : (id, false) ∈ s.board)
    (ended : s.phase = .settled ∨ (s.phase = .refunded ∧ s.owed = 0)) :
    ∃ t, Step k s t ∧ (id, true) ∈ t.board ∧ ∀ x, (x, false) ∉ t.board := by
  have h := reachable_inv r
  refine ⟨_, Step.withdrawEnded s id idle live ended, ?_, ?_⟩
  · simp only [withdrawIn, List.mem_map]; exact ⟨(id, false), live, by simp⟩
  · intro x hx
    simp only [withdrawIn, List.mem_map] at hx
    obtain ⟨e, he, hee⟩ := hx
    have := board_one h.board_le live he
    subst this
    simp at hee

/-- **A live post nothing serves has an ended order.** The state S0007 was
    left in on 2026-11-29: nothing open and the post live. `served` says the
    phase is then not `empty`: an order answered the post, so the only step
    left for the post is `withdrawEnded` once that order has settled or been
    refunded and claimed. -/
theorem live_unserved_has_an_order {k : Terms} {usdc eth now : Nat} {s : State}
    (r : Reachable k (initial usdc eth now) s) {id : Nat} (live : (id, false) ∈ s.board)
    (idle : s.open_ = .none) : s.phase ≠ .empty := by
  intro e
  have := (reachable_inv r).served id live e
  rw [idle] at this
  rcases this with h | h | h <;> cases h

/-! ## Mutant: a lapse that closes the journal

The rule before 2026-11-28: `lapsed` took `.signed id` to `.none`. One
reachable run (post task 7, sign an order fundable until 50, wait to 60)
shows the state it leaves breaks `live_post_is_served`: the post is live,
nothing answered it, and the journal holds nothing. -/

def k₀ : Terms := ⟨40, 0, 100, 200⟩

def signedLate : State :=
  { open_ := .signed 7, posted := 1, board := [(7, false)], inflight := none, fresh := false,
    phase := .empty, owed := 0, now := 60, usdc := 40, eth := 0, orderBy := 50, stale := [] }

theorem signedLate_reachable : Reachable k₀ (initial 40 0 0) signedLate := by
  have r1 := Reachable.next (Reachable.start (k := k₀) (start := initial 40 0 0))
    (Step.intent _ 7 rfl rfl (by simp [State.onBoard, initial]) (by decide) (by decide))
  have r2 := Reachable.next r1 (Step.send _ 7 rfl rfl rfl)
  have r3 := Reachable.next r2 (Step.mine _ 7 rfl)
  have r4 := Reachable.next r3 (Step.found _ 7 rfl (by simp))
  have r5 := Reachable.next r4 (Step.sign _ 7 50 (by decide) rfl)
  have r6 := Reachable.next r5 (Step.tick _ 60)
  exact r6

theorem mutant_lapseCloses_breaks_live_post_is_served :
    signedLate.open_ = .signed 7 ∧ signedLate.phase = .empty ∧ signedLate.orderBy < signedLate.now ∧
    ¬ ((7, false) ∈ ({ signedLate with open_ := .none } : State).board →
        ({ signedLate with open_ := .none } : State).phase = .empty →
        ({ signedLate with open_ := .none } : State).open_ = .intent 7 ∨
        ({ signedLate with open_ := .none } : State).open_ = .posted 7 ∨
        ({ signedLate with open_ := .none } : State).open_ = .signed 7) := by
  refine ⟨rfl, rfl, by decide, fun h => ?_⟩
  have := h (by simp [signedLate]) rfl
  simp at this


/-! ## Mutant: a withdrawal guarded by liveness alone

A `task-withdraw` that asked only that the post be live would withdraw it
from under a signed order still inside its funding window: from the
reachable state below (task 7 signed at an order fundable until 50, now 40)
it takes `(7, false)` off the board while `.signed 7` is open, which
`withdraw_ended_only_after_end` excludes. -/

def signedOpen : State :=
  { open_ := .signed 7, posted := 1, board := [(7, false)], inflight := none, fresh := false,
    phase := .empty, owed := 0, now := 40, usdc := 40, eth := 0, orderBy := 50, stale := [] }

theorem signedOpen_reachable : Reachable k₀ (initial 40 0 0) signedOpen := by
  have r1 := Reachable.next (Reachable.start (k := k₀) (start := initial 40 0 0))
    (Step.intent _ 7 rfl rfl (by simp [State.onBoard, initial]) (by decide) (by decide))
  have r2 := Reachable.next r1 (Step.send _ 7 rfl rfl rfl)
  have r3 := Reachable.next r2 (Step.mine _ 7 rfl)
  have r4 := Reachable.next r3 (Step.found _ 7 rfl (by simp))
  have r5 := Reachable.next r4 (Step.sign _ 7 50 (by decide) rfl)
  exact Reachable.next r5 (Step.tick _ 40)

theorem mutant_withdrawAny_breaks_withdraw_ended_only_after_end :
    (7, false) ∈ signedOpen.board ∧ signedOpen.phase = .empty ∧
      signedOpen.now ≤ signedOpen.orderBy ∧
      (7, true) ∈ ({ signedOpen with board := withdrawIn 7 signedOpen.board } : State).board ∧
      ¬ (∀ x, signedOpen.open_ ≠ .signed x) :=
  ⟨by simp [signedOpen], rfl, by decide, by simp [signedOpen, withdrawIn], fun h => h 7 rfl⟩

end Nucleus.ProofCommerce.LadderPost

namespace Nucleus.ProofCommerce.LadderPost
/-- info: 'Nucleus.ProofCommerce.LadderPost.at_most_one_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms at_most_one_post
/-- info: 'Nucleus.ProofCommerce.LadderPost.posted_at_most_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms posted_at_most_once
/-- info: 'Nucleus.ProofCommerce.LadderPost.journaled_post_is_withdrawable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms journaled_post_is_withdrawable
/-- info: 'Nucleus.ProofCommerce.LadderPost.late_funded_order_is_refundable' does not depend on any axioms -/
#guard_msgs in #print axioms late_funded_order_is_refundable
/-- info: 'Nucleus.ProofCommerce.LadderPost.refund_only_late_and_funded' depends on axioms: [propext] -/
#guard_msgs in #print axioms refund_only_late_and_funded
/-- info: 'Nucleus.ProofCommerce.LadderPost.intent_only_when_covered' depends on axioms: [propext] -/
#guard_msgs in #print axioms intent_only_when_covered
end Nucleus.ProofCommerce.LadderPost

namespace Nucleus.ProofCommerce.LadderPost
/-- info: 'Nucleus.ProofCommerce.LadderPost.live_post_is_served' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms live_post_is_served
/-- info: 'Nucleus.ProofCommerce.LadderPost.stale_unfundable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stale_unfundable
/-- info: 'Nucleus.ProofCommerce.LadderPost.lapse_reopens' does not depend on any axioms -/
#guard_msgs in #print axioms lapse_reopens
/-- info: 'Nucleus.ProofCommerce.LadderPost.mutant_lapseCloses_breaks_live_post_is_served' depends on axioms: [propext] -/
#guard_msgs in #print axioms mutant_lapseCloses_breaks_live_post_is_served
end Nucleus.ProofCommerce.LadderPost

namespace Nucleus.ProofCommerce.LadderPost
/-- info: 'Nucleus.ProofCommerce.LadderPost.withdraw_ended_only_after_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_ended_only_after_end
/-- info: 'Nucleus.ProofCommerce.LadderPost.ended_post_is_withdrawn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ended_post_is_withdrawn
/-- info: 'Nucleus.ProofCommerce.LadderPost.live_unserved_has_an_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms live_unserved_has_an_order
/-- info: 'Nucleus.ProofCommerce.LadderPost.mutant_withdrawAny_breaks_withdraw_ended_only_after_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms mutant_withdrawAny_breaks_withdraw_ended_only_after_end
end Nucleus.ProofCommerce.LadderPost
