import Market
set_option warningAsError true

/- Who, in the market index, is not us. A model of
   `contracts/site/src/market/parties.rs` and of the resume rule of
   `market::scan`; it moves no funds and reads nothing.
   docs/rfcs/qed-market-parties-2026-11-29.md.

   Two questions, asked of the unfiltered index:

   * Is a resumed index the index a scan from the deploy blocks would make?
     `scan` keeps the events of every block up to its cursor and the cursor
     block's hash. It resumes only when the chain still holds that hash at
     the cursor; otherwise it scans from the deploy blocks. A block hash
     commits to every block before it (each header names its parent's hash),
     so an unchanged hash at the cursor means an unchanged prefix. Here that
     commitment is the hypothesis `Commits`; everything else is proved.

   * Who posted, bought and sold, and which of them are not on our roster?
     The roster has three lists: the wallets the site publishes (the bounty
     buyer, the relayer, the ladder buyer), the authors' wallets, and the
     addresses of our own agents' keys (every `*.address` file the owner's
     directory holds). An address is `outside` exactly when it is on none of
     them. On 2026-11-28 the question was answered from the authors' list
     alone, and an unlisted seller could not be told from one of our agent
     keys; `mutant_authorsOnly` is that rule.

   Core Lean only. No `sorry`, no `native_decide`, no `axiom`: the worked
   examples are closed by `decide`. -/
namespace Nucleus.ProofCommerce.Parties
open Nucleus.ProofCommerce.Market

/-! ## Resuming is rescanning -/

/-- Replaying a list of events in two parts is replaying it whole. -/
theorem replay_append (m : Market) (es₁ es₂ : List Event) :
    replay m (es₁ ++ es₂) = replay (replay m es₁) es₂ := by
  simp [replay, List.foldl_append]

/-- One block as the scan reads it: its hash and the index's events in it. -/
structure Block where
  hash : Nat
  events : List Event
  deriving Repr

/-- The chain from the deploy blocks to the head, in order. -/
abbrev Chain := List Block

def eventsOf (bs : List Block) : List Event := bs.flatMap (·.events)

/-- What an index keeps: how many blocks it has read, the hash of the last
    one, and the market those blocks' events make. -/
structure Index where
  read : Nat
  hash : Nat
  market : Market

def hashAt (c : Chain) (n : Nat) : Option Nat := (c[n]?).map (·.hash)

/-- `scan` from the deploy blocks. -/
def full (c : Chain) : Index :=
  ⟨c.length, ((c.getLast?).map (·.hash)).getD 0, replay empty (eventsOf c)⟩

/-- The rule switch: the model checks the cursor block's hash; the mutant
    resumes whenever the cursor is not ahead of the head. -/
structure Rule where
  checkHash : Bool := true

def Rule.model : Rule := {}

/-- `scan c prev`: resume `prev` when its cursor block is still on `c` with
    the hash it recorded, else scan from the deploy blocks. -/
def scanWith (r : Rule) (c : Chain) (prev : Index) : Index :=
  if 0 < prev.read ∧ prev.read ≤ c.length ∧
      (!r.checkHash || hashAt c (prev.read - 1) == some prev.hash) then
    ⟨c.length, ((c.getLast?).map (·.hash)).getD 0,
      replay prev.market (eventsOf (c.drop prev.read))⟩
  else full c

def scan : Chain → Index → Index := scanWith .model

/-- The chain's commitment, assumed: a block hash at height `n` fixes every
    block up to it. -/
def Commits (c₀ c : Chain) : Prop :=
  ∀ n, n < c₀.length → hashAt c n = hashAt c₀ n → c.take (n + 1) = c₀.take (n + 1)

theorem hashAt_last (c : Chain) (h : 0 < c.length) :
    hashAt c (c.length - 1) = some (((c.getLast?).map (·.hash)).getD 0) := by
  simp [hashAt, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : c.length - 1 < c.length)]

/-- **Resuming is rescanning.** An index scanned from the deploy blocks on
    one chain, resumed on a later chain, is the index a scan from the deploy
    blocks makes on the later chain, whatever happened between, provided
    the chain's hashes commit to their prefixes. -/
theorem resume_sound (c₀ c : Chain) (hc : Commits c₀ c) :
    scan c (full c₀) = full c := by
  unfold scan scanWith full Rule.model
  simp only
  split
  · rename_i h
    obtain ⟨pos, le, hh⟩ := h
    have hh' : hashAt c (c₀.length - 1) = hashAt c₀ (c₀.length - 1) := by
      rw [hashAt_last c₀ pos]; simpa using hh
    have pre := hc (c₀.length - 1) (by omega) hh'
    have e1 : c₀.length - 1 + 1 = c₀.length := by omega
    rw [e1, List.take_length] at pre
    have split_ : c = c₀ ++ c.drop c₀.length := by
      calc c = c.take c₀.length ++ c.drop c₀.length := (List.take_append_drop _ _).symm
        _ = c₀ ++ c.drop c₀.length := by rw [pre]
    have : eventsOf c = eventsOf c₀ ++ eventsOf (c.drop c₀.length) := by
      conv => lhs; rw [split_]
      simp [eventsOf, List.flatMap_append]
    simp [this, replay_append]
  · rfl

/-- And a resume onto a chain that only grew is always admitted. -/
theorem resume_on_growth (c₀ rest : List Block) :
    scan (c₀ ++ rest) (full c₀) = full (c₀ ++ rest) := by
  apply resume_sound
  intro n hn _
  simp [List.take_append_of_le_length (by omega : n + 1 ≤ c₀.length)]

/-! ## Who is not us -/

/-- An address's class. -/
inductive Role where
  /-- One the site publishes: the bounty buyer, the relayer, the ladder buyer. -/
  | published
  /-- One of the authors' wallets. -/
  | author
  /-- The address of one of our agents' keys. -/
  | agent
  | outside
  deriving DecidableEq, Repr

structure Roster where
  published : List Nat
  authors : List Nat
  agents : List Nat
  deriving Repr

def Roster.listed (r : Roster) (a : Nat) : Bool :=
  r.published.contains a || r.authors.contains a || r.agents.contains a

/-- The classification rule, as a switch: the model reads all three lists;
    the mutant reads the published and the authors' lists only, as the
    2026-11-28 check did. -/
structure Classify where
  agents : Bool := true

def Classify.model : Classify := {}
def mutant_authorsOnly : Classify := { agents := false }

def classifyWith (k : Classify) (r : Roster) (a : Nat) : Role :=
  if r.published.contains a then .published
  else if r.authors.contains a then .author
  else if k.agents && r.agents.contains a then .agent
  else .outside

def classify : Roster → Nat → Role := classifyWith .model

/-- **Outside means unlisted.** An address is classed outside exactly when it
    is on none of the roster's lists. -/
theorem outside_iff_unlisted (r : Roster) (a : Nat) :
    classify r a = .outside ↔ r.listed a = false := by
  unfold classify classifyWith Classify.model Roster.listed
  cases r.published.contains a <;> cases r.authors.contains a <;>
    cases r.agents.contains a <;> simp

/-- Exclusive: an address has one class. (Total: `classify` is a function.) -/
theorem exclusive (r : Roster) (a : Nat) (ρ₁ ρ₂ : Role)
    (h₁ : classify r a = ρ₁) (h₂ : classify r a = ρ₂) : ρ₁ = ρ₂ := h₁ ▸ h₂

/-- A class other than `outside` is backed by its list. -/
theorem role_backed (r : Roster) (a : Nat) :
    (classify r a = .published → r.published.contains a = true) ∧
    (classify r a = .author → r.authors.contains a = true) ∧
    (classify r a = .agent → r.agents.contains a = true) := by
  unfold classify classifyWith Classify.model
  cases r.published.contains a <;> cases r.authors.contains a <;>
    cases r.agents.contains a <;> simp

/-- What the index says about parties: who posted, and who bought and sold
    in each funded order. -/
inductive Seen where
  | posted (poster : Nat)
  | funded (buyer seller : Nat)
  deriving DecidableEq, Repr

def posters : List Seen → List Nat
  | [] => []
  | .posted p :: es => p :: posters es
  | .funded _ _ :: es => posters es

def buyers : List Seen → List Nat
  | [] => []
  | .posted _ :: es => buyers es
  | .funded b _ :: es => b :: buyers es

def sellers : List Seen → List Nat
  | [] => []
  | .posted _ :: es => sellers es
  | .funded _ s :: es => s :: sellers es

/-- The parties classed outside, each list without repeats, in first-seen order. -/
structure Outsiders where
  posters : List Nat
  buyers : List Nat
  sellers : List Nat
  deriving DecidableEq, Repr

def outsideOf (k : Classify) (r : Roster) (l : List Nat) : List Nat :=
  (l.filter (fun a => classifyWith k r a == .outside)).eraseDups

def outsidersWith (k : Classify) (r : Roster) (es : List Seen) : Outsiders :=
  ⟨outsideOf k r (posters es), outsideOf k r (buyers es), outsideOf k r (sellers es)⟩

def outsiders : Roster → List Seen → Outsiders := outsidersWith .model

theorem mem_outsideOf (r : Roster) (l : List Nat) (a : Nat) :
    a ∈ outsideOf .model r l ↔ a ∈ l ∧ r.listed a = false := by
  unfold outsideOf
  rw [List.mem_eraseDups, List.mem_filter]
  have := outside_iff_unlisted r a
  unfold classify at this
  simp [this]

/-- **Sound and complete.** A seller is reported outside exactly when some
    funded order names it and it is on no list; the same for buyers and
    posters. -/
theorem outsiders_exact (r : Roster) (es : List Seen) (a : Nat) :
    (a ∈ (outsiders r es).posters ↔ a ∈ posters es ∧ r.listed a = false) ∧
    (a ∈ (outsiders r es).buyers ↔ a ∈ buyers es ∧ r.listed a = false) ∧
    (a ∈ (outsiders r es).sellers ↔ a ∈ sellers es ∧ r.listed a = false) :=
  ⟨mem_outsideOf r _ a, mem_outsideOf r _ a, mem_outsideOf r _ a⟩

/-! ## Worked examples

The shape of the chain on 2026-11-29, with synthetic addresses: published
1 (bounty buyer), 2 (relayer), 3 (ladder buyer); authors 10 and 11; agent
key 20; sellers 30 and 31 on no list. -/

def roster : Roster := ⟨[1, 2, 3], [10, 11], [20]⟩

def seen : List Seen :=
  [.posted 1, .posted 1, .posted 10, .posted 3,
   .funded 10 11, .funded 1 30, .funded 1 20, .funded 1 20, .funded 3 31]

/-- No poster and no buyer is outside; two sellers are. -/
theorem example_outsiders : outsiders roster seen = ⟨[], [], [30, 31]⟩ := by decide

/-- The agent key 20 is ours; under the authors-only rule it is outside. -/
theorem example_agent : classify roster 20 = .agent := by decide

theorem mutant_authorsOnly_marks_an_agent_outside :
    outsidersWith mutant_authorsOnly roster seen = ⟨[], [], [30, 20, 31]⟩ ∧
    outsidersWith mutant_authorsOnly roster seen ≠ outsiders roster seen := by decide

/-! A reorg: the index read blocks 0 and 1; block 1 was replaced by 1′ (another
hash, another post) before block 2 came. -/

def pA : Post := ⟨100, 0, 0, 0, 0, 1, 0⟩
def pB : Post := ⟨101, 0, 0, 0, 0, 1, 1⟩
def pB' : Post := ⟨102, 0, 0, 0, 0, 1, 1⟩
def pC : Post := ⟨103, 0, 0, 0, 0, 1, 2⟩

def before : Chain := [⟨7, [.posted pA]⟩, ⟨8, [.posted pB]⟩]
def after : Chain := [⟨7, [.posted pA]⟩, ⟨9, [.posted pB']⟩, ⟨10, [.posted pC]⟩]

/-- The model notices the hash and rescans: the index holds 1′'s post, not 1's. -/
theorem example_reorg :
    (scan after (full before)).market.posts = [pA, pB', pC] ∧
    (scan after (full before)).market.posts = (full after).market.posts := by decide

/-- Mutant: a resume without the hash check keeps the replaced block's post
    and misses its replacement. -/
theorem mutant_noHashCheck_keeps_a_replaced_block :
    (scanWith { checkHash := false } after (full before)).market.posts = [pA, pB, pC] ∧
    (scanWith { checkHash := false } after (full before)).market.posts
      ≠ (full after).market.posts := by decide

/-- The reorg chain meets `resume_sound`'s hypothesis, so the mutant above is
    a counterexample to `resume_sound` itself, not to a weaker statement. -/
theorem reorg_commits : Commits before after := by
  intro n hn h
  match n, hn with
  | 0, _ => rfl
  | 1, _ => simp [hashAt, before, after] at h

/-- Growth only: resumed and rescanned agree. -/
theorem example_growth :
    (scan (before ++ [⟨11, [.posted pC]⟩]) (full before)).market.posts = [pA, pB, pC] := by decide

end Nucleus.ProofCommerce.Parties
