import Std
set_option warningAsError true

/- Price discovery on /market: what the site derives from the chain's posts
   and orders, so a buyer can see what proofs have cleared at and a seller
   where the margin is. Display arithmetic only; it moves nothing.

   * an order's margin is the post's cap minus the order's amount, never
     below zero (`margin`), and in basis points of the cap, rounded down
     (`marginBps`);
   * a list's median is its lower median: the element at index `(n - 1) / 2`
     of the sorted list, so it is always one of the prices actually paid and
     never a fraction of a unit (`median`);
   * a settlement is an order in phase `settled` or `claimed`; a funded order
     is shown with its margin but is not a settlement and enters no
     settlement aggregate (`settledOnly`).

   What the chain does not carry is not here: the offers a window refused
   are in the buyer's desk journal, not on chain, so nothing on the page
   counts competing offers.

   Core Lean only. No `sorry`, no `native_decide`, no `axiom`. -/
namespace Nucleus.ProofCommerce.Prices

def margin (cap amount : Nat) : Nat := cap - amount

def marginBps (cap amount : Nat) : Nat :=
  if cap = 0 then 0 else margin cap amount * 10000 / cap

/-- Insertion sort, ascending. -/
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (sort xs)

/-- The lower median; none for an empty list. -/
def median (xs : List Nat) : Option Nat :=
  (sort xs)[(xs.length - 1) / 2]?

inductive Phase where
  | funded
  | settled
  | claimed
  | refunded
  deriving DecidableEq, Repr

structure Order where
  cap : Nat
  amount : Nat
  phase : Phase
  deriving DecidableEq, Repr

def Order.settles (o : Order) : Bool := o.phase == .settled || o.phase == .claimed

def settledOnly (os : List Order) : List Order := os.filter Order.settles

theorem insert_length (x : Nat) (ys : List Nat) : (insert x ys).length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [insert]; split <;> simp [ih]

theorem sort_length (xs : List Nat) : (sort xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sort, insert_length, ih]

theorem insert_mem (x : Nat) (ys : List Nat) (z : Nat) : z ∈ insert x ys ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp [insert]
  | cons y ys ih =>
    simp only [insert]
    split <;> simp [ih, or_left_comm]

theorem sort_mem (xs : List Nat) (z : Nat) : z ∈ sort xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sort]
  | cons x xs ih => simp [sort, insert_mem, ih]

/-- **The median is a price actually paid.** -/
theorem median_mem (xs : List Nat) (m : Nat) (h : median xs = some m) : m ∈ xs := by
  unfold median at h
  rw [← sort_mem]
  exact List.mem_of_getElem? h

/-- **A non-empty list has a median.** -/
theorem median_some (xs : List Nat) (h : xs ≠ []) : (median xs).isSome := by
  unfold median
  have hl : 0 < xs.length := List.length_pos_iff.mpr h
  have : (xs.length - 1) / 2 < (sort xs).length := by rw [sort_length]; omega
  simp [this]

/-- **The margin never exceeds the cap**, and is zero at or over it. -/
theorem margin_le_cap (cap amount : Nat) : margin cap amount ≤ cap := by
  unfold margin; omega

theorem margin_zero_at_cap (cap amount : Nat) (h : cap ≤ amount) : margin cap amount = 0 := by
  unfold margin; omega

/-- **Basis points stay within 0..10000.** -/
theorem marginBps_le (cap amount : Nat) : marginBps cap amount ≤ 10000 := by
  unfold marginBps
  split
  · omega
  · have h := margin_le_cap cap amount
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)

/-- **A funded order is not a settlement.** -/
theorem funded_not_settled (cap amount : Nat) :
    settledOnly [⟨cap, amount, .funded⟩] = [] := by
  simp [settledOnly, Order.settles]

end Nucleus.ProofCommerce.Prices

namespace Nucleus.ProofCommerce.Prices.Examples
open Nucleus.ProofCommerce.Prices

/-- S0006 on 2026-11-29: a 40 USDC cap, funded at 39.99 USDC (6 decimals). -/
theorem s0006_margin : margin 40000000 39990000 = 10000 := by decide
theorem s0006_bps : marginBps 40000000 39990000 = 2 := by decide
theorem s0006_not_settled : settledOnly [⟨40000000, 39990000, .funded⟩] = [] := by decide

/-- Round 1's four settlements at their 25 USDC cap: margin 0. -/
theorem round1_margin : marginBps 25000000 25000000 = 0 := by decide

/-- Lower median: of 1, 1, 25, 25 it is 1; of three it is the middle. -/
theorem median_even : median [25, 1, 25, 1] = some 1 := by decide
theorem median_odd : median [30, 10, 20] = some 20 := by decide
theorem median_one : median [7] = some 7 := by decide
theorem median_empty : median [] = none := by decide

/-- Over the cap (not possible on the vault, which admits at most the cap):
    margin 0, not an underflow. -/
theorem over_cap : margin 10 12 = 0 ∧ marginBps 10 12 = 0 := by decide

/-- A zero cap: 0 basis points, not a division by zero. -/
theorem zero_cap : marginBps 0 0 = 0 := by decide

/-- Settled and claimed count; funded and refunded do not. -/
theorem settled_filter :
    (settledOnly [⟨1, 1, .claimed⟩, ⟨2, 2, .funded⟩, ⟨3, 3, .settled⟩, ⟨4, 4, .refunded⟩]).map
      (·.cap) = [1, 3] := by decide

end Nucleus.ProofCommerce.Prices.Examples

namespace Nucleus.ProofCommerce.Prices
/-- info: 'Nucleus.ProofCommerce.Prices.median_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms median_mem
end Nucleus.ProofCommerce.Prices
