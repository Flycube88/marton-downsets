import Marton.Imports

/-!
# The binary cube and its quotients
Notation from §§1, 3 and 4 of Liu, *The sharp coset covering exponent for binary downsets*.
The ambient space is allowed to have dimension zero.
-/

noncomputable section
open Finset
namespace Marton

abbrev Bit := ZMod 2
abbrev F2 (n : ℕ) := Fin n → Bit
abbrev Family (n : ℕ) := Finset (F2 n)
abbrev Coords (n : ℕ) := Finset (Fin n)
variable {n : ℕ}

/-- Sumset in the elementary abelian 2-group (§1). -/
def sumset (A : Family n) : Family n := image₂ (· + ·) A A

/-- Clear a specified coordinate. -/
def clearBit (x : F2 n) (i : Fin n) : F2 n := Function.update x i 0

/-- §1. A single deletion is required, for each word and each occupied position. -/
def IsDownset (A : Family n) : Prop :=
  ∀ x ∈ A, ∀ i, x i = 1 → clearBit x i ∈ A

/-- §3. Move the one at j to an earlier, empty i. -/
def shiftBit (x : F2 n) (i j : Fin n) : F2 n := Function.update (clearBit x j) i 1

def IsShiftMinimalDownset (A : Family n) : Prop :=
  IsDownset A ∧ ∀ x ∈ A, ∀ i j, i < j → x i = 0 → x j = 1 → shiftBit x i j ∈ A

/-- §4. Coordinate subspace E_J. -/
def E (J : Coords n) : AddSubgroup (F2 n) where
  carrier := {x | ∀ i ∉ J, x i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro x y hx hy i hi
    exact (congrArg₂ (· + ·) (hx i hi) (hy i hi)).trans (zero_add _)
  neg_mem' := by
    intro x hx i hi
    exact (congrArg Neg.neg (hx i hi)).trans neg_zero

/-- Pad a coordinate projection with zeroes in the complementary positions. -/
def mask (J : Coords n) (x : F2 n) : F2 n := fun i => if i ∈ J then x i else 0

def traceOn (A : Family n) (J : Coords n) : Family n := A.image (mask J)

open scoped Classical in
def sectionOn (A : Family n) (J : Coords n) : Family n := A.filter (· ∈ E J)

open scoped Classical in
/-- §1. The cardinality of the image of the actual quotient map. -/
def projCount (A : Family n) (H : AddSubgroup (F2 n)) : ℕ :=
  (A.image (QuotientAddGroup.mk' H)).card

/-- §1. The minimum is taken over all additive subgroups. For nonempty A, the
trivial subgroup is feasible and the infimum is attained. -/
def coverNumber (A : Family n) : ℕ :=
  sInf {c : ℕ | ∃ H : AddSubgroup (F2 n), Nat.card H ≤ A.card ∧ projCount A H = c}

def doubling (A : Family n) : ℝ := ((sumset A).card : ℝ) / A.card

/-- All logarithms in the paper are in bits. -/
abbrev lg (x : ℝ) := Real.logb 2 x

def weight (x : F2 n) : ℕ := (univ.filter (fun i => x i ≠ 0)).card

def ball (n r : ℕ) : Family n := univ.filter (fun x => weight x ≤ r)

def volume (n r : ℕ) : ℕ := ∑ j ∈ range (r+1), n.choose j

def initial (n k : ℕ) : Coords n := univ.filter (fun i => i.val < k)

/-- Formula (3.4), with a fixed head block of length n and tail of length m. -/
def twoBalls (n m s r : ℕ) : Family (n + m) :=
  sectionOn (ball (n+m) s) (initial (n+m) n) ∪ ball (n+m) r

end Marton
