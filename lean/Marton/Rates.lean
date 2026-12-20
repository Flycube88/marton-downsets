import Marton.Targets
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Products, rates, and the sharpness goals
Sections 1–4. Dimensions are specified by the exact order 2^k of an additive
subgroup of the binary cube. All rate statements use nonempty sets.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Marton
variable {n : ℕ}

/-- Products of j copies, ordered by block and then coordinate. -/
def tensor (A : Family n) (j : ℕ) : Family (j*n) :=
  univ.filter fun x => ∀ a : Fin j, (fun b : Fin n => x (finProdFinEquiv (a,b))) ∈ A

def fiber (A : Family n) (H : AddSubgroup (F2 n)) (x : F2 n) : Family n :=
  A.filter fun y => y - x ∈ H

/-- §2, logarithm of the largest affine section in a fixed direction. -/
def maxSectionLog (A : Family n) (H : AddSubgroup (F2 n)) : ℝ :=
  lg (↑(univ.sup (fun x => (fiber A H x).card)) : ℝ)

def bProfile (A : Family n) (k : ℕ) : ℝ :=
  sSup {v | ∃ H : AddSubgroup (F2 n), Nat.card H = 2^k ∧ maxSectionLog A H = v}

def qProfile (A : Family n) (k : ℕ) : ℝ :=
  sInf {v | ∃ H : AddSubgroup (F2 n), Nat.card H = 2^k ∧ lg (projCount A H) = v}

/-- Upper and lower polygonal envelopes via affine supporting lines. -/
def concMajorant (n : ℕ) (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  sInf {v | ∃ u a : ℝ, v = u + a*t ∧ ∀ k : ℕ, k ≤ n → b k ≤ u + a*k}

def convMinorant (n : ℕ) (q : ℕ → ℝ) (t : ℝ) : ℝ :=
  sSup {v | ∃ u a : ℝ, v = u + a*t ∧ ∀ k : ℕ, k ≤ n → u + a*k ≤ q k}

def peakCost (A : Family n) : ℝ :=
  sInf {v | ∃ k : ℕ, k ≤ n ∧ v = max (lg A.card) (k : ℝ) - bProfile A k}

def slopeCost (A : Family n) (a : ℝ) : ℝ :=
  sInf {v | ∃ k : ℕ, k ≤ n ∧ v = (1-a)*lg A.card + a*k - bProfile A k}

def denseCost (A : Family n) : ℝ := sSup (slopeCost A '' Set.Icc 0 1)

/-- R is defined by the convex profile. The convergence in Theorem 2.1 is a
separate assertion, not a property assumed in this definition. -/
def tensorRate (A : Family n) : ℝ := convMinorant n (qProfile A) (lg A.card)

def HullLimits : Prop :=
  ∀ {n : ℕ} (A : Family n), A.Nonempty →
    let t := lg A.card
    let L := lg (doubling A)
    let k := Nat.log 2 A.card
    let g := concMajorant n (bProfile A)
    let e := fun i => t + L - bProfile A i - qProfile A i
    Tendsto (fun j : ℕ => peakCost (tensor A j) / j) atTop (𝓝 (denseCost A)) ∧
    denseCost A = t - g t ∧
    Tendsto (fun j : ℕ => lg (coverNumber (tensor A j)) / j) atTop (𝓝 (tensorRate A)) ∧
    denseCost A ≤ tensorRate A ∧ tensorRate A ≤ L + denseCost A ∧
    (∀ i ≤ n, 0 ≤ e i ∧ e i ≤ L) ∧
    lg (coverNumber A) = L + denseCost A + g t - bProfile A k - e k

/-- Lemma 3.1, including the last assertion via all quotient classes. -/
def BallSurjectivity : Prop :=
  ∀ {n r : ℕ} (A : Family n), 1 ≤ r → r ≤ n → ball n r ⊆ A →
    let D := (n : ℝ) - lg A.card
    (∀ k ≤ n, n - k ≤ r → qProfile A k = (n : ℝ) - k) ∧
    (1 - D/r)*D ≤ tensorRate A ∧ tensorRate A ≤ D ∧
    (⌈D⌉₊ ≤ r → coverNumber A = 2^⌈D⌉₊) ∧
    ∀ H : AddSubgroup (F2 n), lg (projCount A H) + D ≤ r →
      ∀ x : F2 n, ∃ a ∈ A, x - a ∈ H

def headSize (m : ℕ) : ℕ := 16*m^6
def smallRadius (m : ℕ) : ℕ := m^2 * Nat.clog 2 m

/-- Exact, division-free threshold in the definition of s in Theorem 3.2. -/
def largeRadius (m : ℕ) : ℕ :=
  let n := headSize m
  ((range (n+1)).filter (fun j => m * volume n j ≤ (m-1)*2^(n-m))).sup id

def exampleFamily (m : ℕ) : Family (headSize m + m) :=
  twoBalls (headSize m) m (largeRadius m) (smallRadius m)

/-- Theorem 3.2, (3.3) and both limiting constants. -/
def TwoBallRates : Prop :=
  let A := exampleFamily
  (∀ᶠ m : ℕ in atTop, IsShiftMinimalDownset (A m) ∧
      (A m).Nonempty ∧ coverNumber (A m) = 2^(2*m+1)) ∧
  Tendsto (fun m : ℕ => doubling (A m) / 2^m) atTop (𝓝 2) ∧
  Tendsto (fun m : ℕ => tensorRate (A m) - 2*m) atTop (𝓝 0) ∧
  Tendsto (fun m : ℕ => (coverNumber (A m) : ℝ) / doubling (A m)^2) atTop (𝓝 (1/2)) ∧
  Tendsto (fun m : ℕ => (2 : ℝ) ^ tensorRate (A m) / doubling (A m)^2) atTop (𝓝 (1/4)) ∧
  (∀ c : ℝ, 0 < c → ∀ᶠ m : ℕ in atTop,
    ∀ H : AddSubgroup (F2 (headSize m + m)), (projCount (A m) H : ℝ) ≤ doubling (A m) ^ c →
      ∀ x, ∃ a ∈ A m, x - a ∈ H) ∧
  Tendsto (fun m : ℕ => (2 : ℝ)^(headSize m + m) / (A m).card / doubling (A m)^2)
    atTop (𝓝 (1/4))

/-- Theorem 4.4, the finite estimates and the unrounded rates. -/
def DownsetProjection : Prop :=
  ∀ {n : ℕ} (A : Family n) (ha : A.Nonempty), IsDownset A →
    let p := Law.uniform A ha
    let k := Nat.log 2 A.card
    let t := lg A.card
    let L := lg (doubling A)
    let θ := t - k
    let ρ := maskAvg p.bitH (fun I => max ((I.card : ℝ) - k) 0)
    (∃ J : Coords n, J.card = k ∧ t - p.dist - ρ ≤ lg (sectionOn A J).card ∧
      lg (projCount A (E J)) ≤ L + p.dist + ρ) ∧
    ρ ≤ (θ + Real.sqrt (θ^2 + 2 * p.dist))/2 ∧ denseCost A ≤ p.dist ∧
    tensorRate A ≤ L + p.dist

abbrev ClassOfFamilies := ∀ n : ℕ, Family n → Prop

/-- Equation (1.1). The two quantified clauses in the middle give both
sides of the limsup over all dimensions as the doubling constant goes to infinity. -/
def OptimalExponents (C : ClassOfFamilies) : Prop :=
  sInf {c : ℝ | ∀ (n : ℕ) (A : Family n), A.Nonempty → C n A →
    (coverNumber A : ℝ) ≤ 2 * doubling A ^ c} = 2 ∧
  (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 < M ∧ ∀ (n : ℕ) (A : Family n), A.Nonempty → C n A →
    M ≤ doubling A → lg (coverNumber A) / lg (doubling A) ≤ 2 + ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∃ (n : ℕ) (A : Family n), A.Nonempty ∧ C n A ∧
    1 < doubling A ∧ M ≤ doubling A ∧ 2 - ε ≤ lg (coverNumber A) / lg (doubling A)) ∧
  sSup {v : ℝ | ∃ (n : ℕ) (A : Family n), A.Nonempty ∧ C n A ∧
    1 < doubling A ∧ v = tensorRate A / lg (doubling A)} = 2

def Sharpness : Prop :=
  OptimalExponents (fun _ => IsDownset) ∧ OptimalExponents (fun _ => IsShiftMinimalDownset)

end Marton
