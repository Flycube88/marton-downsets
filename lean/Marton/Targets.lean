import Marton.Law

/-!
# Precisely stated goals
These are propositions, not postulates. Proofs live in the other modules.
An existential J records an attained maximum bound over sets of the given size.
-/

noncomputable section
open Finset
open scoped Classical
namespace Marton

/-- §4.1, including the perspective at s = 0. -/
def BinaryComparison : Prop :=
  ∀ p : ℝ, p ∈ Set.Icc 0 (1/2) →
    ConcaveOn ℝ (Set.Ici 0) (fun s => psi s p) ∧
      ∀ q : ℝ, q ∈ Set.Icc 0 (1/2) → h p + h q - h (star p q) ≤ psi (h q) p

/-- Theorem 4.2. Independence is supplied by the product law in sumEnt. -/
def RandomProjection : Prop :=
  ∀ {n : ℕ} (A : Family n) (p q : Law (F2 n)), p.SupportedOn A →
    p.ent + q.ent - p.sumEnt q ≤ maskAvg q.bitH (fun I => lg (traceOn A I).card)

/-- Lemma 4.3. -/
def Fluctuation : Prop :=
  ∀ {n : ℕ} (q : Law (F2 n)),
    maskAvg q.bitH (fun I => I.card) = q.ent ∧
    maskAvg q.bitH (fun I => ((I.card : ℝ) - q.ent)^2) =
      ∑ i, q.bitH i * (1 - q.bitH i) ∧
    ∑ i, q.bitH i * (1 - q.bitH i) ≤ 2 * q.dist

/-- Lemma 5.3 (5.3). -/
def ScalarEstimate : Prop :=
  ∀ p : ℝ, p ∈ Set.Icc 0 (1/2) →
    0 ≤ excess p ∧ excess p ≤ min (11/50*h p*(1-h p)) (2/5*h p*(1-h p)^2)

/-- Lemma 5.3 (5.4) in witness form. A maximum is not needed. -/
def BoostEstimate : Prop :=
  ∀ p : ℝ, p ∈ Set.Icc 0 (1/2) → ∀ s : ℝ, s ∈ Set.Ioo 0 1 →
    ∃ z : ℝ, ValidStep s p z ∧ excess p ≤ cost s p * boost s p z

def cumVar {n : ℕ} (s : Fin n → ℝ) (b : ℕ) :=
  ∑ i ∈ initial n b, s i * (1 - s i)

/-- Lemma 5.4. The cutoff b counts the head coordinates. The conditional
expectation identity is tested on each atom of the prefix sigma-algebra,
so zero-probability histories introduce no extra assumption. -/
def ReverseAllocation : Prop :=
  ∀ {n : ℕ} (s : Fin n → ℝ), (∀ i, s i ∈ Set.Icc 0 1) →
    ∀ b : ℕ, b ≤ n → (b = n ∨ 9/4 ≤ cumVar s b) →
      (∀ j < b, cumVar s j < 9/4) →
    ∃ (r : Coords n → Fin n → ℝ) (g : Coords n → ℝ),
      (∀ I i, r I i ∈ Set.Icc 0 1) ∧ (∀ I, ∑ i, r I i = ∑ i, s i) ∧
      (∀ i : Fin n, b ≤ i.val → ∀ J : Coords n,
        maskAvg s (fun I => if I ∩ initial n (i.val+1) = J then
          r I i - (s i + alpha * ((if i ∈ I then 1 else 0) - s i)) else 0) = 0) ∧
      (∀ I (i : Fin n), i.val < b → r I i = s i + s i*(1-s i)*g I) ∧
      maskAvg s g = 0 ∧ (∀ I, |g I| ≤ 1) ∧ maskAvg s (fun I => g I ^ 2) ≤ 1/5

/-- Theorem 5.1, all finite binary distributions, including nonuniform laws. -/
def FixedProjection : Prop :=
  ∀ {n : ℕ} (A : Family n), A.Nonempty → ∀ p : Law (F2 n), p.SupportedOn A →
    ∃ J : Coords n, J.card = ⌊p.ent⌋₊ ∧ p.ent - p.dist - 1 ≤ lg (traceOn A J).card

/-- Uniform specialization, with the entropy term retained, Corollary 5.2. -/
def SharpEntropy : Prop :=
  ∀ {n : ℕ} (A : Family n) (ha : A.Nonempty), IsDownset A →
    let d := (Law.uniform A ha).dist
    ∃ J : Coords n, J.card = Nat.log 2 A.card ∧
      (2 : ℝ) ^ (-1-d) * A.card ≤ (sectionOn A J).card ∧
      (projCount A (E J) : ℝ) ≤ 2 * doubling A * (2 : ℝ) ^ d ∧
      2 * doubling A * (2 : ℝ) ^ d ≤ 2 * doubling A ^ 2

/-- Integer specialization of (5.1) using H(X+X') ≤ log |A+A|. -/
def UniformTrace : Prop :=
  ∀ {n : ℕ} (A : Family n), A.Nonempty →
    ∃ J : Coords n, J.card = Nat.log 2 A.card ∧
      A.card ^ 2 ≤ 2 * (sumset A).card * (traceOn A J).card

/-- Corollary 5.2, common coordinate witness. The two supplementary
inequalities in the assignment are included after the strong bounds. -/
def FixedDimension : Prop :=
  ∀ {n : ℕ} (A : Family n), A.Nonempty → IsDownset A →
    ∃ J : Coords n, J.card = Nat.log 2 A.card ∧
      A.card ^ 2 ≤ 2 * (sumset A).card * (sectionOn A J).card ∧
      projCount A (E J) * A.card ^ 2 ≤ 2 * (sumset A).card ^ 2 ∧
      A.card ≤ (sectionOn A J).card * 2 ^ (J.card + 1) ∧
      projCount A (E J) * A.card ≤ 2 * (sumset A).card * 2 ^ J.card

/-- Corollary 5.2, without logarithms or division. -/
def SharpUpper : Prop :=
  ∀ (n : ℕ) (A : Family n), A.Nonempty → IsDownset A →
    ∃ H : AddSubgroup (F2 n), Nat.card H ≤ A.card ∧
      projCount A H * A.card^2 ≤ 2 * (sumset A).card^2

def SharpReal : Prop :=
  ∀ (n : ℕ) (A : Family n), A.Nonempty → IsDownset A →
    (coverNumber A : ℝ) ≤ 2 * doubling A ^ 2

/-- §3.4 and (3.5), in the range used by the construction. -/
def TwoBallCounts : Prop :=
  ∀ n m s r : ℕ, m ≤ r → r ≤ s →
    let A := twoBalls n m s r
    IsShiftMinimalDownset A ∧
    A.card + volume n r = volume n s + volume (n+m) r ∧
    (sumset A).card = volume n (2*s) +
      ∑ j ∈ Icc 1 m, m.choose j * volume n (s+r-j)

/-- Example 3.3. Raising the comparison with exponent 9/5 to the fifth
power and clearing the denominator keeps every numeral exact. -/
def Example33 : Prop :=
  let A := twoBalls 65536 16 32233 33
  IsShiftMinimalDownset A ∧ A.Nonempty ∧ coverNumber A = 2^33 ∧
    2^5 * (sumset A).card^9 < (coverNumber A)^5 * A.card^9

end Marton
