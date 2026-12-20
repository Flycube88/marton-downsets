import Marton.Entropy
import Marton.Reduction

/-! §5. Exact specialization of Theorem 5.1 to Corollary 5.2. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ} {A : Family n}

/-- §1: the two floor conventions agree, even for the trivial set of size one. -/
@[simp] theorem floor_lg_card (a : ℕ) : ⌊lg a⌋₊ = Nat.log 2 a := by
  simpa [lg] using Real.natFloor_logb_natCast 2 a

/-- §1: K is positive, so exponentiation of the entropy comparison is legal. -/
theorem doubling_pos (ha : A.Nonempty) : 0 < doubling A := by
  have h := (sumset_nonempty ha).card_pos
  have g := ha.card_pos
  unfold doubling
  positivity

/-- §1: K is at least one. -/
theorem one_le_doubling (ha : A.Nonempty) : 1 ≤ doubling A := by
  have hp : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  rw [doubling, le_div_iff₀ hp, one_mul]
  exact_mod_cast card_le_sumset A

/-- Theorem 5.1, evaluation at the uniform law. No downset hypothesis is used. -/
theorem uniform_projection_of_fixed (hf : FixedProjection) (ha : A.Nonempty) :
    ∃ J : Coords n, J.card = Nat.log 2 A.card ∧
      lg A.card - (Law.uniform A ha).dist - 1 ≤ lg (traceOn A J).card := by
  obtain ⟨J, hj, hJ⟩ := hf A ha _ (Law.uniform_supported A ha)
  rw [Law.uniform_ent, floor_lg_card] at hj
  rw [Law.uniform_ent] at hJ
  exact ⟨J, hj, hJ⟩

/-- (5.1) after replacing self-distance by log K and clearing all logarithms. -/
theorem trace_integer_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    lg a - lg ((b : ℝ) / a) - 1 ≤ lg c ↔ a^2 ≤ 2 * b * c := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hlog : lg ((a : ℝ)^2) ≤ lg (2 * (b : ℝ) * c) ↔ a^2 ≤ 2*b*c := by
    unfold lg
    rw [Real.logb_le_logb (by norm_num) (by positivity) (by positivity)]
    norm_cast
  rw [← hlog]
  unfold lg
  rw [Real.logb_div hb'.ne' ha'.ne', Real.logb_pow, Real.logb_mul (by positivity) hc'.ne',
      Real.logb_mul (by norm_num) hb'.ne', Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  push_cast
  constructor <;> intro h <;> linarith

/-- Uniform integer trace bound for any support, from (5.1). -/
theorem uniform_trace_of_fixed_projection (hf : FixedProjection) : UniformTrace := by
  intro n A ha
  obtain ⟨J, hj, hJ⟩ := uniform_projection_of_fixed hf ha
  have ht : (traceOn A J).Nonempty := ha.image _
  refine ⟨J, hj, (trace_integer_iff ha.card_pos (sumset_nonempty ha).card_pos ht.card_pos).mp ?_⟩
  have hd := Law.uniform_dist_le ha
  unfold doubling at hd
  linarith

/-- Corollary 5.2, including both entropy-sensitive bounds on the same witness. -/
theorem sharp_entropy_of_fixed_projection (hf : FixedProjection) : SharpEntropy := by
  intro n A ha hd
  obtain ⟨J, hj, hJ⟩ := uniform_projection_of_fixed hf ha
  rw [hd.trace_eq_section] at hJ
  let d := (Law.uniform A ha).dist
  have ha' : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hb : (0 : ℝ) < (sectionOn A J).card := by
    exact_mod_cast (hd.section_nonempty ha J).card_pos
  have hd2 : (0 : ℝ) < (2 : ℝ)^d := by positivity
  have hs : (2 : ℝ)^(-1-d) * A.card ≤ (sectionOn A J).card := by
    rw [← Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) ha',
        ← Real.rpow_add (by norm_num : (0:ℝ)<2),
        ← Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hb]
    change -1 - d + lg A.card ≤ lg (sectionOn A J).card
    change lg A.card - d - 1 ≤ _ at hJ
    linarith
  refine ⟨J, hj, hs, ?_, ?_⟩
  · have hcount : (projCount A (E J) : ℝ) * (sectionOn A J).card ≤ (sumset A).card :=
      by exact_mod_cast section_mul_bound A J
    have hm := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (projCount A (E J)))).trans hcount
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_neg_one] at hm
    change (projCount A (E J) : ℝ) ≤ 2 * (((sumset A).card : ℝ) / A.card) * 2^d
    field_simp at hm ⊢
    linarith
  · have hdk : (2:ℝ)^d ≤ doubling A :=
      (Real.le_logb_iff_rpow_le (by norm_num) (doubling_pos ha)).mp (Law.uniform_dist_le ha)
    calc
      2 * doubling A * (2:ℝ)^d ≤ 2 * doubling A * doubling A :=
        mul_le_mul_of_nonneg_left hdk (mul_nonneg (by norm_num) (doubling_pos ha).le)
      _ = _ := by ring

/-- Theorem 5.1 implies the requested integer covering assertion in every dimension. -/
theorem upper_of_fixed_projection (hf : FixedProjection) : SharpUpper :=
  sharp_upper_of_fixed (fixed_dimension_of_trace (uniform_trace_of_fixed_projection hf))

/-- Corollary 5.2 with prefactor two. This reduction still requires Theorem 5.1. -/
theorem real_of_fixed_projection (hf : FixedProjection) : SharpReal :=
  sharp_real_iff_upper.mpr (upper_of_fixed_projection hf)

end Marton
