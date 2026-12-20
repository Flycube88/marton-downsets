import Marton.Slack
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Analytic series estimates for §4 and (5.12). All endpoint inequalities
use the closed-interval sum, including degenerate bits. -/
noncomputable section
namespace Marton

/-- §5.3: rational bounds for the conversion factor between nats and bits. -/
theorem ln2_lower : (693:ℝ)/1000 < Real.log 2 := by linarith [Real.log_two_gt_d9]

/-- §5.3: upper rational bound for the same conversion factor. -/
theorem ln2_upper : Real.log 2 < 694/1000 := by linarith [Real.log_two_lt_d9]

/-- Lemma 4.3: range of the bias. -/
theorem bias_mem {p : ℝ} (hp : p ∈ halfRange) : 1-2*p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith [hp.2], by linarith [hp.1]⟩

/-- Lemma 4.3: termwise bound by the second power of the bias. -/
theorem deficit_le_sq {p : ℝ} (hp : p ∈ halfRange) : deficit p ≤ (1-2*p)^2 := by
  have hx := bias_mem hp
  simpa only [one_mul] using hasSum_le (fun k =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.1 hx.2 (by omega : 2 ≤ 2*k+2))
      (coefficient_pos k).le) (deficit_series hp) (coefficient_sum.mul_right ((1-2*p)^2))

/-- (5.12): keep the leading term in the entropy series. -/
theorem sq_le_deficit {p : ℝ} (hp : p ∈ halfRange) :
    (1-2*p)^2 ≤ 2 * Real.log 2 * deficit p := by
  have he := le_hasSum (deficit_series hp) 0 (fun j _ =>
    mul_nonneg (coefficient_pos j).le (pow_nonneg (bias_mem hp).1 _))
  norm_num [coefficient] at he
  have hl := log_two_pos
  field_simp at he
  linarith

/-- (5.12): upper comparison of the fourth-order series with the second. -/
theorem deficit_star_self {p : ℝ} (hp : p ∈ halfRange) :
    deficit (star p p) ≤ (1-2*p)^2 * deficit p := by
  have hx := bias_mem hp
  apply hasSum_le _ (deficit_series (star_mem hp hp)) ((deficit_series hp).mul_left _)
  intro k
  rw [bias_star, mul_pow, ← mul_assoc, mul_comm ((1-2*p)^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.1 hx.2 (by omega : 2 ≤ 2*k+2))
    (mul_nonneg (coefficient_pos k).le (pow_nonneg hx.1 _))

/-- (5.12): first factorized comparison. -/
theorem excess_le_bias {p : ℝ} (hp : p ∈ halfRange) :
    excess p ≤ ((1-2*p)^2 - deficit p)*deficit p := by
  rw [← covariance_self, covariance]
  linarith [deficit_star_self hp]

/-- (5.12): the bound with the exact logarithmic coefficient. -/
theorem excess_le_log {p : ℝ} (hp : p ∈ halfRange) :
    excess p ≤ (2*Real.log 2 - 1)*deficit p^2 := by
  apply (excess_le_bias hp).trans
  linarith [mul_le_mul_of_nonneg_right (sq_le_deficit hp) (deficit_nonneg hp)]

/-- (5.12): closed-interval, non-strict version used by interval arithmetic. -/
theorem excess_tail {p : ℝ} (hp : p ∈ halfRange) :
    excess p ≤ 39/100*deficit p^2 :=
  (excess_le_log hp).trans (mul_le_mul_of_nonneg_right (by linarith [ln2_upper]) (sq_nonneg _))

/-- (5.12): strict bound away from p = 1/2. -/
theorem excess_tail_strict {p : ℝ} (hp : p ∈ halfRange) (ht : p < 1/2) :
    excess p < 39/100*deficit p^2 := by
  have hf : 0 < deficit p := by
    by_contra! he
    have hl := mul_nonpos_of_nonneg_of_nonpos log_two_pos.le he
    nlinarith [sq_le_deficit hp]
  exact (excess_le_log hp).trans_lt
    (mul_lt_mul_of_pos_right (by linarith [ln2_upper]) (sq_pos_of_pos hf))

/-- §5.3, near 1/2: compare with a geometric series. Multiplying through
by the denominator allows the same form at p = 0. -/
theorem deficit_geometric {p : ℝ} (hp : p ∈ halfRange) :
    2*Real.log 2 * (1-(1-2*p)^2) * deficit p ≤ (1-2*p)^2 := by
  let x := 1-2*p
  have hx : x ∈ Set.Icc (0:ℝ) 1 := bias_mem hp
  have hq : x^2 ≤ 1 := pow_le_one₀ hx.1 hx.2
  change 2 * Real.log 2 * (1-x^2) * deficit p ≤ x^2
  rcases hq.eq_or_lt with hq|hq
  · simp [hq]
  have hl := log_two_pos
  have hb : 2*Real.log 2 * deficit p ≤ x^2 * (1-x^2)⁻¹ := by
    apply hasSum_le _ ((deficit_series hp).mul_left _)
      ((hasSum_geometric_of_lt_one (sq_nonneg x) hq).mul_left _)
    intro k
    change 2 * Real.log 2 * (coefficient k * x^(2*k+2)) ≤ x^2 * (x^2)^k
    rw [← pow_mul, mul_comm (x^2), ← pow_add, ← mul_assoc]
    apply mul_le_of_le_one_left (pow_nonneg hx.1 _)
    unfold coefficient
    field_simp
    nlinarith [(Nat.cast_nonneg (α := ℝ) k)]
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)] at hb
  linarith

end Marton
