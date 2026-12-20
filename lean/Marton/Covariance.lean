import Marton.EntropySeries

/-! §5.1. The covariance kernel from the entropy series.
We use a two-variable quadratic form, avoiding a separate construction of ℓ².
-/
noncomputable section
namespace Marton

/-- §5.1: covariance of the powers for two possibly different bit laws. -/
def covariance (p q : ℝ) := deficit (star p q) - deficit p * deficit q

/-- §5.1: centered moment at the coefficient with index k. -/
def centeredPower (p : ℝ) (k : ℕ) := (1-2*p)^(2*k+2) - deficit p

/-- §5.1: the diagonal of the covariance is exactly v. -/
@[simp] theorem covariance_self (p : ℝ) : covariance p p = excess p := by
  unfold covariance deficit excess
  ring

/-- §5.1: the bias 1-2p is multiplicative for the sum of two independent bits. -/
theorem bias_star (p q : ℝ) : 1 - 2 * star p q = (1-2*p)*(1-2*q) := by
  unfold star
  ring

/-- §5.1: mixed version of the variance series, including p,q at the endpoints. -/
theorem covariance_series {p q : ℝ} (hp : p ∈ halfRange) (hq : q ∈ halfRange) :
    HasSum (fun k => coefficient k * centeredPower p k * centeredPower q k)
      (covariance p q) := by
  have hm := deficit_series (star_mem hp hq)
  have hs := ((hm.sub ((deficit_series hp).mul_right (deficit q))).sub
    ((deficit_series hq).mul_right (deficit p))).add
    (coefficient_sum.mul_right (deficit p * deficit q))
  have he : deficit (star p q) - deficit p * deficit q - deficit q * deficit p +
      1 * (deficit p * deficit q) = covariance p q := by unfold covariance; ring
  rw [he] at hs
  apply hs.congr_fun
  intro k
  rw [bias_star, mul_pow]
  unfold centeredPower
  ring

/-- Lemmas 4.3 and 5.3: the excess is a weighted sum of squares. -/
theorem excess_series {p : ℝ} (hp : p ∈ halfRange) :
    HasSum (fun k => coefficient k * (centeredPower p k)^2) (excess p) := by
  rw [← covariance_self]
  apply (covariance_series hp hp).congr_fun
  intro k
  ring

/-- Lemma 5.3: the lower bound in (5.3) for the full interval. -/
theorem excess_nonneg {p : ℝ} (hp : p ∈ halfRange) : 0 ≤ excess p :=
  (excess_series hp).nonneg (fun k => mul_nonneg (coefficient_pos k).le (sq_nonneg _))

/-- §5.1: positive semidefiniteness follows term by term from the series. -/
theorem covariance_form {p q : ℝ} (hp : p ∈ halfRange) (hq : q ∈ halfRange) (a b : ℝ) :
    0 ≤ a^2 * excess p - 2*a*b * covariance p q + b^2 * excess q := by
  have hs := (((excess_series hp).mul_left (a^2)).sub
    ((covariance_series hp hq).mul_left (2*a*b))).add ((excess_series hq).mul_left (b^2))
  apply hs.nonneg
  intro k
  convert mul_nonneg (coefficient_pos k).le (sq_nonneg (a*centeredPower p k -
    b*centeredPower q k)) using 1
  ring

/-- §5.1: Cauchy–Schwarz for the centered powers, also when one variance vanishes. -/
theorem covariance_sq {p q : ℝ} (hp : p ∈ halfRange) (hq : q ∈ halfRange) :
    covariance p q ^ 2 ≤ excess p * excess q := by
  rcases (excess_nonneg hp).eq_or_lt with ha|ha
  · rcases (excess_nonneg hq).eq_or_lt with hb|hb
    · have h1 := covariance_form hp hq 1 1
      have h2 := covariance_form hp hq 1 (-1)
      have he : covariance p q = 0 := by linarith
      rw [he, ← ha]
      simp
    · apply le_of_mul_le_mul_left _ hb
      linarith [covariance_form hp hq (excess q) (covariance p q)]
  · apply le_of_mul_le_mul_left _ ha
    linarith [covariance_form hp hq (covariance p q) (excess p)]

/-- §5.1: a factorized diagonal majorant yields an arithmetic-mean bound on
the mixed kernel. This is the squared-norm argument without any division. -/
theorem covariance_bound {p q a b c d : ℝ} (hp : p ∈ halfRange) (hq : q ∈ halfRange)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : excess p ≤ a*b) (hy : excess q ≤ c*d) :
    2 * covariance p q ≤ a*d + c*b := by
  have hh := (covariance_sq hp hq).trans
    (mul_le_mul hx hy (excess_nonneg hq) (mul_nonneg ha hb))
  have hpos := add_nonneg (mul_nonneg ha hd) (mul_nonneg hc hb)
  have hsq : (2 * covariance p q)^2 ≤ (a*d+c*b)^2 := by
    linarith [sq_nonneg (a*d-c*b)]
  by_cases h : 0 ≤ 2 * covariance p q
  · exact (sq_le_sq₀ h hpos).mp hsq
  · linarith

end Marton
