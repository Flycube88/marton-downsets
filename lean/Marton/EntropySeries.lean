import Marton.Comparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Lemmas 4.3 and 5.3. Power series of the binary entropy deficiency, with
the endpoint proved by two one-sided comparisons. The index starts at zero.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace Marton

/-- Lemma 4.3: c k denotes the paper's c_(k+1). -/
def coefficient (k : ℕ) : ℝ := 1 / ((2*(k:ℝ)+2)*(2*k+1)*Real.log 2)

/-- Lemma 4.3: F(x). -/
def entropyF (x : ℝ) : ℝ := 1 - h ((1-x)/2)

/-- Lemma 4.3: scalar entropy deficiency. -/
def deficit (p : ℝ) := 1 - h p

/-- Lemma 4.3: nonnegative series coefficients. -/
theorem coefficient_pos (k : ℕ) : 0 < coefficient k := by
  have := log_two_pos
  unfold coefficient
  positivity

/-- Lemma 4.3: pass from the logarithms to normalized entropy. -/
theorem entropyF_log {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    entropyF x =
      (x*(Real.log (1+x) - Real.log (1-x)) - -Real.log (1-x^2))/(2*Real.log 2) := by
  have h1 : 0 < 1+x := by linarith [hx.1]
  have h2 : 0 < 1-x := by linarith [hx.2]
  have h3 : 0 < Real.log 2 := log_two_pos
  have he : 1-x^2 = (1+x)*(1-x) := by ring
  have he' : 1 - (1-x)/2 = (1+x)/2 := by ring
  unfold entropyF h Real.binEntropy
  rw [he, he', Real.log_mul h1.ne' h2.ne', Real.log_inv, Real.log_inv,
    Real.log_div h2.ne' (by norm_num), Real.log_div h1.ne' (by norm_num)]
  field_simp
  ring

/-- Lemma 4.3: subtract the series for -log(1-x²) from that for
x(log(1+x)-log(1-x)). -/
theorem entropyF_series_lt {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun k : ℕ => coefficient k * x^(2*k+2)) (entropyF x) := by
  have h1 : |x| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have h2 : |x^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hx.1, hx.2]
  have ha := (Real.hasSum_log_sub_log_of_abs_lt_one h1).mul_left x
  have hb := Real.hasSum_pow_div_log_of_abs_lt_one h2
  rw [entropyF_log hx]
  apply ((ha.sub hb).div_const (2*Real.log 2)).congr_fun
  intro k
  have hp := log_two_pos
  have e1 : x^(2*k+2) = x * x^(2*k+1) := by rw [pow_succ']
  have e2 : (x^2)^(k+1) = x^(2*k+2) := by rw [← pow_mul, Nat.mul_add, Nat.mul_one]
  rw [coefficient, e2, e1]
  field_simp
  ring

/-- Lemma 4.3: continuity up to x = 1. -/
theorem entropyF_continuous : Continuous entropyF := by
  unfold entropyF h
  exact continuous_const.sub ((Real.binEntropy_continuous.comp
    ((continuous_const.sub continuous_id).div_const _)).div_const _)

/-- Lemma 4.3: partial sums of the coefficients are bounded by one. -/
theorem coefficient_partial (S : Finset ℕ) : ∑ k ∈ S, coefficient k ≤ 1 := by
  let f := fun x : ℝ => ∑ k ∈ S, coefficient k * x^(2*k+2)
  have hc : Continuous f := continuous_finset_sum _ (fun k _ => continuous_const.mul
    (continuous_id.pow _))
  have ht : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f 1)) := hc.continuousWithinAt
  have h : f 1 ≤ 1 := by
    apply le_of_tendsto ht
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with x hx
    have h0 : 0 ≤ x := hx.1
    have he := entropyF_series_lt hx
    have hhalf : (1-x)/2 ∈ halfRange := ⟨by linarith [hx.2], by linarith⟩
    exact (sum_le_hasSum S (fun k _ =>
      mul_nonneg (coefficient_pos k).le (pow_nonneg h0 _)) he).trans
      (sub_le_self _ (h_mem (half_unit hhalf)).1)
  simpa [f] using h

/-- Lemma 4.3: the c_j form a probability distribution. -/
theorem coefficient_sum : HasSum coefficient 1 := by
  have hsum : Summable coefficient :=
    summable_of_sum_le (fun k => (coefficient_pos k).le) coefficient_partial
  have hup : ∑' k, coefficient k ≤ 1 := hsum.tsum_le_of_sum_le coefficient_partial
  have hlo : entropyF 1 ≤ ∑' k, coefficient k := by
    have ht : Tendsto entropyF (𝓝[<] (1:ℝ)) (𝓝 (entropyF 1)) :=
      entropyF_continuous.continuousWithinAt
    apply le_of_tendsto ht
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with x hx
    exact hasSum_le (fun k => mul_le_of_le_one_right (coefficient_pos k).le
      (pow_le_one₀ hx.1 hx.2.le)) (entropyF_series_lt hx) hsum.hasSum
  have he : entropyF 1 = 1 := by simp [entropyF]
  exact (le_antisymm hup (he ▸ hlo) : ∑' k, coefficient k = 1) ▸ hsum.hasSum

/-- Lemma 4.3: closed-interval version of the power series. -/
theorem entropyF_series {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun k : ℕ => coefficient k * x^(2*k+2)) (entropyF x) := by
  rcases hx.2.eq_or_lt with he|hl
  · subst x; simpa [entropyF] using coefficient_sum
  · exact entropyF_series_lt ⟨hx.1, hl⟩

/-- Lemma 5.3: apply the series in probability coordinates. -/
theorem deficit_series {p : ℝ} (hp : p ∈ halfRange) :
    HasSum (fun k : ℕ => coefficient k * (1-2*p)^(2*k+2)) (deficit p) := by
  have he : 1-2*p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have h0 : (1-(1-2*p))/2 = p := by ring
  simpa only [entropyF, h0, deficit] using entropyF_series he

end Marton
