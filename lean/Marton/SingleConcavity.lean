import Marton.NearZero
import Mathlib.Analysis.Convex.Deriv

/-! Proposition 3.4. Work with h(2p)−c h(p) on [0,1/4]. For each
c ≤ 2 this is concave: the derivative is a nonnegative multiple of
h'(p) plus a decreasing logarithm. This treats the two comparisons
at the junction without dividing by a derivative at an endpoint. -/
noncomputable section
namespace Marton
variable {x y c : ℝ}

/-- Proposition 3.4: entropy comparison function. -/
def entropyDiff (c p : ℝ) := h (2*p)-c*h p

/-- Proposition 3.4: the derivative on the open interval. -/
theorem entropyDiff_deriv (c : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) (1/4)) :
    HasDerivAt (entropyDiff c) (2*bitSlope (2*x)-c*bitSlope x) x := by
  have h1 := h_has_deriv (p := x) ⟨hx.1,by linarith [hx.2]⟩
  have h2 := h_has_deriv (p := 2*x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hh := (h2.comp x ((hasDerivAt_id' x).const_mul 2)).sub (h1.const_mul c)
  rw [mul_one,mul_comm (bitSlope (2*x))] at hh
  exact hh

/-- Proposition 3.4: rewrite the derivative as a sum of decreasing terms. -/
theorem entropyDiff_deriv_eq (c : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) (1/4)) :
    deriv (entropyDiff c) x =
      (2-c)*bitSlope x + 2*lg ((1-2*x)/(1-x)) - 2 := by
  have h0 : 0 < x := hx.1
  have h1 : 0 < 1-x := by linarith [hx.2]
  have h2 : 0 < 1-2*x := by linarith [hx.2]
  rw [(entropyDiff_deriv c hx).deriv]
  unfold bitSlope lg
  rw [Real.logb_div h2.ne' h1.ne',Real.logb_mul (by norm_num) h0.ne',
    Real.logb_self_eq_one (by norm_num)]
  ring

/-- Proposition 3.4: derivative comparison with both endpoints kept open. -/
theorem entropyDiff_anti (hc : c ≤ 2) :
    AntitoneOn (deriv (entropyDiff c)) (Set.Ioo (0:ℝ) (1/4)) := by
  intro x hx y hy hxy
  have hx' : 0 < 1-x := by linarith [hx.2]
  have hy' : 0 < 1-y := by linarith [hy.2]
  have h2 : 0 < 1-2*y := by linarith [hy.2]
  have hb : bitSlope y ≤ bitSlope x := sub_le_sub
    (Real.logb_le_logb_of_le (by norm_num) hy' (by linarith))
    (Real.logb_le_logb_of_le (by norm_num) hx.1 hxy)
  have he : (1-2*y)/(1-y) ≤ (1-2*x)/(1-x) :=
    (div_le_div_iff₀ hy' hx').mpr (by nlinarith)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (div_pos h2 hy') he
  rw [entropyDiff_deriv_eq c hx,entropyDiff_deriv_eq c hy]
  linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hc)]

/-- Proposition 3.4: concavity on the closed interval, including p=0. -/
theorem entropyDiff_concave (hc : c ≤ 2) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) (1/4)) (entropyDiff c) := by
  have hcont : Continuous h := Real.binEntropy_continuous.div_const _
  have hf : Continuous (entropyDiff c) :=
    (hcont.comp (continuous_const.mul continuous_id)).sub (continuous_const.mul hcont)
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hf.continuousOn
  · rw [interior_Icc]
    exact fun x hx => (entropyDiff_deriv c hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact entropyDiff_anti hc

end Marton
