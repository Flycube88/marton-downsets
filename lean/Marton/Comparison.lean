import Marton.Perspective
import Marton.RandomProjection

/-! Lemma 4.1 and Theorem 4.2. The scalar proof uses the two ways of grouping
a three-atom distribution and two applications of concavity. -/
noncomputable section
namespace Marton

/-- Lemma 4.1 (4.1), below the cap. The common affine segment runs from
zero to t = s/2, with p = a t. -/
theorem binary_below {p q s : ℝ} (hp : p ∈ halfRange) (hq : q ∈ halfRange)
    (hs : s = h q) (hpos : 0 < s) (hpt : p ≤ s/2) :
    h p + s - h (star p q) ≤ s*h (p/s) := by
  have hs1 : s ≤ 1 := hs.trans_le (h_mem (half_unit hq)).2
  let t := s/2
  have ht0 : 0 < t := by unfold t; linarith
  have ht : t ∈ halfRange := ⟨ht0.le, by unfold t; linarith⟩
  have ht1 : t < 1 := by linarith [ht.2]
  have he : t/s = 1/2 := by
    unfold t
    field_simp
  have hrt := h_regroup hpos ht1
  rw [he, h_half, mul_one] at hrt
  have endpt : s + h s ≤ h (star t q) + (1-t)*h ((1-s)/(1-t)) := by
    linarith [h_le_star ht hq]
  let a := p/t
  let b := 1-a
  have ha : 0 ≤ a := div_nonneg hp.1 ht0.le
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one ht0).mpr hpt)
  have hab : a+b=1 := by unfold b; ring
  have hat : a*t = p := div_mul_cancel₀ _ ht0.ne'
  have hst := h_jensen_two (half_unit (star_mem ht hq)) (half_unit hq) ha hb hab
  have hmix : a*star t q + b*q = star p q := by
    unfold star
    have h1 : a*t*q = p*q := by rw [hat]
    have h2 : a*q+b*q=q := by rw [← add_mul, hab, one_mul]
    linarith
  rw [hmix] at hst
  have hv : 1-s ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu : (1-s)/(1-t) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hv.1 (sub_nonneg.mpr ht1.le),
      (div_le_one (sub_pos.mpr ht1)).mpr (by unfold t; linarith)⟩
  have hj := h_perspective hu hv (mul_nonneg ha (sub_nonneg.mpr ht1.le)) hb
  have e1 : a*(1-t)+b = 1-p := by linarith
  have e2 : a*(1-t)*((1-s)/(1-t)) + b*(1-s) = 1-s := by
    rw [mul_assoc, mul_div_cancel₀ _ (sub_pos.mpr ht1).ne', ← add_mul, hab, one_mul]
  rw [e1,e2,h_symm] at hj
  have htend := mul_le_mul_of_nonneg_left endpt ha
  have hr := h_regroup hpos (show p < 1 by linarith [hp.2])
  have heq : a*(s+h s) + b*(s+h s) = s+h s := by rw [← add_mul, hab, one_mul]
  have heq' : b*s = b*h q := by rw [hs]
  linarith

/-- Lemma 4.1: both the perspective and the scalar inequality. -/
theorem binary_comparison : BinaryComparison := by
  intro p hp
  refine ⟨psi_concave hp.1, ?_⟩
  intro q hq
  have h0 := (h_mem (half_unit hq)).1
  rcases h0.eq_or_lt with hz | hs
  · rw [psi, ← hz, zero_mul]
    linarith [h_le_star hp hq]
  by_cases hcap : h q / 2 ≤ p
  · have hc : 1/2 ≤ p/h q := (le_div_iff₀ hs).mpr (by linarith)
    rw [psi, min_eq_right hc, h_half, mul_one]
    linarith [h_le_star hp hq]
  · have hp' : p ≤ h q/2 := le_of_not_ge hcap
    have hc : p/h q ≤ 1/2 := (div_le_iff₀ hs).mpr (by linarith)
    rw [psi, min_eq_left hc]
    exact binary_below hp hq rfl hs hp'

/-- Theorem 4.2 (4.2), without extra hypotheses. -/
theorem random_projection : RandomProjection := random_projection_of_binary binary_comparison

end Marton
