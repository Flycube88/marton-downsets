import Marton.Sixteen

/-! Lemma 5.3: analytic enclosure on a rectangle. Concavity orders the
secants even for overlapping intervals. This also proves the monotonicity
of 2h(p) - h(2p(1-p)) without differentiation. -/
noncomputable section
namespace Marton

/-- §5.3: the entropy secant decreases when both endpoints move right. -/
theorem secant_anti {a b c d : ℝ} (ha : a ∈ halfRange) (hd : d ∈ halfRange)
    (hab : a < b) (hcd : c < d) (hac : a ≤ c) (hbd : b ≤ d) :
    (h d-h c)/(d-c) ≤ (h b-h a)/(b-a) := by
  have had := hab.trans_le hbd
  apply le_trans (b := (h d-h a)/(d-a))
  · rcases hac.eq_or_lt with he|he
    · rw [he]
    have ht := h_concave.slope_anti_adjacent (half_unit ha) (half_unit hd) he hcd
    rw [div_le_div_iff₀ (sub_pos.mpr hcd) (sub_pos.mpr he)] at ht
    rw [div_le_div_iff₀ (sub_pos.mpr hcd) (sub_pos.mpr had)]
    linarith
  · rcases hbd.eq_or_lt with he|he
    · rw [he]
    have ht := h_concave.slope_anti_adjacent (half_unit ha) (half_unit hd) hab he
    rw [div_le_div_iff₀ (sub_pos.mpr he) (sub_pos.mpr hab)] at ht
    rw [div_le_div_iff₀ (sub_pos.mpr had) (sub_pos.mpr hab)]
    linarith

/-- §5.3: x ↦ x*x increases on the lower half. Here * denotes binary convolution. -/
theorem star_self_mono {p q : ℝ} (hp : p ∈ halfRange) (hq : q ∈ halfRange)
    (hpq : p ≤ q) : star p p ≤ star q q := by
  have he : 0 ≤ 1-p-q := by linarith [hp.2,hq.2]
  unfold star
  linarith [mul_nonneg (sub_nonneg.mpr hpq) he]

/-- §5.3: two-bit ambiguity is monotone. The convolution increases by
at most twice the step and its entropy secant has decreased. -/
theorem ambiguity_mono {p q : ℝ} (hp : p ∈ halfRange) (hq : q ∈ halfRange)
    (hpq : p ≤ q) :
    2*h p - h (star p p) ≤ 2*h q - h (star q q) := by
  have hx := star_self_mono hp hq hpq
  have hh := h_mono hp hq hpq
  rcases hpq.eq_or_lt with he|he
  · rw [he]
  rcases hx.eq_or_lt with hv|hv
  · rw [hv]; linarith
  have hp' : p ≤ star p p := by unfold star; nlinarith [hp.1,hp.2]
  have hq' : q ≤ star q q := by unfold star; nlinarith [hq.1,hq.2]
  have ht := secant_anti hp (star_mem hq hq) he hv hp' hq'
  rw [div_le_div_iff₀ (sub_pos.mpr hv) (sub_pos.mpr he)] at ht
  have hw : star q q - star p p ≤ 2*(q-p) := by
    unfold star
    nlinarith [hp.1]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
  linarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hh)]

/-- §5.3: first analytic bound for v on an interval. -/
theorem upper_ambiguity {a p b : ℝ} (ha : a ∈ halfRange) (hp : p ∈ halfRange)
    (hb : b ∈ halfRange) (hl : a ≤ p) (hr : p ≤ b) :
    excess p ≤ 2*h b - h (star b b) - (h a)^2 := by
  have h2 := pow_le_pow_left₀ (h_nonneg ha) (h_mono ha hp hl) 2
  unfold excess
  linarith [ambiguity_mono hp hb hr]

/-- §5.3: second analytic bound for v on an interval. -/
theorem upper_deficit {a p b : ℝ} (ha : a ∈ halfRange) (hp : p ∈ halfRange)
    (hb : b ∈ halfRange) (hl : a ≤ p) (hr : p ≤ b) :
    excess p ≤ deficit (star a a) - (deficit b)^2 := by
  have hh : deficit b ≤ deficit p := sub_le_sub le_rfl (h_mono hp hb hr)
  have h2 := pow_le_pow_left₀ (deficit_nonneg hb) hh 2
  rw [← covariance_self, covariance, ← sq]
  exact sub_le_sub (sub_le_sub le_rfl (h_mono (star_mem ha ha) (star_mem hp hp)
    (star_self_mono ha hp hl))) h2

/-- §5.3: compare entropy increments divided by the selection probabilities
when the two intervals have lengths s·z and t·z. -/
theorem compare_increments {a b c d s t z : ℝ} (ha : a ∈ halfRange) (hd : d ∈ halfRange)
    (hac : a ≤ c) (hbd : b ≤ d) (hs : 0 < s) (ht : 0 < t) (hz : 0 < z)
    (h1 : b-a = s*z) (h2 : d-c = t*z) :
    (h d-h c)/t ≤ (h b-h a)/s := by
  have h := secant_anti ha hd (sub_pos.mp (h1.symm ▸ mul_pos hs hz))
    (sub_pos.mp (h2.symm ▸ mul_pos ht hz)) hac hbd
  rw [h1,h2,div_le_div_iff₀ (mul_pos ht hz) (mul_pos hs hz), ← mul_assoc, ← mul_assoc] at h
  exact (div_le_div_iff₀ ht hs).mpr (le_of_mul_le_mul_right h hz)

end Marton
