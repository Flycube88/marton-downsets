import Marton.RareLarge

/-! §5.3: the lower bound for the gain in the remaining small-s region.
The cutoff estimates use h(2⁻³²), so no derivative of m·2⁻ᵐ is needed. -/
noncomputable section
namespace Marton
namespace RareBit
variable {p s : ℝ}

/-- §5.3: a lower bound for the selected step. -/
theorem small_step (_hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : s ≤ 2^17*p) : 99/100/2^17 ≤ rareStep p s :=
  le_min (by norm_num) ((le_div_iff₀ hs.1).mpr (by linarith))

/-- §5.3: the two error terms are each at most 0.002 times the step. -/
theorem small_error (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : s ≤ 2^17*p) :
    h p/(1-s) ≤ 2/1000*rareStep p s ∧
    h p - h (p-s*rareStep p s) ≤ 2/1000*rareStep p s := by
  have hw : 3/4 ≤ 1-s := by linarith [hp.bound]
  have hu := hp.h_upper_dyadic
  have hi := hp.small_step hs ht
  constructor
  · rw [div_le_iff₀ (sub_pos.mpr hs.2)]
    linarith [mul_le_mul hi hw (by norm_num) (hp.valid hs).1]
  · have he : (rarity p+7)*s ≤ 2/1000 := by
      have ha := mul_le_mul_of_nonneg_left ht (show 0 ≤ rarity p+7 by linarith [hp.m_lower])
      linarith [rarity_mul_le hp.mem,hp.bound]
    exact (hp.lower_loss hs).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (hp.valid hs).1)

/-- §5.3: the selected transition dominates the chord between zero and z. -/
theorem small_chord (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    (1-s)*h (rareStep p s) ≤ h (p+(1-s)*rareStep p s) := by
  have hv := hp.valid hs
  have hz : rareStep p s ∈ halfRange := ⟨hv.1, (min_le_left _ _).trans (by norm_num)⟩
  have hu := (valid_pair ⟨hs.1.le,hs.2.le⟩ hp.mem hv).2
  have hh := h_jensen_two (half_unit hz) (y := 0) ⟨le_rfl,by norm_num⟩
    (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
  rw [h_zero,mul_zero,add_zero,add_zero] at hh
  exact hh.trans (h_mono ⟨mul_nonneg (sub_nonneg.mpr hs.2.le) hv.1,
    by linarith [hv.2.2,hp.pos]⟩ hu (le_add_of_nonneg_left hp.pos.le))

/-- §5.3: G ≥ α(h(z) - 0.01 z) for s ≤ 2¹⁷ p. -/
theorem small_gain (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : s ≤ 2^17*p) : alpha * (h (rareStep p s)-1/100*rareStep p s) ≤
      boost s p (rareStep p s) := by
  let z := rareStep p s
  let u := p+(1-s)*z
  have hv := hp.valid hs
  have hu : u ∈ halfRange := (valid_pair ⟨hs.1.le,hs.2.le⟩ hp.mem hv).2
  have hh : h p ≤ h u := h_mono hp.mem hu
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs.2.le) hv.1))
  have ha : (1-s)*h z ≤ h u := hp.small_chord hs
  have hb : 0 ≤ (h u - h p)/(1-s) :=
    div_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hs.2.le)
  have hc : h z - 2/1000*z ≤ (h u - h p)/(1-s) := by
    have hl : h p/(1-s) ≤ 2/1000*z := (hp.small_error hs ht).1
    rw [div_le_iff₀ (sub_pos.mpr hs.2)] at hl
    rw [le_div_iff₀ (sub_pos.mpr hs.2)]
    linarith
  have hd : alpha * (h z - 2/1000*z) ≤
      (alpha+(1-alpha)*s)*((h u - h p)/(1-s)) :=
    (mul_le_mul_of_nonneg_left hc (by unfold alpha; norm_num)).trans
      (mul_le_mul_of_nonneg_right (by unfold alpha; linarith [hs.1]) hb)
  have he : h p - h (p-s*z) ≤ 2/1000*z := (hp.small_error hs ht).2
  change alpha * (h z-1/100*z) ≤ (alpha+(1-alpha)*s)*((h u-h p)/(1-s)) -
    (1-alpha)*(h p-h (p-s*z))
  have hz : 0 ≤ z := hv.1
  unfold alpha at *
  linarith

/-- (5.4): if the cap is attained, the chord h(z) ≥ 2z suffices. -/
theorem boost_capped (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : s ≤ 2^17*p) (hc : rareStep p s = 2/5) : BoostAt p s := by
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hw : 14*p ≤ cost s p := by linarith [hp.cost_lower hs',hs.1,hp.pos]
  have hg : 2/5 ≤ boost s p (rareStep p s) := by
    refine le_trans ?_ (hp.small_gain hs ht)
    rw [hc,alpha]
    linarith [chord_le_h (p := 2/5) ⟨by norm_num, by norm_num⟩]
  refine ⟨_,hp.valid hs,hp.excess_le.trans ?_⟩
  exact le_trans (by linarith [hp.pos]) (mul_le_mul hw hg (by norm_num) (cost_nonneg hs' hp.mem))

end RareBit
end Marton
