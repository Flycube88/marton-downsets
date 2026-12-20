import Marton.BitBounds

/-! Lemma 4.3, independent of the compact interval verification in §5.
Use the XOR regrouping of §5.3 at zero and elementary subdivisions elsewhere. -/
noncomputable section
namespace Marton

/-- Lemma 4.3, (4.5): logarithm lower bound for a positive rare bit. -/
theorem le_rarity {p : ℝ} (hp : 0 < p) {k : ℕ} (hb : p ≤ 1/2^k) : (k:ℝ) ≤ rarity p :=
  (rarity_dyadic k) ▸ rarity_anti hp hb

/-- Lemma 4.3, (4.5): complementary direction for a dyadic lower endpoint. -/
theorem rarity_le {p : ℝ} {k : ℕ} (hb : 1/2^k ≤ p) : rarity p ≤ (k:ℝ) :=
  (rarity_anti (by positivity) hb).trans_eq (rarity_dyadic k)

/-- Lemma 4.3, (4.5): estimate on the first segment. -/
theorem excess_half_small {p : ℝ} (hp : p ∈ halfRange) (ht : p ≤ 1/64) :
    excess p ≤ 1/2*h p*deficit p := by
  rcases hp.1.eq_or_lt with he|he
  · simp [← he, excess, star]
  have hu : h p ≤ 15/128 := by
    have hb := h_dyadic hp 6 (by norm_num; exact ht) (by norm_num)
    norm_num at hb
    linarith
  have hm : 6 ≤ rarity p := by
    have hb := le_rarity he (k := 6) (by norm_num; exact ht)
    norm_num at hb
    exact hb
  have hl := rarity_mul_le hp
  have h6 : 6*p ≤ h p := (mul_le_mul_of_nonneg_right hm he.le).trans hl
  have hv : excess p ≤ 23/10*p := by
    refine (excess_near_zero hp).trans ?_
    linarith [mul_le_mul_of_nonneg_right (hl.trans hu) he.le,
      mul_le_mul_of_nonneg_right ht he.le]
  have hd : 4/5 ≤ deficit p := by unfold deficit; linarith
  exact hv.trans (by linarith [mul_le_mul h6 hd (by norm_num) (h_nonneg hp)])

/-- Lemma 4.3: bound the entropy by eight times the Bernoulli variance.
The dyadic subdivision avoids a limit of ratios at the endpoints. -/
theorem h_le_eight_var {p : ℝ} (hp : p ∈ halfRange) (ht : 1/64 ≤ p) :
    h p ≤ 8*p*(1-p) := by
  have hh := h_upper hp
  rcases le_total p (1/16) with ha|ha
  · have hm := rarity_le (p := p) (k := 6) (by norm_num; exact ht)
    norm_num at hm
    linarith [mul_le_mul_of_nonneg_right hm hp.1, mul_le_mul_of_nonneg_right ha hp.1]
  rcases le_total p (1/4) with hb|hb
  · have hm := rarity_le (p := p) (k := 4) (by norm_num; exact ha)
    norm_num at hm
    linarith [mul_le_mul_of_nonneg_right hm hp.1, mul_le_mul_of_nonneg_right hb hp.1, hp.1]
  exact (h_mem (half_unit hp)).2.trans
    (by linarith [mul_le_mul hb (show 1/2 ≤ 1-p by linarith [hp.2]) (by norm_num) hp.1])

/-- Lemma 4.3: the diagonal bound valid on the entire half interval. -/
theorem excess_half {p : ℝ} (hp : p ∈ halfRange) : excess p ≤ 1/2*h p*deficit p := by
  rcases le_total p (1/64) with ht|ht
  · exact excess_half_small hp ht
  refine (excess_le_bias hp).trans (mul_le_mul_of_nonneg_right ?_ (deficit_nonneg hp))
  unfold deficit
  linarith [h_le_eight_var hp ht]

/-- (4.5): entropy gain of the XOR of two identically distributed bits. -/
theorem entropy_xor_half {p : ℝ} (hp : p ∈ halfRange) :
    1/2*h p*(1-h p) ≤ h (2*p*(1-p)) - h p := by
  have he := excess_half hp
  unfold excess deficit at he
  rw [show 2*p*(1-p) = star p p by unfold star; ring]
  linarith

/-- Lemma 4.3, (4.4): mean, variance, and the upper bound using only §4
estimates. The covariance inequality applies directly to the random bit law. -/
theorem fluctuation : Fluctuation := by
  intro n p
  refine ⟨(expected_size p.bitH_mem).trans p.sum_bitH, ?_, ?_⟩
  · rw [← p.sum_bitH]
    exact variance_size p.bitH_mem
  · have hmix (i : Fin n) : p.bitH i + 1/2*bv (p.bitH i) ≤ p.mixedBit p i := by
      have hh := p.slack_factor i (fun a => 1/2*h a) deficit
        (fun a ha => mul_nonneg (by norm_num) (h_nonneg ha))
        (fun a ha => deficit_nonneg ha) (fun _ ha => excess_half ha)
      rw [Law.avg_mul, Law.avg_h_minority, Law.avg_deficit] at hh
      unfold bv Law.slack at *
      linarith
    have he := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmix i)).trans
      (p.sum_mixedBit_le p)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Law.sum_bitH] at he
    unfold bv at he
    rw [Law.dist]
    linarith

end Marton
