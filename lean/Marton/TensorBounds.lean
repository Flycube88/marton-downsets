import Marton.TensorRounding

/-! Theorem 2.1: uniform finite-copy errors in both limits. -/
noncomputable section
namespace Marton
variable {n : ℕ} {A : Family n} {t a x : ℝ}

/-- (2.2)–(2.3): loss in a supporting line of slope between zero and one. -/
theorem rounding_loss (ha : a ∈ Set.Icc (0:ℝ) 1) (hx : x ≤ t) (hn : t-x ≤ n) :
    a*(t-x) ≤ n := (mul_le_of_le_one_left (sub_nonneg.mpr hx) ha.2).trans hn

/-- (2.2): the peak cost of every tensor power is between jD and jD+n. -/
theorem tensor_peak_bounds (ha : A.Nonempty) (j : ℕ) :
    j*denseCost A ≤ peakCost (tensor A j) ∧
    peakCost (tensor A j) ≤ j*denseCost A+n := by
  obtain ⟨u,a,h⟩ := (b_unit ha).contact (lg_card_mem ha)
  rw [h.dense]
  constructor
  · obtain ⟨k,hk,he⟩ := (peak_minimum (tensor A j)).1
    rw [he,tensor_log]
    have hm := (b_powers ha).major h j k hk
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (j*lg A.card) (k:ℝ))
      (sub_nonneg.mpr h.slope.2)
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (j*lg A.card) (k:ℝ)) h.slope.1
    linarith
  · obtain ⟨k,hk,hl,hu,hb⟩ := (b_powers ha).round h j
    refine le_trans (peak_le _ hk) ?_
    rw [tensor_log,max_eq_left hl]
    linarith [rounding_loss h.slope hl hu]

/-- (2.3): the logarithmic covering number is between jR and jR+n.
The rounded dimension is valid for the integer budget. -/
theorem tensor_cover_bounds (ha : A.Nonempty) (j : ℕ) :
    j*tensorRate A ≤ lg (coverNumber (tensor A j)) ∧
    lg (coverNumber (tensor A j)) ≤ j*tensorRate A+n := by
  obtain ⟨v,c,h⟩ := (neg_q_unit ha).contact (lg_card_mem ha)
  have hn := tensor_nonempty ha j
  have hk := (budget hn).2.2
  rw [h.rate,cover_profile hn]
  constructor
  · have hl : (Nat.log 2 (tensor A j).card:ℝ) ≤ j*lg A.card := by
      rw [← tensor_log,← floor_lg_card]
      exact Nat.floor_le (lg_card_mem hn).1
    have hh := (q_powers ha).major h j _ hk
    linarith [mul_le_mul_of_nonneg_left hl h.slope.1]
  · obtain ⟨d,_,hl,hu,hd⟩ := (q_powers ha).round h j
    have he : d ≤ Nat.log 2 (tensor A j).card := by
      rw [tensor_budget]
      exact Nat.le_floor hl
    have hm := (neg_q_unit hn _ _ he hk).1
    linarith [rounding_loss h.slope hl hu]

end Marton
