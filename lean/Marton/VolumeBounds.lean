import Marton.BallEntropy

/-! Proposition 3.4, (3.6), including the center, zero and radii above n. -/
noncomputable section
namespace Marton
variable {n r : ℕ}

/-- (3.6): beyond half the radius the truncated entropy is one. -/
def cappedEntropy (x : ℝ) : ℝ := h (min x (1/2))

/-- (3.6): the zero-radius ball has one word. -/
@[simp] theorem volume_zero (n : ℕ) : volume n 0 = 1 := by simp [volume]

/-- (3.6): a ball containing the middle layer has at least half the cube. -/
theorem volume_half (hr : n ≤ 2*r) : 2^n ≤ volume n r * 2 := by
  rcases le_or_gt n r with he|he
  · have hh := volume_mono n he
    rw [volume_self] at hh
    omega
  · have hv := volume_complement (n := n) (r := r) (s := n-r-1) (by omega)
    have hm := volume_mono n (show n-r-1 ≤ r by omega)
    omega

/-- (3.6): logarithmic estimates beyond the middle. -/
theorem log_volume_half (hr : n ≤ 2*r) :
    (n:ℝ)-1 ≤ lg (volume n r) ∧ lg (volume n r) ≤ n := by
  have hl := lg_mono_nat (by positivity) (volume_half hr)
  rw [lg_two_pow,lg_nat_mul (volume_pos _ _) (by decide),show lg (↑(2:ℕ)) = 1 by simp [lg]] at hl
  exact ⟨by linarith,(lg_mono_nat (volume_pos _ _) (volume_le _ _)).trans_eq (lg_two_pow _)⟩

/-- (3.6): a bound by the bit length of n+1 at every positive dimension. -/
theorem overhead_one (hn : 1 ≤ n) : 1 ≤ lg ((n:ℝ)+1) := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ n+1 by linarith)
  simpa [lg] using he

/-- (3.6): the two estimates on the logarithmic scale up to the middle. -/
theorem log_volume_small (hn : 1 ≤ n) (hr : 2*r ≤ n) :
    n*h ((r:ℝ)/n) - lg (↑n+1) ≤ lg (volume n r) ∧ lg (volume n r) ≤ n*h ((r:ℝ)/n) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  by_cases h0 : r = 0
  · subst r
    have hh : 0 ≤ lg (↑n+1) := zero_le_one.trans (overhead_one hn)
    simpa [lg] using hh
  · have he : (2:ℝ)*r ≤ n := by exact_mod_cast hr
    refine ball_log_interior (by positivity) ((div_le_iff₀ hn').mpr (by linarith)) ?_ (by omega)
    rw [mul_div_cancel₀ _ hn'.ne']

/-- Proposition 3.4, (3.6): all radii, using h_* evaluated at i/b. -/
theorem log_volume_bounds (hn : 1 ≤ n) (r : ℕ) :
    n*cappedEntropy ((r:ℝ)/n) - lg (↑n+1) ≤ lg (volume n r) ∧
    lg (volume n r) ≤ n*cappedEntropy ((r:ℝ)/n) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  unfold cappedEntropy
  rcases le_total (2*r) n with hl|hl
  · have he : (2:ℝ)*r ≤ n := by exact_mod_cast hl
    rw [min_eq_left ((div_le_iff₀ hn').mpr (by linarith))]
    exact log_volume_small hn hl
  · have he : (n:ℝ) ≤ 2*r := by exact_mod_cast hl
    rw [min_eq_right ((le_div_iff₀ hn').mpr (by linarith)),h_half,mul_one]
    obtain ⟨ha,hb⟩ := log_volume_half hl
    exact ⟨by linarith [overhead_one hn],hb⟩

/-- Proposition 3.4, (3.6): the original exponential form. -/
theorem volume_bounds (hn : 1 ≤ n) (r : ℕ) :
    (2:ℝ)^(n*cappedEntropy ((r:ℝ)/n))/((n:ℝ)+1) ≤ volume n r ∧
    (volume n r : ℝ) ≤ (2:ℝ)^(n*cappedEntropy ((r:ℝ)/n)) := by
  obtain ⟨hl,hu⟩ := log_volume_bounds hn r
  have hv : (0:ℝ) < volume n r := Nat.cast_pos.mpr (volume_pos n r)
  refine ⟨?_,(Real.logb_le_iff_le_rpow (by norm_num) hv).mp hu⟩
  have hh := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hv).mp hl
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),lg,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hh
  exact hh

end Marton
