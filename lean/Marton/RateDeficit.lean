import Marton.LogLimits

/-! Theorem 3.2: control the additive tensor loss and prove the uniform
quotient assertion. -/
noncomputable section
open Filter
open scoped Topology
namespace Marton

/-- (3.3): the error D₀²/r vanishes because r/m² tends to infinity. -/
theorem rate_error_limit :
    Tendsto (fun m : ℕ => exampleGap m ^ 2 / smallRadius m) atTop (𝓝 0) := by
  have ht := (gap_slope.pow 2).div_atTop (tendsto_natCast_atTop_atTop.comp clog_top)
  refine ht.congr ?_
  intro m
  change (exampleGap m / m)^2 / (Nat.clog 2 m:ℝ) = exampleGap m^2 / smallRadius m
  rw [div_pow,← div_mul_eq_div_div,smallRadius,Nat.cast_mul,Nat.cast_pow]

/-- (3.3): apply the low-rank affine bound to the actual sequence. -/
theorem example_rate_bounds (m : ℕ) (hm : LargeScale m) :
    exampleGap m - exampleGap m^2/smallRadius m ≤ tensorRate (exampleFamily m) ∧
    tensorRate (exampleFamily m) ≤ exampleGap m := by
  have hr : 1 ≤ smallRadius m := by have := hm.radii.1; omega
  have ha : ball (headSize m+m) (smallRadius m) ⊆ exampleFamily m := ball_subset_twoBalls _ _ _ _
  have he := ball_rate_lower hr ha
  change (1-exampleGap m/smallRadius m)*exampleGap m ≤ tensorRate (exampleFamily m) at he
  refine ⟨?_,rate_le_gap (example_nonempty m)⟩
  rw [sub_mul,one_mul,div_mul_eq_mul_div,← sq] at he
  exact he

/-- Theorem 3.2, (3.3): R(A_m) = 2m + o(1), with vanishing additive error. -/
theorem rate_limit :
    Tendsto (fun m : ℕ => tensorRate (exampleFamily m) - 2*m) atTop (𝓝 0) := by
  have hl := gap_limit.sub rate_error_limit
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl gap_limit ?_ ?_
  · filter_upwards [eventually_scale] with m h
    linarith [(example_rate_bounds m h).1]
  · filter_upwards [eventually_scale] with m h
    exact sub_le_sub (example_rate_bounds m h).2 le_rfl

/-- Theorem 3.2: c log K + D₀ fits within the small radius for every
fixed real c, eventually in m. -/
theorem low_rank_budget (c : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      c*lg (doubling (exampleFamily m)) + exampleGap m ≤ smallRadius m := by
  have ht := (log_doubling_slope.const_mul c).add gap_slope
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_lt_const (by linarith : c*1+2 < c+3),
    hm.eventually_ge_atTop (c+3),eventually_scale] with m h1 h2 h3
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (by have := h3.1; omega)
  have hs : (m:ℝ)^2 ≤ smallRadius m := by
    have hn : m^2 ≤ smallRadius m := Nat.le_mul_of_pos_right _
      (show 0 < Nat.clog 2 m by have := h3.2.1; omega)
    exact_mod_cast hn
  change c*(lg (doubling (exampleFamily m))/m)+exampleGap m/m < c+3 at h1
  rw [← mul_div_assoc,← add_div] at h1
  have he := (div_le_iff₀ hp).mp (h1.le.trans h2)
  exact he.trans (by rw [← sq]; exact hs)

/-- Theorem 3.2: full image in every quotient having at most K^c occupied classes. -/
theorem example_saturation (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ H : AddSubgroup (F2 (headSize m + m)),
      (projCount (exampleFamily m) H : ℝ) ≤ doubling (exampleFamily m) ^ c →
      FullImage (exampleFamily m) H := by
  filter_upwards [low_rank_budget c] with m hm
  intro H hh
  have hp : (0:ℝ) < projCount (exampleFamily m) H :=
    Nat.cast_pos.mpr (projCount_pos (example_nonempty m) H)
  have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hp hh
  rw [Real.logb_rpow_eq_mul_logb_of_pos (doubling_pos (example_nonempty m))] at he
  exact ball_full_of_log (r := smallRadius m) (ball_subset_twoBalls _ _ _ _) H
    ((add_le_add_right he _).trans hm)

end Marton
