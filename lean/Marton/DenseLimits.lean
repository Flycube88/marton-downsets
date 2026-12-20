import Marton.HeadDirection

/-! The paragraph after Example 3.3 and the lower bounds in (1.1). -/
noncomputable section
open Filter
open scoped Topology
namespace Marton

/-- (1.1) and §3: L is asymptotic to m, so either normalizer gives the same limit. -/
theorem normalize_by_log {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun m : ℕ => f m / m) atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => f m / lg (doubling (exampleFamily m))) atTop (𝓝 a) := by
  have ht := h.div log_doubling_slope one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact div_div_div_cancel_right₀ (Nat.cast_pos.mpr hm : (0:ℝ) < m).ne' _ _

/-- (1.1): the single-copy ratio tends to two along SMDs. -/
theorem cover_ratio_limit :
    Tendsto (fun m : ℕ => lg (coverNumber (exampleFamily m))/lg (doubling (exampleFamily m)))
      atTop (𝓝 2) := normalize_by_log (normalized_slope log_cover_limit)

/-- (1.1): the tensor ratio tends to two along the same SMDs. -/
theorem rate_ratio_limit :
    Tendsto (fun m : ℕ => tensorRate (exampleFamily m)/lg (doubling (exampleFamily m)))
      atTop (𝓝 2) := normalize_by_log (normalized_slope rate_limit)

/-- §3: both costs are squeezed between R−L and r₊ of the head. -/
theorem squeeze_head_cost {f : ℕ → ℝ}
    (hf : ∀ m, denseCost (exampleFamily m) ≤ f m ∧ f m ≤ peakCost (exampleFamily m)) :
    Tendsto (fun m : ℕ => f m / lg (doubling (exampleFamily m))) atTop (𝓝 1) := by
  have hl := rate_ratio_limit.sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [show (2:ℝ)-1 = 1 by norm_num] at hl
  have hu : Tendsto (fun m : ℕ =>
      rPlus (exampleFamily m) (headDirection m) / lg (doubling (exampleFamily m))) atTop (𝓝 1) :=
    normalize_by_log (normalized_slope (c := 0) (by simpa using head_plus_limit))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [doubling_top.eventually_gt_atTop 1] with m hm
    have hp : 0 < lg (doubling (exampleFamily m)) := Real.logb_pos (by norm_num) hm
    have he := (dense_rate_bounds (example_nonempty m)).2
    change tensorRate (exampleFamily m) / lg (doubling (exampleFamily m)) - 1 ≤ _
    rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith [(hf m).1]
  · filter_upwards [eventually_scale] with m hm
    exact div_le_div_of_nonneg_right ((hf m).2.trans hm.peak)
      (Real.logb_nonneg (by norm_num) (one_le_doubling (example_nonempty m)))

/-- §3: D/L tends to one. -/
theorem dense_ratio_limit :
    Tendsto (fun m : ℕ => denseCost (exampleFamily m)/lg (doubling (exampleFamily m)))
      atTop (𝓝 1) := squeeze_head_cost fun m => ⟨le_rfl,dense_le_peak (example_nonempty m)⟩

/-- §3: P/L tends to one. -/
theorem peak_ratio_limit :
    Tendsto (fun m : ℕ => peakCost (exampleFamily m)/lg (doubling (exampleFamily m)))
      atTop (𝓝 1) := squeeze_head_cost fun m => ⟨dense_le_peak (example_nonempty m),le_rfl⟩

/-- §3: (R−D)/L tends to one. -/
theorem difference_ratio_limit :
    Tendsto (fun m : ℕ => (tensorRate (exampleFamily m)-denseCost (exampleFamily m)) /
      lg (doubling (exampleFamily m))) atTop (𝓝 1) := by
  simpa only [sub_div,show (2:ℝ)-1 = 1 by norm_num] using rate_ratio_limit.sub dense_ratio_limit

/-- §3: sharp coefficient of L when the coefficient of D is fixed at one. -/
theorem loss_coefficient_optimal (c : ℝ) (h : ∀ n (A : Family n), A.Nonempty →
    IsShiftMinimalDownset A → tensorRate A ≤ denseCost A + c*lg (doubling A)) : 1 ≤ c := by
  apply le_of_tendsto difference_ratio_limit
  filter_upwards [doubling_top.eventually_gt_atTop 1] with m hm
  exact (div_le_iff₀ (Real.logb_pos (by norm_num : (1:ℝ)<2) hm)).mpr
    (by linarith [h _ _ (example_nonempty m) (example_smd m)])

end Marton
