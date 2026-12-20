import Marton.TensorBounds

/-! Theorem 2.1, including both limits and the exact single-copy identity. -/
noncomputable section
open Filter
open scoped Topology
namespace Marton

/-- (2.2)–(2.3): a bounded additive error vanishes after normalization. -/
theorem tendsto_linear_error {f : ℕ → ℝ} {r d : ℝ}
    (h : ∀ j : ℕ, j*r ≤ f j ∧ f j ≤ j*r+d) :
    Tendsto (fun j : ℕ => f j / j) atTop (𝓝 r) := by
  have ht : Tendsto (fun j : ℕ => r + d/j) atTop (𝓝 r) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := r)).add
      ((tendsto_const_nhds (x := d)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    exact (le_div_iff₀ (Nat.cast_pos.mpr hj : (0:ℝ) < j)).mpr (by linarith [(h j).1])
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    have he : (0:ℝ) < j := Nat.cast_pos.mpr hj
    apply (div_le_iff₀ he).mpr
    rw [add_mul,div_mul_cancel₀ _ he.ne']
    linarith [(h j).2]

/-- Theorem 2.1, (2.2): convergence of the minimum peak cost. -/
theorem peak_limit {n : ℕ} {A : Family n} (ha : A.Nonempty) :
    Tendsto (fun j : ℕ => peakCost (tensor A j) / j) atTop (𝓝 (denseCost A)) :=
  tendsto_linear_error (tensor_peak_bounds ha)

/-- Theorem 2.1, (2.3): the convex-envelope value is the actual limit of
the normalized logarithmic covering numbers. -/
theorem cover_limit {n : ℕ} {A : Family n} (ha : A.Nonempty) :
    Tendsto (fun j : ℕ => lg (coverNumber (tensor A j)) / j) atTop (𝓝 (tensorRate A)) :=
  tendsto_linear_error (tensor_cover_bounds ha)

/-- Theorem 2.1, (2.2)–(2.4): both tensor limits and all finite statements. -/
theorem hull_limits : HullLimits := by
  intro n A ha
  exact ⟨peak_limit ha,dense_eq ha,cover_limit ha,(dense_rate_bounds ha).1,
    (dense_rate_bounds ha).2,fun _ hk => slack_interval ha hk,cover_slack ha⟩

end Marton
