import Marton.LayerMass

/-! Proposition 3.4 and Theorem 3.2: two-sided volume estimates in bits. -/
noncomputable section
open Finset
namespace Marton
variable {n r : ℕ} {p : ℝ}

/-- (3.6): the last layer is included in the volume. -/
theorem choose_le_volume (n r : ℕ) : n.choose r ≤ volume n r :=
  single_le_sum (f := Nat.choose n) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _))

/-- (3.6): the total mass dominates volume times boundary word mass. -/
theorem volume_mass_upper (hp : 0 < p) (hq : p ≤ 1/2) (hr : r ≤ n) :
    wordMass n p r * volume n r ≤ 1 := by
  rw [volume,Nat.cast_sum,mul_sum]
  refine le_trans (b := ∑ k ∈ range (r+1), layerMass n p k) (sum_le_sum ?_) ?_
  · intro k hk
    exact mul_le_mul_of_nonneg_right
      (wordMass_anti hp hq (Nat.le_of_lt_succ (mem_range.mp hk)) hr) (Nat.cast_nonneg _)
  · rw [← sum_layerMass n p]
    refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) ?_
    exact fun k _ _ => mul_nonneg (wordMass_pos hp (by linarith) _ _).le (Nat.cast_nonneg _)

/-- (3.6): at least 1/(n+1) of the mass lies on the modal layer. -/
theorem volume_mass_lower (hp : 0 < p) (hq : p < 1) (he : n*p = (r:ℝ)) (hr : r ≤ n) :
    1 ≤ ((n:ℝ)+1) * (wordMass n p r * volume n r) := by
  refine (sum_layerMass n p).symm.le.trans ?_
  refine le_trans (b := ∑ _ ∈ range (n+1), layerMass n p r) (sum_le_sum ?_) ?_
  · intro k hk
    exact layerMass_mode hp hq he hr (Nat.le_of_lt_succ (mem_range.mp hk))
  · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,layerMass]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (choose_le_volume n r)) (wordMass_pos hp hq _ _).le) (by positivity)

/-- (3.6): per-word information on the selected layer is exactly n h(p). -/
theorem wordMass_log (hp : 0 < p) (hq : p < 1) (he : n*p = (r:ℝ)) (hr : r ≤ n) :
    lg (wordMass n p r) = -(n*h p) := by
  have ht : 0 < 1-p := by linarith
  unfold wordMass
  rw [lg,Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Nat.cast_sub hr,h_expansion,← he]
  unfold rarity lg
  ring

/-- (3.6): both estimates on the logarithmic scale for positive small radii. -/
theorem ball_log_interior (hp : 0 < p) (hq : p ≤ 1/2) (he : n*p = (r:ℝ)) (hr : r ≤ n) :
    n*h p - lg (↑n+1) ≤ lg (volume n r) ∧ lg (volume n r) ≤ n*h p := by
  have hq' : p < 1 := by linarith
  have hw := wordMass_pos hp hq' n r
  have hv : (0:ℝ) < volume n r := Nat.cast_pos.mpr (volume_pos _ _)
  have hu := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (mul_pos hw hv) (volume_mass_upper hp hq hr)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) zero_lt_one
    (volume_mass_lower hp hq' he hr)
  rw [Real.logb_one,Real.logb_mul (by positivity) (mul_pos hw hv).ne'] at hl
  rw [Real.logb_one] at hu
  rw [Real.logb_mul hw.ne' hv.ne',show Real.logb 2 (wordMass n p r) = -(n*h p)
    from wordMass_log hp hq' he hr] at hu
  rw [Real.logb_mul hw.ne' hv.ne',show Real.logb 2 (wordMass n p r) = -(n*h p)
    from wordMass_log hp hq' he hr] at hl
  unfold lg at *
  constructor <;> linarith

end Marton
