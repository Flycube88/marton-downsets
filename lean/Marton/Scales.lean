import Marton.VolumeTail

/-! Theorem 3.2: an auxiliary window of length m²⌈log₂ m⌉² is much
longer than the small radius and still short enough for uniform layer comparisons. -/
noncomputable section
open Filter
open scoped Topology
namespace Marton

/-- Theorem 3.2: the auxiliary number of layers. -/
def window (m : ℕ) := smallRadius m * Nat.clog 2 m

/-- Theorem 3.2: explicit sufficient size conditions. -/
def LargeScale (m : ℕ) : Prop :=
  4 ≤ m ∧ 4 ≤ Nat.clog 2 m ∧ 64*(Nat.clog 2 m)^4 ≤ m

/-- Theorem 3.2: the ceiling binary logarithm tends to infinity. -/
theorem clog_top : Tendsto (Nat.clog 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_gt_atTop (2^k : ℕ)] with m hm
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hm).le

/-- Theorem 3.2: polynomial logarithmic factors are sublinear. -/
theorem eventually_clog_power (c d : ℕ) : ∀ᶠ m : ℕ in atTop, c*(Nat.clog 2 m)^d ≤ m := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)).comp clog_top
  have hu := ht.const_mul ((2:ℝ)*c)
  rw [mul_zero] at hu
  filter_upwards [hu.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (2:ℕ)]
    with m hm hm2
  let j := Nat.clog 2 m
  have hj : 0 < j := Nat.clog_pos (by decide) hm2
  change (2:ℝ)*c*((j:ℝ)^d/2^j) < 1 at hm
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity),one_mul] at hm
  have he : 2*c*j^d < 2^j := by exact_mod_cast hm
  have hp : 2^j.pred < m := Nat.pow_pred_clog_lt_self (by decide) hm2
  have hv : (2:ℕ)^j = 2^j.pred * 2 := by
    rw [← pow_succ,show j.pred+1 = j from Nat.succ_pred_eq_of_pos hj]
  rw [hv,mul_assoc] at he
  change c*j^d ≤ m
  omega

/-- Theorem 3.2: the simultaneous size conditions hold eventually. -/
theorem eventually_scale : ∀ᶠ m : ℕ in atTop, LargeScale m := by
  filter_upwards [eventually_ge_atTop (4:ℕ),clog_top.eventually (eventually_ge_atTop 4),
    eventually_clog_power 64 4] with m hm hc he
  exact ⟨hm,hc,he⟩

variable {m : ℕ}

/-- Theorem 3.2: exact dimension identity controlling the comparison window. -/
theorem LargeScale.dimension (h : LargeScale m) :
    1024*m*(window m)^2 ≤ headSize m := by
  unfold window smallRadius headSize
  calc
    _ = 16*m^5 * (64*(Nat.clog 2 m)^4) := by ring
    _ ≤ 16*m^5*m := Nat.mul_le_mul_left _ h.2.2
    _ = _ := by ring

/-- Theorem 3.2: the auxiliary window and the small radius dominate m. -/
theorem LargeScale.radii (h : LargeScale m) :
    2*m+1 ≤ smallRadius m ∧ smallRadius m ≤ window m := by
  have ha := h.1
  have he := h.2.1
  have hf : 1 ≤ Nat.clog 2 m := by omega
  have hs : m^2 ≤ smallRadius m := by
    simpa [smallRadius] using Nat.mul_le_mul_left (m^2) hf
  exact ⟨le_trans (by nlinarith) hs,by simpa [window] using Nat.mul_le_mul_left (smallRadius m) hf⟩

/-- Theorem 3.2: basic consequences involving only linear inequalities. -/
theorem LargeScale.sizes (h : LargeScale m) :
    4 ≤ m ∧ m ≤ smallRadius m ∧ smallRadius m ≤ window m ∧
    1024*window m ≤ headSize m ∧ 1024*(window m)^2 ≤ headSize m := by
  obtain ⟨hr,hw⟩ := h.radii
  have hm := h.1
  have h0 : 1 ≤ m := by omega
  have hn : 1024*(window m)^2 ≤ headSize m := by
    refine le_trans ?_ h.dimension
    exact Nat.mul_le_mul_right _ (by omega)
  have hp := Nat.mul_le_mul_left 1024 (Nat.le_self_pow (by decide : 2 ≠ 0) (window m))
  exact ⟨hm,by omega,hw,hp.trans hn,hn⟩

end Marton
