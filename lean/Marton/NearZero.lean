import Marton.NearHalf

/-! Lemma 5.3 for 0 < p ≤ 2⁻³². Uniform estimates valid before splitting s. -/
noncomputable section
namespace Marton

/-- §5.3: positive rare bit, with the exact cutoff from the paper. -/
structure RareBit (p : ℝ) : Prop where
  pos : 0 < p
  bound : p ≤ 1/2^32

namespace RareBit
variable {p s : ℝ}

/-- §5.3: the rare bit lies in the increasing half. -/
theorem mem (hp : RareBit p) : p ∈ halfRange :=
  ⟨hp.pos.le, hp.bound.trans (by norm_num)⟩

/-- §5.3: m ≥ 32. -/
theorem m_lower (hp : RareBit p) : 32 ≤ rarity p := by
  simpa using le_rarity hp.pos hp.bound

/-- §5.3: smallness of h independent of m. -/
theorem h_upper_dyadic (hp : RareBit p) : h p ≤ 67/2/2^32 := by
  have he := h_dyadic hp.mem 32 hp.bound (by norm_num)
  norm_num at he ⊢
  exact he

/-- §5.3: lower bound used by both scalar estimates. -/
theorem h_lower_dyadic (hp : RareBit p) : 32*p ≤ h p :=
  (mul_le_mul_of_nonneg_right hp.m_lower hp.pos.le).trans (rarity_mul_le hp.mem)

/-- §5.3: v ≤ 2.001 p. -/
theorem excess_le (hp : RareBit p) : excess p ≤ 2001/1000*p := by
  refine (excess_near_zero hp.mem).trans ?_
  have hu := (rarity_mul_le hp.mem).trans hp.h_upper_dyadic
  linarith [mul_le_mul_of_nonneg_right hu hp.pos.le,
    mul_le_mul_of_nonneg_right hp.bound hp.pos.le, hp.pos]

/-- (5.3): both upper bounds for a rare bit. -/
theorem small (hp : RareBit p) : SmallAt p := by
  have hd : 999/1000 ≤ deficit p := by unfold deficit; linarith [hp.h_upper_dyadic]
  refine hp.excess_le.trans (le_min ?_ ?_)
  · linarith [hp.pos, mul_le_mul hp.h_lower_dyadic hd (by norm_num) (h_nonneg hp.mem)]
  · have hs := pow_le_pow_left₀ (by norm_num) hd 2
    linarith [hp.pos, mul_le_mul hp.h_lower_dyadic hs (by norm_num) (h_nonneg hp.mem)]

/-- (5.4): the paper's stronger lower bound for W holds for all s at this cutoff. -/
theorem cost_le (hp : RareBit p) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    44/100*(rarity p*p) + 54/100*s ≤ cost s p := by
  have hh : h p ≤ 1/1000 := by linarith [hp.h_upper_dyadic]
  have hu := mul_le_mul_of_nonneg_left hh hs.1
  unfold cost lam
  linarith [rarity_mul_le hp.mem, h_nonneg hp.mem, sq_nonneg s, hs.1]

/-- (5.4): weaker form choosing m = 32. -/
theorem cost_lower (hp : RareBit p) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    44/100*32*p + 54/100*s ≤ cost s p := by
  linarith [hp.cost_le hs, mul_le_mul_of_nonneg_right hp.m_lower hp.pos.le]

end RareBit

/-- §5.3: logarithmic slope in bits. -/
def bitSlope (x : ℝ) := lg (1-x) - lg x

/-- §5.3: derivative in the interior of the unit interval. -/
theorem h_has_deriv {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt h (bitSlope p) p := by
  unfold h bitSlope lg Real.logb
  rw [← sub_div]
  exact (Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne).div_const _

/-- §5.3: the secant dominates the derivative at the right endpoint. -/
theorem bit_slope_lower {a b : ℝ} (ha : a ∈ halfRange) (hb : b ∈ halfRange)
    (hp : 0 < b) (hab : a ≤ b) : bitSlope b * (b-a) ≤ h b - h a := by
  rcases hab.eq_or_lt with he|he
  · simp [he]
  have hd := h_has_deriv (show b ∈ Set.Ioo (0:ℝ) 1 from ⟨hp, by linarith [hb.2]⟩)
  have hs := h_concave.deriv_le_slope (half_unit ha) (half_unit hb) he hd.differentiableAt
  rwa [hd.deriv, slope_def_field, le_div_iff₀ (sub_pos.mpr he)] at hs

/-- §5.3: the secant is bounded by the derivative at the left endpoint. -/
theorem bit_slope_upper {a b : ℝ} (ha : a ∈ halfRange) (hb : b ∈ halfRange)
    (hp : 0 < a) (hab : a ≤ b) : h b - h a ≤ bitSlope a * (b-a) := by
  rcases hab.eq_or_lt with he|he
  · simp [he]
  have hd := h_has_deriv (show a ∈ Set.Ioo (0:ℝ) 1 from ⟨hp, by linarith [ha.2]⟩)
  have hs := h_concave.slope_le_deriv (half_unit ha) (half_unit hb) he hd.differentiableAt
  rwa [hd.deriv, slope_def_field, div_le_iff₀ (sub_pos.mpr he)] at hs

/-- §5.3: compare h' with m up to one bit. -/
theorem bitSlope_bounds {p : ℝ} (hp : p ∈ halfRange) :
    rarity p - 1 ≤ bitSlope p ∧ bitSlope p ≤ rarity p := by
  have hl : lg (1/2) ≤ lg (1-p) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [hp.2])
  have hh : lg (1-p) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (by linarith [hp.2]) (by linarith [hp.1])
  have h1 : rarity (1/2) = 1 := by simpa using rarity_dyadic 1
  unfold rarity at h1
  unfold bitSlope rarity
  constructor <;> linarith

/-- §5.3: the variation of log(1/s) is bounded by its tangent at s=1. -/
theorem rarity_weight {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    s*rarity s ≤ 3/2*(1-s) := by
  have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr hs.1)
  rw [Real.log_inv] at hb
  have hc := mul_le_mul_of_nonneg_left hb hs.1.le
  rw [mul_sub, mul_inv_cancel₀ hs.1.ne'] at hc
  rw [rarity, lg, Real.logb, ← neg_div, ← mul_div_assoc, div_le_iff₀ log_two_pos]
  linarith [mul_le_mul_of_nonneg_right ln2_lower.le (sub_nonneg.mpr hs.2.le),hs.2]

end Marton
