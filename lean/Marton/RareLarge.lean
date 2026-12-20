import Marton.NearZero

/-! §5.3: Lemma 5.3 near zero, when s ≥ 2¹⁷ p.
The logarithmic slope estimates use only positive transition probabilities. -/
noncomputable section
namespace Marton

/-- §5.3: the specific step used near zero. -/
def rareStep (p s : ℝ) : ℝ := min (2/5) (99/100*p/s)

namespace RareBit
variable {p s : ℝ}

/-- §5.3: both transitions are admissible. -/
theorem valid (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ValidStep s p (rareStep p s) := by
  have h0 : 0 ≤ rareStep p s := le_min (by norm_num)
    (div_nonneg (mul_nonneg (by norm_num) hp.pos.le) hs.1.le)
  have hl := (le_div_iff₀ hs.1).mp (min_le_right (2/5:ℝ) (99/100*p/s))
  have hu : rareStep p s ≤ 2/5 := min_le_left _ _
  change rareStep p s * s ≤ _ at hl
  exact ⟨h0, by linarith [hp.pos], by linarith [hp.bound, mul_nonneg hs.1.le h0]⟩

/-- §5.3: the lower transition w stays at least p/100. -/
theorem lower_pos (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    0 < p-s*rareStep p s ∧ bitSlope (p-s*rareStep p s) ≤ rarity p+7 := by
  have he := (le_div_iff₀ hs.1).mp (min_le_right (2/5:ℝ) (99/100*p/s))
  change rareStep p s * s ≤ _ at he
  have hu : p/2^7 ≤ p-s*rareStep p s := by linarith [hp.pos]
  have hd := (valid_pair ⟨hs.1.le,hs.2.le⟩ hp.mem (hp.valid hs)).1
  have h0 := hp.pos
  have h1 : rarity (p/2^7) = rarity p+7 := by
    unfold rarity lg
    rw [Real.logb_div h0.ne' (by norm_num), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
    ring
  exact ⟨lt_of_lt_of_le (by positivity) hu,
    (bitSlope_bounds hd).2.trans ((rarity_anti (by positivity) hu).trans_eq h1)⟩

/-- §5.3: the decrement in the lower branch costs at most sz(m+7). -/
theorem lower_loss (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    h p - h (p-s*rareStep p s) ≤ (rarity p+7)*(s*rareStep p s) := by
  have h0 := mul_nonneg hs.1.le (hp.valid hs).1
  have hd := (valid_pair ⟨hs.1.le,hs.2.le⟩ hp.mem (hp.valid hs)).1
  have hw := hp.lower_pos hs
  have hl := bit_slope_upper hd hp.mem hw.1 (sub_le_self _ h0)
  rw [sub_sub_cancel] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right hw.2 h0)

/-- §5.3: for a large selection frequency, the upper transition is small. -/
theorem large_transition (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : 2^17*p ≤ s) :
    rareStep p s = 99/100*p/s ∧ p+(1-s)*rareStep p s ≤ 2*p/s ∧
    2*p/s ≤ 1/2^16 := by
  have hu : rareStep p s = 99/100*p/s := min_eq_right
    ((div_le_iff₀ hs.1).mpr (by linarith [hp.pos]))
  rw [hu]
  refine ⟨rfl,?_, (div_le_iff₀ hs.1).mpr (by linarith)⟩
  rw [le_div_iff₀ hs.1, add_mul, mul_assoc, div_mul_cancel₀ _ hs.1.ne']
  linarith [mul_le_mul_of_nonneg_left hs.2.le hp.pos.le,hp.pos]

/-- §5.3: the derivative at the upper transition and the weighted loss of slope. -/
theorem large_slope (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : 2^17*p ≤ s) :
    let u := p+(1-s)*rareStep p s
    15 ≤ bitSlope u ∧ s*(rarity p+7-bitSlope u) ≤ 9 := by
  let u := p+(1-s)*rareStep p s
  have hv := hp.valid hs
  have hu : 0 < u := add_pos_of_pos_of_nonneg hp.pos
    (mul_nonneg (sub_nonneg.mpr hs.2.le) hv.1)
  have hm : rarity u - 1 ≤ bitSlope u :=
    (bitSlope_bounds (valid_pair ⟨hs.1.le,hs.2.le⟩ hp.mem hv).2).1
  obtain ⟨_, h1,h2⟩ := hp.large_transition hs ht
  have h16 : 16 ≤ rarity u := by simpa using le_rarity hu (h1.trans h2)
  have hr : rarity (2*p/s) = rarity p - 1 - rarity s := by
    unfold rarity lg
    rw [Real.logb_div (mul_pos (by norm_num) hp.pos).ne' hs.1.ne',
      Real.logb_mul (by norm_num) hp.pos.ne', Real.logb_self_eq_one (by norm_num)]
    ring
  have hdiff : rarity p+7-bitSlope u ≤ 9+rarity s := by
    have hh : rarity (2*p/s) ≤ rarity u := rarity_anti hu h1
    linarith
  refine ⟨by change 15 ≤ bitSlope u; linarith, ?_⟩
  exact (mul_le_mul_of_nonneg_left hdiff hs.1.le).trans (by linarith [rarity_weight hs,hs.2])

/-- §5.3: G ≥ 3.96 z by the two endpoint slopes of h. -/
theorem large_gain (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : 2^17*p ≤ s) : 396/100*rareStep p s ≤ boost s p (rareStep p s) := by
  let z := rareStep p s
  let u := p+(1-s)*z
  have hv := hp.valid hs
  have hu : u ∈ halfRange := (valid_pair ⟨hs.1.le,hs.2.le⟩ hp.mem hv).2
  have hpu : p ≤ u := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs.2.le) hv.1)
  have hb : bitSlope u * z ≤ (h u - h p)/(1-s) := by
    rw [le_div_iff₀ (sub_pos.mpr hs.2)]
    refine le_trans (le_of_eq ?_) (bit_slope_lower hp.mem hu (hp.pos.trans_le hpu) hpu)
    unfold u
    ring
  have hw : 396/100 ≤ (alpha+(1-alpha)*s)*bitSlope u - (1-alpha)*(rarity p+7)*s := by
    have hl : 15 ≤ bitSlope u ∧ s*(rarity p+7-bitSlope u) ≤ 9 := hp.large_slope hs ht
    unfold alpha
    linarith [hl.1,hl.2]
  refine (mul_le_mul_of_nonneg_right hw hv.1).trans ?_
  rw [sub_mul, mul_assoc (alpha+_), mul_assoc ((1-alpha)*_), mul_assoc (1-alpha), boost]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hb (by unfold alpha; linarith [hs.1]))
    (mul_le_mul_of_nonneg_left (hp.lower_loss hs) (by unfold alpha; norm_num))

/-- (5.4): the large s case at zero. -/
theorem boost_large (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : 2^17*p ≤ s) : BoostAt p s := by
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hc : 54/100*s ≤ cost s p := by linarith [hp.cost_lower hs',hp.pos]
  have he := mul_le_mul hc (hp.large_gain hs ht) (mul_nonneg (by norm_num) (hp.valid hs).1)
    (cost_nonneg hs' hp.mem)
  refine ⟨_,hp.valid hs,hp.excess_le.trans (le_trans ?_ he)⟩
  have he' : s*rareStep p s = 99/100*p := by
    rw [(hp.large_transition hs ht).1,mul_div_cancel₀ _ hs.1.ne']
  linarith [hp.pos]

end RareBit
end Marton
