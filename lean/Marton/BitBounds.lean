import Marton.DeficitBounds

/-! §4 and §5.3: entropy estimates for a rare bit, by regrouping four atoms. -/
noncomputable section
namespace Marton

/-- §5.3: the log contribution of a rare bit. For positive p this is log₂(1/p). -/
def rarity (p : ℝ) := -lg p

/-- §5.3: dyadic endpoint formula for the logarithm. -/
theorem rarity_dyadic (k : ℕ) : rarity (1/2^k) = k := by
  simp [rarity, lg, one_div, Real.logb_inv, Real.logb_pow]

/-- §5.3: antitonicity of the rarity on positive reals. -/
theorem rarity_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : rarity y ≤ rarity x :=
  neg_le_neg (Real.logb_le_logb_of_le (by norm_num) hx hxy)

/-- §5.3: formula for h with lgs, including the endpoint conventions. -/
theorem h_expansion (p : ℝ) : h p = rarity p * p + rarity (1-p) * (1-p) := by
  have he : -(1-p)*lg (1-p) + -p*lg p = h p := by simpa [lg] using entropy_split 1 p
  unfold rarity
  linarith

/-- §5.3: apply the tangent bound for ln to 1-p. -/
theorem h_lower {p : ℝ} (hp : p ∈ halfRange) :
    (rarity p + (1-p)/Real.log 2) * p ≤ h p := by
  have h1 : 0 < 1-p := by linarith [hp.2]
  have hb : p/Real.log 2 ≤ rarity (1-p) := by
    unfold rarity lg Real.logb
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos h1]) log_two_pos.le
  rw [h_expansion]
  have hc := mul_le_mul_of_nonneg_right hb h1.le
  rw [add_mul, div_mul_eq_mul_div, mul_comm (1-p) p]
  rwa [div_mul_eq_mul_div, ← add_le_add_iff_left (rarity p * p)] at hc

/-- §5.3: the simpler lower estimate used near zero. -/
theorem rarity_mul_le {p : ℝ} (hp : p ∈ halfRange) : rarity p * p ≤ h p := by
  rw [h_expansion]
  exact le_add_of_nonneg_right (mul_nonneg
    (neg_nonneg.mpr (Real.logb_nonpos (by norm_num) (by linarith [hp.2])
      (by linarith [hp.1]))) (by linarith [hp.2]))

/-- §4, §5.3: apply the tangent bound to 1/(1-p). -/
theorem h_upper {p : ℝ} (hp : p ∈ halfRange) : h p ≤ (rarity p + 3/2)*p := by
  have h1 : 0 < 1-p := by linarith [hp.2]
  have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hb
  have hc := mul_le_mul_of_nonneg_right hb h1.le
  rw [sub_mul, inv_mul_cancel₀ h1.ne'] at hc
  have hd : rarity (1-p) * (1-p) ≤ (3/2)*p := by
    rw [rarity, lg, Real.logb, ← neg_div, div_mul_eq_mul_div, div_le_iff₀ log_two_pos]
    linarith [mul_le_mul_of_nonneg_right ln2_lower.le hp.1,hp.1]
  rw [h_expansion]
  linarith

/-- §4, §5.3: upper bound uniform on the segment from zero to 2⁻ᵏ. -/
theorem h_dyadic {p : ℝ} (hp : p ∈ halfRange) (k : ℕ)
    (hu : p ≤ 1/2^k) (hk : (1:ℝ)/2^k ≤ 1/2) : h p ≤ (k+3/2:ℝ)/2^k := by
  have ht : (1:ℝ)/2^k ∈ halfRange := ⟨by positivity, hk⟩
  have he := (h_mono hp ht hu).trans (h_upper ht)
  rwa [rarity_dyadic, ← mul_div_assoc, mul_one] at he

/-- §5.3: entropy is at least the chord from p=0 to p=1/2. -/
theorem chord_le_h {p : ℝ} (hp : p ∈ halfRange) : 2*p ≤ h p := by
  have hh := h_jensen_two (x := 1/2) (y := 0) (a := 2*p) (b := 1-2*p)
    ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩ (by linarith [hp.1])
    (by linarith [hp.2]) (by ring)
  rwa [h_half, h_zero, mul_one, mul_zero, add_zero, add_zero,
    show 2*p*(1/2)=p by ring] at hh

/-- §5.3: group two independent p-bits first by their XOR.
b is the probability that the bits agree. -/
theorem h_xor_decompose {p : ℝ} (hp : p ∈ halfRange) :
    2*h p - h (star p p) =
      star p p + (1-star p p)*h (p^2/(1-star p p)) := by
  let c := star p p
  have h0 : 0 < 1-c := by unfold c; linarith [(star_mem hp hp).2]
  have e1 : c*(1-1/2) = (1-p)*p := by unfold c star; ring
  have e2 : c*(1/2) = p*(1-p) := by unfold c star; ring
  have e3 : (1-c)*(1-p^2/(1-c)) = (1-p)*(1-p) := by
    rw [mul_one_sub, mul_div_cancel₀ _ h0.ne']
    unfold c star
    ring
  have h1 := entropy_split c (1/2)
  rw [e1,e2,h_half] at h1
  have h2 := entropy_split (1-c) (p^2/(1-c))
  rw [e3, mul_div_cancel₀ _ h0.ne', sq] at h2
  have h3 := entropy_split (1-p) p
  have h4 := entropy_split p p
  have h5 (a : ℝ) : -(1-a)*lg (1-a) + -a*lg a = h a := by
    simpa [lg] using entropy_split 1 a
  change 2*h p - h c = c + (1-c)*h (p^2/(1-c))
  rw [sq]
  linarith [h5 p,h5 c]

/-- §5.3: elementary upper estimate for v near zero. -/
theorem excess_near_zero {p : ℝ} (hp : p ∈ halfRange) :
    excess p ≤ 2*p + p^2 * (2*rarity p + 3/2) := by
  rcases hp.1.eq_or_lt with he|he
  · simp [← he, excess, star]
  let b := 1 - star p p
  have hb : 0 < b := by unfold b; linarith [(star_mem hp hp).2]
  have hb1 : b ≤ 1 := sub_le_self _ (star_mem hp hp).1
  have hx : p^2/b ∈ halfRange := by
    refine ⟨by positivity, (div_le_iff₀ hb).mpr ?_⟩
    unfold b star
    linarith [hp.2]
  have hh := h_upper hx
  have ha : p^2 ≤ p^2/b := (le_div_iff₀ hb).mpr (mul_le_of_le_one_right (sq_nonneg _) hb1)
  have hr := rarity_anti (sq_pos_of_pos he) ha
  have hr2 : rarity (p^2) = 2*rarity p := by
    unfold rarity lg
    rw [Real.logb_pow]; norm_num
  have hc : b * h (p^2/b) ≤ p^2 * (2*rarity p + 3/2) := by
    apply (mul_le_mul_of_nonneg_left hh hb.le).trans
    rw [mul_left_comm, mul_div_cancel₀ _ hb.ne', mul_comm (p^2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hl : star p p ≤ 2*p := by unfold star; nlinarith
  have hd := h_xor_decompose hp
  unfold b at hc
  unfold excess
  linarith [sq_nonneg (h p)]

end Marton
