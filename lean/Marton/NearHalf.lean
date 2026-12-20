import Marton.Fluctuation
import Marton.Boost

/-! Lemma 5.3 near one half. Choose z = (1-2p)/2. With this choice
the two biases are sx and (1+s)x. Bounding the two series directly
avoids differentiating twice and gives a slightly stronger gain. -/
noncomputable section
namespace Marton

/-- Lemma 5.3: scalar upper bounds at one fixed p. -/
def SmallAt (p : ℝ) : Prop :=
  excess p ≤ min (11/50*h p*deficit p) (2/5*h p*deficit p^2)

/-- Lemma 5.3: witness statement for one pair (p,s). -/
def BoostAt (p s : ℝ) : Prop :=
  ∃ z, ValidStep s p z ∧ excess p ≤ cost s p * boost s p z

/-- §5.3: comparison after shrinking the bias by the factor s. -/
theorem deficit_shrink {p q s : ℝ} (hp : p ∈ halfRange) (hq : q ∈ halfRange)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (he : 1-2*q = s*(1-2*p)) :
    deficit q ≤ s^2 * deficit p := by
  apply hasSum_le _ (deficit_series hq) ((deficit_series hp).mul_left _)
  intro k
  rw [he, mul_pow, mul_left_comm (coefficient k)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs.1 hs.2 (by omega : 2 ≤ 2*k+2))
    (mul_nonneg (coefficient_pos k).le (pow_nonneg (bias_mem hp).1 _))

/-- §5.3: comparison after enlarging the bias by a factor at most two. -/
theorem deficit_expand {p q t : ℝ} (hp : p ∈ halfRange) (hq : q ∈ halfRange)
    (ht : t ≤ 2) (hb : 1-2*p ≤ 1/16) (he : 1-2*q = t*(1-2*p)) :
    deficit q ≤ 64/63 * t^2 * deficit p := by
  have hh : (1-2*q)^2 ≤ 1/64 := by
    have hq' := he.le.trans (mul_le_mul ht hb (bias_mem hp).1 (by norm_num))
    nlinarith [(bias_mem hq).1]
  have hl := log_two_pos
  have hu := deficit_geometric hq
  have hw := mul_le_mul_of_nonneg_right hh (mul_nonneg hl.le (deficit_nonneg hq))
  have he2 : (1-2*q)^2 = t^2*(1-2*p)^2 := by rw [he, mul_pow]
  have hv := he2.le.trans (mul_le_mul_of_nonneg_left (sq_le_deficit hp) (sq_nonneg t))
  apply le_of_mul_le_mul_left _ hl
  linarith

/-- (5.3): the range 15/32 ≤ p ≤ 1/2. -/
theorem small_near_half {p : ℝ} (hp : p ∈ halfRange) (ht : 15/32 ≤ p) : SmallAt p := by
  have hf : deficit p ≤ 1/256 := (deficit_le_sq hp).trans
    (by nlinarith [hp.2])
  have hh : 255/256 ≤ h p := by unfold deficit at hf; linarith
  refine (excess_tail hp).trans (le_min ?_ ?_)
  · rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (deficit_nonneg hp)
  · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- (5.4): the cost covers four fifths of f in this range. -/
theorem cost_near_half {p s : ℝ} (hp : p ∈ halfRange) (ht : 15/32 ≤ p)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : 4/5*deficit p ≤ cost s p := by
  have hf : deficit p ≤ 1/256 := (deficit_le_sq hp).trans
    (by nlinarith [hp.2])
  have hf' := deficit_nonneg hp
  have hh : 255/256 ≤ h p := by unfold deficit at hf; linarith
  have h1 : (4/5+s/4)*deficit p ≤ lam s*h p := by
    have ha : 1/5 ≤ lam s := by unfold lam; linarith [hs.2]
    linarith [mul_le_mul (show 4/5+s/4 ≤ 21/20 by linarith [hs.2]) hf hf' (by norm_num),
      mul_le_mul ha hh (by norm_num) (by linarith : 0 ≤ lam s)]
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs.2)
  unfold cost lam deficit at *
  linarith

/-- (5.4): the common step z = x/2 is admissible. -/
theorem valid_near_half {p s : ℝ} (hp : p ∈ halfRange) (ht : 15/32 ≤ p)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : ValidStep s p (1/2-p) := by
  have hz := sub_nonneg.mpr hp.2
  exact ⟨hz, (mul_le_of_le_one_left hz hs.2).trans (by linarith),
    mul_le_of_le_one_left hz (by linarith [hs.1])⟩

/-- (5.4): a lower bound for G obtained directly from the two entropy series. -/
theorem gain_near_half {p s : ℝ} (hp : p ∈ halfRange) (ht : 15/32 ≤ p)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) : 1/2*deficit p ≤ boost s p (1/2-p) := by
  let z := 1/2-p
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have hpair := valid_pair hs' hp (valid_near_half hp ht hs')
  have hu := deficit_shrink hp hpair.2 hs' (by ring)
  have hw := deficit_expand hp hpair.1 (t := 1+s) (by linarith [hs.2]) (by linarith) (by ring)
  have ha : (1+s)*deficit p ≤ (h (p+(1-s)*z)-h p)/(1-s) := by
    rw [le_div_iff₀ (sub_pos.mpr hs.2)]
    unfold deficit at *
    unfold z
    linarith
  have hb : h p-h (p-s*z) ≤ (64/63*(1+s)^2-1)*deficit p := by
    unfold deficit at *
    unfold z
    linarith
  have hc : 1/2 ≤ (alpha+(1-alpha)*s)*(1+s) - (1-alpha)*(64/63*(1+s)^2-1) := by
    unfold alpha
    nlinarith [hs.1,hs.2]
  change 1/2 * deficit p ≤ boost s p z
  exact (mul_le_mul_of_nonneg_right hc (deficit_nonneg hp)).trans (by
    rw [sub_mul, mul_assoc, mul_assoc, boost]
    exact sub_le_sub (mul_le_mul_of_nonneg_left ha (by unfold alpha; linarith [hs.1]))
      (mul_le_mul_of_nonneg_left hb (by unfold alpha; norm_num)))

/-- (5.4): endpoint included, with the zero shift when p = 1/2. -/
theorem boost_near_half {p s : ℝ} (hp : p ∈ halfRange) (ht : 15/32 ≤ p)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) : BoostAt p s := by
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  refine ⟨_, valid_near_half hp ht hs', (excess_tail hp).trans ?_⟩
  have he := mul_le_mul (cost_near_half hp ht hs') (gain_near_half hp ht hs)
    (mul_nonneg (by norm_num) (deficit_nonneg hp)) (cost_nonneg hs' hp)
  exact le_trans (by linarith [sq_nonneg (deficit p)]) he

end Marton
