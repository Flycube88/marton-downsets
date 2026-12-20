import Marton.Reverse

/-! §5.2, (5.11): the expected saving when a fraction of the head is removed.
The quadratic lower bound on min(1,1+g) avoids square roots and gives 31/40.
-/
noncomputable section
namespace Marton

/-- Bound (5.5), with the two estimates kept separately. -/
def SlackBound (s d : ℝ) : Prop :=
  d ≤ 11/50 * bv s ∧ d ≤ 2/5 * bv s * (1-s)

/-- §5, proof of Theorem 5.1: first amount removed at a head coordinate. -/
def loss (t B x g : ℝ) := min (x + bv x*g) (t*bv x/B)

/-- (5.11): a quadratic minorant for the clipped factor. -/
theorem clipped_lower (x : ℝ) : (7/8 + (1/2)*x) - (1/2)*x^2 ≤ min 1 (1+x) := by
  apply le_min
  · nlinarith [sq_nonneg (x-1/2)]
  · nlinarith [sq_nonneg (x+1/2)]

/-- (5.11): the expected clipped factor has a uniform lower bound. -/
theorem avg_clipped {Ω : Type} [Fintype Ω] (p : Law Ω) {g : Ω → ℝ}
    (hm : p.avg g = 0) (hv : p.avg (fun i => g i ^ 2) ≤ 1/5) :
    77/100 ≤ p.avg (fun i => min 1 (1+g i)) := by
  have h := p.avg_mono (f := fun i => (7/8+(1/2)*g i) - (1/2)*g i^2)
    (g := fun i => min 1 (1+g i)) (fun i => clipped_lower _)
  rw [Law.avg_sub, Law.avg_add, Law.avg_const, Law.avg_mul, Law.avg_mul, hm] at h
  linarith

variable {x d B t : ℝ}

/-- (5.11): the head budget per coordinate is at most its variance. -/
theorem budget_per_bit (ht : t ∈ Set.Icc (0:ℝ) 1) (hB : 1 ≤ B)
    (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ t*bv x/B ∧ t*bv x/B ≤ bv x := by
  have hp : 0 < B := by linarith
  refine ⟨div_nonneg (mul_nonneg ht.1 (bv_nonneg hx)) hp.le, ?_⟩
  rw [div_le_iff₀ hp, mul_comm (bv x)]
  exact mul_le_mul_of_nonneg_right (ht.2.trans hB) (bv_nonneg hx)

/-- (5.11): in the large-s branch the cap always binds. -/
theorem loss_large {g : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hB : 1 ≤ B)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hg : |g| ≤ 1) (hl : 1-x ≤ B*x) :
    loss t B x g = t*bv x/B := by
  have hp : 0 < B := by linarith
  apply min_eq_right
  calc
    _ ≤ bv x / B := div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (bv_nonneg hx) ht.2) hp.le
    _ ≤ x^2 := by
      rw [div_le_iff₀ hp]
      unfold bv
      nlinarith [mul_le_mul_of_nonneg_left hl hx.1]
    _ ≤ x + bv x*g := by
      have hm := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 (bv_nonneg hx)
      unfold bv at *
      linarith

/-- (5.11): a lower bound that works for both branches. -/
theorem loss_lower {g : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hB : 1 ≤ B)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hg : |g| ≤ 1) :
    (t*bv x/B)*min 1 (1+g) ≤ loss t B x g := by
  have hb := budget_per_bit ht hB hx
  apply le_min
  · calc
      _ ≤ bv x * (1+g) := mul_le_mul hb.2 (min_le_right _ _)
        (le_min zero_le_one (by linarith [(abs_le.mp hg).1])) (bv_nonneg hx)
      _ ≤ x + bv x*g := by unfold bv; nlinarith [sq_nonneg x]
  · exact mul_le_of_le_one_right hb.1 (min_le_left _ _)

/-- (5.11): the numerical comparison at the branch point. -/
theorem small_comparison (hx : x ∈ Set.Icc (0:ℝ) 1) (hB : B ≤ 5/2)
    (hl : B*x ≤ 1-x) : (11/50)*B ≤ (77/100)*(1-x) := by
  have h : (11/50)*(1+B) ≤ (77/100:ℝ) := by linarith
  linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx.2)]

/-- Equation (5.11), before summing over coordinates. No division by a zero
variance is needed, so the endpoint bits are included without separate cases. -/
theorem saving_bit {Ω : Type} [Fintype Ω] (p : Law Ω) {g : Ω → ℝ}
    (hm : p.avg g = 0) (hv : p.avg (fun i => g i ^ 2) ≤ 1/5) (hg : ∀ i, |g i| ≤ 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hB : 1 ≤ B) (hB' : B ≤ 5/2)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hd : SlackBound x d) :
    t*d ≤ (1-x)*p.avg (fun i => loss t B x (g i)) := by
  have hp : 0 < B := by linarith
  have hbx := bv_nonneg hx
  have hcx := sub_nonneg.mpr hx.2
  have hta := mul_nonneg ht.1 hbx
  by_cases hl : 1-x ≤ B*x
  · simp_rw [fun i => loss_large ht hB hx (hg i) hl, Law.avg_const]
    refine (mul_le_mul_of_nonneg_left hd.2 ht.1).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ hp]
    have he : (2/5)*B ≤ (1:ℝ) := by linarith
    linarith [mul_le_of_le_one_right (mul_nonneg hta hcx) he]
  · have hsel := p.avg_mono
      (f := fun i => (t*bv x/B)*min 1 (1+g i)) (g := fun i => loss t B x (g i))
      (fun i => loss_lower ht hB hx (hg i))
    rw [Law.avg_mul] at hsel
    have hlow := (mul_le_mul_of_nonneg_left (avg_clipped p hm hv)
      (div_nonneg hta hp.le)).trans hsel
    refine (mul_le_mul_of_nonneg_left hd.1 ht.1).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left hlow hcx))
    conv_rhs => rw [div_mul_eq_mul_div, ← mul_div_assoc]
    rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left (small_comparison hx hB' (le_of_not_ge hl)) hta]

end Marton
