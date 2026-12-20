import Marton.UpperTests

/-! §5.3: soundness of the scalar integer tests and of the rectangle cost factor. -/
noncomputable section
namespace Marton.Cert

/-- §5.3, (5.3): use the two cleared integer comparisons at the correct scales. -/
theorem scalar_rule {p H F W : ℝ} (hp : p ∈ halfRange) (hf : 0 ≤ F)
    (h1 : H ≤ R*h p) (h2 : F ≤ R*deficit p) (h3 : (R:ℝ)^2*excess p ≤ W)
    (t1 : 50*W ≤ 11*H*F) (t2 : 5*W*R ≤ 2*H*F*F) : SmallAt p := by
  have hr := scale_real_pos
  have hn := mul_nonneg hr.le (h_nonneg hp)
  have hd := mul_nonneg hr.le (deficit_nonneg hp)
  have ht := mul_le_mul h1 h2 hf hn
  apply le_min
  · apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    linarith
  · apply le_of_mul_le_mul_left _ (pow_pos hr 3)
    linarith [mul_le_mul ht h2 hf (mul_nonneg hn hd),mul_le_mul_of_nonneg_right h3 hr.le]

/-- (5.3): acceptance of the scalar leaf implies the scalar upper bound
at every point inside the leaf. -/
theorem Strip.small {a b : ℕ} {p : ℝ} (g : Strip a b p) (ht : testSmall a b = true) :
    SmallAt p := by
  unfold testSmall at ht
  dsimp only at ht
  rw [decide_eq_true_eq] at ht
  exact scalar_rule g.mem (Nat.cast_nonneg _) g.hf.1 g.hf.2
    g.upper (by exact_mod_cast ht.1) (by exact_mod_cast ht.2)

/-- §5.3: replace the two coefficients of W by lower bounds from opposite
ends of the frequency interval. -/
theorem cost_rule {p s l r H F : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hl : 0 ≤ l) (hl' : l ≤ s) (hr' : s ≤ r) (hr : r ≤ 1)
    (hh : 0 ≤ H) (hf : 0 ≤ F) (h1 : H ≤ R*h p) (h2 : F ≤ R*deficit p) :
    (9-5*r)*(1-r)*H + (11+5*l)*l*F ≤ 20*R*cost s p := by
  have ha : (9-5*r)*(1-r) ≤ (9-5*s)*(1-s) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [hs.2])
  have hb : (11+5*l)*l ≤ (11+5*s)*s :=
    mul_le_mul (by linarith) hl' hl (by linarith [hs.1])
  have hc := mul_le_mul ha h1 hh (mul_nonneg (by linarith [hs.2]) (by linarith [hs.2]))
  have hd := mul_le_mul hb h2 hf (mul_nonneg (by linarith [hs.1]) hs.1.le)
  refine (add_le_add hc hd).trans_eq ?_
  unfold cost lam deficit
  ring

/-- §5.3: recover a grid inequality from the corresponding real inequality. -/
theorem point_le_one {r : ℕ} (hr : point r ≤ 1) : r ≤ T := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [← point_mul r]
  exact mul_le_of_le_one_left grid_real_pos.le hr

/-- §5.3: the coefficient used in the integer test is a lower bound at
scale 20 T² R. -/
theorem coeff_spec {a b l r : ℕ} {p s : ℝ} (g : Strip a b p)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (hl : point l ≤ s) (hr : s ≤ point r)
    (hrt : r ≤ T) : (↑(coeff a b l r):ℝ) ≤ 20*(T:ℝ)^2*R*cost s p := by
  have h0 : 0 ≤ point l := div_nonneg (Nat.cast_nonneg _) grid_real_pos.le
  have h1 : point r ≤ 1 := (div_le_iff₀ grid_real_pos).mpr
    (by rw [one_mul]; exact Nat.cast_le.mpr hrt)
  have he := cost_rule hs h0 hl hr h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) g.hf.1 g.hf.2
  have h2 : 5*r ≤ 9*T := by omega
  unfold coeff
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h2,Nat.cast_sub hrt]
  push_cast
  rw [← point_mul l, ← point_mul r]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (T:ℝ))]

end Marton.Cert
