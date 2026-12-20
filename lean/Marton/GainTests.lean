import Marton.GridWindow

/-! §5.3: verified outward division in the two secants and the gain test. -/
noncomputable section
namespace Marton.Cert

variable {a b l r z : ℕ} {p s : ℝ}

/-- §5.3: A is rounded down. If the subtraction underflows, use
nonnegativity of the true entropy increment. -/
theorem loA_spec (g : Strip a b p)
    (w : Window (point a) (point b) (point l) (point r) p s (point z)) :
    (↑(loA b l z):ℝ) ≤ R*upRate (point b) (point l) (point z) := by
  let x := point b+(1-point l)*point z
  have hl := w.low.trans_lt w.hs.2
  have hb : point b ≤ x := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hl.le) w.pos.le)
  have he : x ∈ Set.Ioo (0:ℝ) 1 := ⟨g.right_inside.1.trans_le hb,
    lt_of_le_of_lt w.upper_mem.2 (by norm_num)⟩
  have hu := (ent_at he (x_grid b z hl.le)).1
  have hd := (ent_grid g.right_inside).2
  rw [upRate, ← mul_div_assoc]
  apply rate_lower (sub_pos.mpr hl) (compl_grid hl.le)
  apply sub_cast_lower (mul_nonneg scale_real_pos.le
    (sub_nonneg.mpr (h_mono g.mem_right w.upper_mem hb)))
  rw [mul_sub]
  exact sub_le_sub hu hd

/-- §5.3: B is rounded up. -/
theorem hiB_spec (g : Strip a b p)
    (w : Window (point a) (point b) (point l) (point r) p s (point z))
    (hy : r*z < a*T) :
    (R:ℝ)*downRate (point a) (point r) (point z) ≤ ↑(hiB a r z) := by
  have he : point a-point r*point z ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr w.negStep,
    lt_of_le_of_lt w.lower_mem.2 (by norm_num)⟩
  have hu := (ent_grid g.left_inside).2
  have hd := (ent_at he (y_grid hy)).1
  rw [downRate, ← mul_div_assoc]
  apply rate_upper (w.hs.1.trans_le w.high) (point_mul r).symm
  rw [mul_sub]
  exact (sub_le_sub hu hd).trans (sub_cast_upper _ _)

/-- §5.3: correct scale of the lower bound for the normalized gain. -/
theorem gain_spec (g : Strip a b p)
    (w : Window (point a) (point b) (point l) (point r) p s (point z))
    (hy : r*z < a*T) (hg : 0 < gain a b l r z) :
    (↑(gain a b l r z):ℝ) ≤ 50*(T:ℝ)*R*boost s p (point z) := by
  have h0 : (0:ℝ) ≤ 27*(T:ℝ)+23*r := by positivity
  have h1 := mul_le_mul_of_nonneg_left (loA_spec g w) h0
  have h2 := mul_le_mul_of_nonneg_left (hiB_spec g w hy) (show (0:ℝ) ≤ 23*(r:ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_left w.gain_le (show (0:ℝ) ≤ 50*(T:ℝ)*R by positivity)
  unfold gain at hg ⊢
  rw [Nat.cast_sub (Nat.lt_of_sub_pos hg).le]
  push_cast
  unfold gainLine alpha at h3
  rw [← point_mul r] at h1 h2 ⊢
  linarith only [h1,h2,h3]

/-- (5.4): multiply the two scaled bounds and cancel their positive denominators. -/
theorem product_rule {v c g C G W : ℝ}
    (hc : 0 ≤ c) (hG : 0 ≤ G)
    (hw : (R:ℝ)^2*v ≤ W) (hC : C ≤ 20*(T:ℝ)^2*R*c)
    (hg : G ≤ 50*(T:ℝ)*R*g) (ht : 1000*(T:ℝ)^3*W ≤ C*G) :
    v ≤ c*g := by
  have h0 := scale_real_pos
  have h1 := grid_real_pos
  have hm := mul_le_mul hC hg hG (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1000*(T:ℝ)^3*(R:ℝ)^2 by positivity)
  linarith only [ht,hm,mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ 1000*(T:ℝ)^3 by positivity)]

/-- (5.4): acceptance of a rectangle gives a valid witness throughout it. -/
theorem Strip.boost_ok (g : Strip a b p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hl : point l ≤ s) (hr : s ≤ point r) (hrt : r ≤ T)
    (ht : testBoost a b l r z = true) : BoostAt p s := by
  rw [testBoost,decide_eq_true_eq] at ht
  obtain ⟨hz,hy,hx,hg,hm⟩ := ht
  have w := grid_window g hs hl hr hrt hz hy hx
  exact ⟨point z, w.valid, product_rule (cost_nonneg ⟨hs.1.le,hs.2.le⟩ g.mem)
    (Nat.cast_nonneg _) g.upper (coeff_spec g hs hl hr hrt)
    (gain_spec g w hy hg) (by exact_mod_cast hm)⟩

end Marton.Cert
