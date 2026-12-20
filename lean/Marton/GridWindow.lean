import Marton.CostTests

/-! §5.3: turn the strict, integral feasibility checks into an analytic
rectangle, including the two shifted entropy arguments. -/
noncomputable section
namespace Marton.Cert

/-- §5.3: a half-grid step is exactly represented. -/
theorem half_grid : (↑(T/2):ℝ) = T/2 := by norm_num [T]

/-- §5.3: cast of the complementary step. -/
theorem compl_grid {l : ℕ} (hl : point l ≤ 1) :
    (↑(T-l):ℝ) = (1-point l)*T := by
  rw [Nat.cast_sub (point_le_one hl), sub_mul, one_mul, point_mul]

/-- §5.3: convert the first corner argument to the D-grid. -/
theorem x_grid (b z : ℕ) {l : ℕ} (hl : point l ≤ 1) :
    (↑(b*T+(T-l)*z):ℝ) = D*(point b + (1-point l)*point z) := by
  rw [D,Nat.cast_add, Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,compl_grid hl,
    ← point_mul b,← point_mul z]
  ring

/-- §5.3: convert the second corner argument to the D-grid. -/
theorem y_grid {a r z : ℕ} (hy : r*z < a*T) :
    (↑(a*T-r*z):ℝ) = D*(point a - point r*point z) := by
  rw [D,Nat.cast_sub hy.le,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    ← point_mul a,← point_mul r,← point_mul z]
  ring

/-- §5.3: extract the assumptions of the analytic rectangle lemma from one leaf. -/
theorem grid_window {a b l r z : ℕ} {p s : ℝ} (g : Strip a b p)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (hl : point l ≤ s) (hr : s ≤ point r)
    (hrt : r ≤ T) (hz : 0 < z) (hy : r*z < a*T) (hx : (T-l)*z ≤ (T/2-b)*T) :
    Window (point a) (point b) (point l) (point r) p s (point z) := by
  have ht : point r ≤ 1 := (div_le_iff₀ grid_real_pos).mpr
    (by rw [one_mul]; exact Nat.cast_le.mpr hrt)
  have hp : 0 < point z := div_pos (Nat.cast_pos.mpr hz) grid_real_pos
  have hl' := hl.trans hs.2.le
  have h0 : 0 ≤ point l := div_nonneg (Nat.cast_nonneg _) grid_real_pos.le
  refine ⟨g.mem,hs,h0,ht,g.left,g.right,hl,hr,hp,?_,?_⟩
  · have he := (Nat.cast_pos (α := ℝ)).mpr (Nat.sub_pos_of_lt hy)
    rw [y_grid hy] at he
    exact sub_pos.mp (pos_of_mul_pos_right he arg_real_pos.le)
  · have hb : b ≤ T/2 := by
      apply (Nat.cast_le (α := ℝ)).mp
      rw [half_grid, ← point_mul b]
      linarith [mul_le_mul_of_nonneg_right g.half grid_real_pos.le]
    have he : (↑((T-l)*z):ℝ) ≤ ↑((T/2-b)*T) := Nat.cast_le.mpr hx
    rw [Nat.cast_mul, Nat.cast_mul,compl_grid hl',Nat.cast_sub hb,half_grid,
      ← point_mul b, ← point_mul z] at he
    apply le_of_mul_le_mul_right _ (pow_pos grid_real_pos 2)
    linarith

/-- §5.3: lower bound for a normalized secant by integer division. -/
theorem rate_lower {j a : ℕ} {d u : ℝ} (hd : 0 < d)
    (he : (j:ℝ) = d*T) (ha : (a:ℝ) ≤ u) : (↑(a*T/j):ℝ) ≤ u/d := by
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_mul,he,mul_div_mul_right _ _ grid_real_pos.ne']
  exact div_le_div_of_nonneg_right ha hd.le

/-- §5.3: upper bound for a normalized secant by integer division. -/
theorem rate_upper {j a : ℕ} {d u : ℝ} (hd : 0 < d)
    (he : (j:ℝ) = d*T) (ha : u ≤ (a:ℝ)) : u/d ≤ ↑(a*T/j+1 : ℕ) := by
  have hj : 0 < j := Nat.cast_pos.mp (he.symm ▸ mul_pos hd grid_real_pos : (0:ℝ) < j)
  rw [Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ (division_upper _ hj)
  rw [Nat.cast_mul,he,mul_div_mul_right _ _ grid_real_pos.ne']
  exact div_le_div_of_nonneg_right ha hd.le

end Marton.Cert
