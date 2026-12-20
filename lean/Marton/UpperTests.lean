import Marton.EntropyEnclosure
import Marton.Rectangle

/-! §5.3: transfer the three analytic upper bounds for v to the integer
minimum w. Truncated subtraction is taken into account at each occurrence. -/
noncomputable section
namespace Marton.Cert

/-- §5.3: transfer 2h(b)-h(b*b)-h(a)², where * denotes bit convolution. -/
theorem integer_ambiguity {A K N : ℕ} {v a b u : ℝ} (hv : v ≤ 2*b-u-a^2)
    (ha : (A:ℝ) ≤ R*a) (hb : (R:ℝ)*b ≤ K) (hu : (N:ℝ) ≤ R*u) :
    (R:ℝ)^2*v ≤ ↑((2*K-N)*R-A*A) := by
  have ht := sub_cast_upper (2*K) N
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht
  have hh : 2*((R:ℝ)*b)-R*u ≤ ↑(2*K-N) := by linarith
  refine le_trans ?_ (sub_cast_upper ((2*K-N)*R) (A*A))
  rw [Nat.cast_mul, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_right hh scale_real_pos.le,
    mul_le_mul_of_nonneg_left hv (sq_nonneg (R:ℝ)),pow_le_pow_left₀ (Nat.cast_nonneg A) ha 2]

/-- §5.3: transfer f(a*a)-f(b)². -/
theorem integer_deficit {M F : ℕ} {v a f : ℝ} (hv : v ≤ 1-a-f^2)
    (ha : (M:ℝ) ≤ R*a) (hf : (F:ℝ) ≤ R*f) :
    (R:ℝ)^2*v ≤ ↑((R-M)*R-F*F) := by
  have hh : (R:ℝ)-R*a ≤ ↑(R-M) := (sub_le_sub le_rfl ha).trans (sub_cast_upper _ _)
  refine le_trans ?_ (sub_cast_upper ((R-M)*R) (F*F))
  rw [Nat.cast_mul, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_right hh scale_real_pos.le,
    mul_le_mul_of_nonneg_left hv (sq_nonneg (R:ℝ)),pow_le_pow_left₀ (Nat.cast_nonneg F) hf 2]

/-- §5.3: transfer 0.39 f(a)², rounding up after division. -/
theorem integer_tail {H : ℕ} {v a : ℝ} (hv : v ≤ 39/100*(1-a)^2) (ha : a ≤ 1)
    (hh : (H:ℝ) ≤ R*a) : (R:ℝ)^2*v ≤ ↑(39*(R-H)^2/100+1 : ℕ) := by
  have hl : (R:ℝ)*(1-a) ≤ ↑(R-H) :=
    (by linarith : (R:ℝ)*(1-a) ≤ R-H).trans (sub_cast_upper _ _)
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (division_upper _ (by decide : 0 < 100))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (R:ℝ)),
    pow_le_pow_left₀ (mul_nonneg scale_real_pos.le (sub_nonneg.mpr ha)) hl 2]

/-- §5.3: assumptions shared by the two scalar tests at a given p. -/
structure Strip (a b : ℕ) (p : ℝ) : Prop where
  pos : 0 < point a
  left : point a ≤ p
  right : p ≤ point b
  half : point b ≤ 1/2
  fpos : 0 < (bounds a b).f

namespace Strip
variable {a b : ℕ} {p : ℝ} (g : Strip a b p)
include g

/-- §5.3: the left endpoint belongs to the lower half. -/
theorem mem_left : point a ∈ halfRange := ⟨g.pos.le,g.left.trans (g.right.trans g.half)⟩

/-- §5.3: the right endpoint belongs to the lower half. -/
theorem mem_right : point b ∈ halfRange := ⟨(g.pos.le.trans g.left).trans g.right,g.half⟩

/-- §5.3: the target point belongs to the lower half. -/
theorem mem : p ∈ halfRange := ⟨g.pos.le.trans g.left, g.right.trans g.half⟩

/-- §5.3: strict bounds for the left entropy argument. -/
theorem left_inside : point a ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨g.pos, lt_of_le_of_lt g.mem_left.2 (by norm_num)⟩

/-- §5.3: strict bounds for the right entropy argument. -/
theorem right_inside : point b ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨(g.pos.trans_le g.left).trans_le g.right, lt_of_le_of_lt g.half (by norm_num)⟩

/-- §5.3: lower bound for the deficiency at the right endpoint. -/
theorem f_right : (↑(bounds a b).f:ℝ) ≤ R*deficit (point b) := by
  have hn : (ent (b*T)).2 ≤ R := (Nat.lt_of_sub_pos g.fpos).le
  change (↑(R-(ent (b*T)).2):ℝ) ≤ _
  rw [Nat.cast_sub hn,deficit]
  linarith [(ent_grid g.right_inside).2]

/-- §5.3: h and f in the integer test are simultaneous lower bounds. -/
theorem hf : (↑(bounds a b).h:ℝ) ≤ R*h p ∧ (↑(bounds a b).f:ℝ) ≤ R*deficit p :=
  ⟨(ent_grid g.left_inside).1.trans (mul_le_mul_of_nonneg_left
    (h_mono g.mem_left g.mem g.left) scale_real_pos.le),
    g.f_right.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (h_mono g.mem g.mem_right g.right)) scale_real_pos.le)⟩

/-- §5.3: scaled upper bound w for v(p), including all three alternatives. -/
theorem upper : (R:ℝ)^2*excess p ≤ ↑(bounds a b).w := by
  have ha := g.mem_left
  have hb := g.mem_right
  have hp := g.mem
  have h1 := integer_ambiguity (upper_ambiguity ha hp hb g.left g.right)
    (ent_grid g.left_inside).1 (ent_grid g.right_inside).2 (ent_star hb g.right_inside.1).1
  have h2 := integer_deficit (upper_deficit ha hp hb g.left g.right)
    (ent_star ha g.pos).1 g.f_right
  have ht := (excess_tail hp).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (deficit_nonneg hp)
      (show deficit p ≤ deficit (point a) from sub_le_sub le_rfl (h_mono ha hp g.left)) 2)
    (by norm_num))
  have h3 := integer_tail ht (h_mem (half_unit ha)).2 (ent_grid g.left_inside).1
  unfold bounds
  dsimp only
  rw [Nat.cast_min, Nat.cast_min]
  exact le_min h1 (le_min h2 h3)

end Strip
end Marton.Cert
