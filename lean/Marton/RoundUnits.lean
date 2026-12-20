import Marton.Checker
import Marton.Sixteen

/-! §5.3: integer arithmetic at scale R. All statements concern exact casts to ℝ. -/
noncomputable section
namespace Marton.Cert

/-- §5.3: positivity of the grid denominator. -/
theorem grid_pos : 0 < T := by decide +kernel

/-- §5.3: positivity of the entropy argument denominator. -/
theorem arg_pos : 0 < D := by decide +kernel

/-- §5.3: positivity of the fixed-point denominator. -/
theorem scale_pos : 0 < R := by decide +kernel

theorem grid_real_pos : (0:ℝ) < T := Nat.cast_pos.mpr grid_pos
theorem arg_real_pos : (0:ℝ) < D := Nat.cast_pos.mpr arg_pos
theorem scale_real_pos : (0:ℝ) < R := Nat.cast_pos.mpr scale_pos

/-- §5.3: the upper error in a single downward rounding is at most one unit. -/
theorem division_upper (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ) / b ≤ (↑(a/b):ℝ)+1 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb), add_mul, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := a) hb).le

/-- §5.3: truncated subtraction always gives an upper bound for a difference. -/
theorem sub_cast_upper (a b : ℕ) : (a:ℝ)-b ≤ ↑(a-b) := by
  rcases le_total b a with he|he
  · rw [Nat.cast_sub he]
  exact (sub_nonpos.mpr (Nat.cast_le.mpr he)).trans (Nat.cast_nonneg _)

/-- §5.3: use truncation in a lower bound when the target is nonnegative. -/
theorem sub_cast_lower {a b : ℕ} {x : ℝ} (h0 : 0 ≤ x) (hle : (a:ℝ)-b ≤ x) :
    (↑(a-b):ℝ) ≤ x := by
  rcases le_total b a with he|he
  · rwa [Nat.cast_sub he]
  rwa [Nat.sub_eq_zero_of_le he, Nat.cast_zero]

/-- §5.3: approximation of x by a downward integer at scale R with e units of error. -/
def Rounded (x : ℝ) (a : ℕ) (e : ℝ) : Prop := (a:ℝ) ≤ R*x ∧ R*x ≤ (a:ℝ)+e

/-- §5.3: first division, used for y = (n-d)/(n+d). -/
theorem rounded_ratio (a : ℕ) {b : ℕ} (hb : 0 < b) :
    Rounded ((a:ℝ)/b) (R*a/b) 1 := by
  have he : (↑(R*a):ℝ) / b = R*((a:ℝ)/b) := by rw [Nat.cast_mul,mul_div_assoc]
  unfold Rounded
  rw [← he]
  exact ⟨Nat.cast_div_le, division_upper _ hb⟩

/-- §5.3: if x,y ≤ 1/3, errors of at most one in each factor
give at most two units after multiplying and rounding. -/
theorem rounded_product {x y : ℝ} {a b : ℕ} {e f : ℝ}
    (hx : Rounded x a e) (hy : Rounded y b f) (h0 : 0 ≤ y) (hf : 0 ≤ f)
    (hb : e*y + f*x ≤ 1) : Rounded (x*y) (a*b/R) 2 := by
  have hp := scale_real_pos
  have hl : (↑(a*b):ℝ) / R ≤ R*(x*y) := by
    rw [Nat.cast_mul, div_le_iff₀ hp]
    have ha : 0 ≤ (R:ℝ)*x := (Nat.cast_nonneg _).trans hx.1
    exact (mul_le_mul hx.1 hy.1 (Nat.cast_nonneg _) ha).trans_eq (by ring)
  have hu : (R:ℝ)*(x*y) ≤ (↑(a*b):ℝ)/R + 1 := by
    have h1 := mul_le_mul_of_nonneg_right hx.2 h0
    have h2 := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg (α := ℝ) a)
    have h3 := mul_le_mul_of_nonneg_right hx.1 hf
    have h4 : (a:ℝ)*y ≤ (↑(a*b):ℝ)/R + f*x := by
      rw [Nat.cast_mul, ← sub_le_iff_le_add, le_div_iff₀ hp]
      linarith
    linarith
  exact ⟨Nat.cast_div_le.trans hl, hu.trans (by linarith [division_upper (a*b) scale_pos])⟩

/-- §5.3: the rounded square has error at most two. -/
theorem rounded_square {x : ℝ} {a : ℕ} (hx : Rounded x a 1) (ht : x ∈ Set.Icc (0:ℝ) (1/3)) :
    Rounded (x^2) (a*a/R) 2 := by
  rw [sq]
  exact rounded_product hx hx ht.1 (by norm_num) (by linarith [ht.2])

/-- §5.3: the next odd power again has error at most two. -/
theorem rounded_next {x u : ℝ} {a v : ℕ} (hx : x ∈ Set.Icc (0:ℝ) (1/3))
    (hu : u ≤ 1/3) (ha : Rounded u a 2) (hv : Rounded (x^2) v 2) :
    Rounded (u*x^2) (a*v/R) 2 :=
  rounded_product ha hv (sq_nonneg _) (by norm_num) (by nlinarith [hx.1,hx.2])

/-- §5.3: division by an odd index. At j=1 the division is exact. -/
theorem rounded_divide {x : ℝ} {a : ℕ} (hx : Rounded x a 2) {j : ℕ} (hj : 0 < j) :
    Rounded (x/j) (a/j) 2 := by
  by_cases he : j = 1
  · simpa [he] using hx
  have h2 : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  have hl : (0:ℝ) < j := Nat.cast_pos.mpr hj
  unfold Rounded
  rw [← mul_div_assoc]
  refine ⟨Nat.cast_div_le.trans (div_le_div_of_nonneg_right hx.1 hl.le), ?_⟩
  have hh := div_le_div_of_nonneg_right hx.2 hl.le
  rw [add_div] at hh
  linarith [division_upper a hj, (div_le_iff₀ hl).mpr (show (2:ℝ) ≤ 1*j by linarith)]

end Marton.Cert
