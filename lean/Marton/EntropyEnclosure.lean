import Marton.LogEnclosure

/-! §5.3: outward bounds for binary entropy on the D-grid. -/
noncomputable section
namespace Marton.Cert

/-- §5.3: exact expression before the final downward rounding. -/
theorem entropy_numerator {n : ℕ} (hn : n ≤ D) :
    (R:ℝ)*h ((n:ℝ)/D) =
    (n*(R*rarity ((n:ℝ)/D)) + (↑(D-n):ℝ)*(R*rarity ((↑(D-n):ℝ)/D)))/D := by
  have he : 1 - (n:ℝ)/D = (↑(D-n):ℝ)/D := by
    rw [Nat.cast_sub hn, sub_div, div_self arg_real_pos.ne']
  rw [h_expansion, he]
  ring

/-- §5.3: both integer bounds used by the verifier enclose the true entropy. -/
theorem ent_spec {n : ℕ} (hn : 0 < n) (hu : n < D) :
    (↑(ent n).1:ℝ) ≤ R*h ((n:ℝ)/D) ∧ (R:ℝ)*h ((n:ℝ)/D) ≤ ↑(ent n).2 := by
  have ha := logBounds_spec hn hu.le
  have hb := logBounds_spec (Nat.sub_pos_of_lt hu) (Nat.sub_le D n)
  rw [entropy_numerator hu.le]
  unfold ent
  dsimp only
  constructor
  · refine Nat.cast_div_le.trans (div_le_div_of_nonneg_right ?_ arg_real_pos.le)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg _))
  · rw [Nat.cast_add, Nat.cast_one]
    refine le_trans (div_le_div_of_nonneg_right ?_ arg_real_pos.le)
      (division_upper _ arg_pos)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg _))

/-- §5.3: substitute a rational argument in (0,1) using its scaled numerator. -/
theorem ent_at {n : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (he : (n:ℝ) = D*p) :
    (↑(ent n).1:ℝ) ≤ R*h p ∧ (R:ℝ)*h p ≤ ↑(ent n).2 := by
  have hn : 0 < n := Nat.cast_pos.mp (he.symm ▸ mul_pos arg_real_pos hp.1 : (0:ℝ) < n)
  have hu : n < D := Nat.cast_lt.mp
    (show (n:ℝ) < D by rw [he]; exact mul_lt_of_lt_one_right arg_real_pos hp.2)
  have he' : (n:ℝ)/D = p := by rw [he, mul_div_cancel_left₀ _ arg_real_pos.ne']
  simpa only [he'] using ent_spec hn hu

/-- §5.3: the real number represented by a grid integer. -/
def point (n : ℕ) : ℝ := n / (T:ℝ)

/-- §5.3: exact rescaling for a grid point. -/
theorem point_mul (n : ℕ) : point n * T = n := div_mul_cancel₀ _ grid_real_pos.ne'

/-- §5.3: rescaling preserves the order of integer endpoints. -/
theorem point_mono {a b : ℕ} (hab : a ≤ b) : point a ≤ point b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) grid_real_pos.le

/-- §5.3: conversion between a grid value and the entropy numerator. -/
theorem ent_grid {a : ℕ} (ha : point a ∈ Set.Ioo (0:ℝ) 1) :
    (↑(ent (a*T)).1:ℝ) ≤ R*h (point a) ∧ (R:ℝ)*h (point a) ≤ ↑(ent (a*T)).2 := by
  apply ent_at ha
  rw [D, Nat.cast_mul, Nat.cast_mul, ← point_mul a]
  ring

/-- §5.3: conversion for the argument 2p(1-p), also an exact D-grid point. -/
theorem ent_star {a : ℕ} (ha : point a ∈ halfRange) (ha0 : 0 < point a) :
    let u := star (point a) (point a)
    (↑(ent (2*a*(T-a))).1:ℝ) ≤ R*h u ∧ (R:ℝ)*h u ≤ ↑(ent (2*a*(T-a))).2 := by
  have hh := star_mem ha ha
  have hb : a ≤ T := Nat.cast_le.mp (show (a:ℝ) ≤ T by
    rw [← point_mul a]
    exact mul_le_of_le_one_left grid_real_pos.le (half_unit ha).2)
  apply ent_at
  · unfold star
    constructor <;> nlinarith [ha.2]
  · rw [D, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hb,
      ← point_mul a, star]
    ring

end Marton.Cert
