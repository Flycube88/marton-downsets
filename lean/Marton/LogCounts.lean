import Marton.BallQuotient
import Marton.Rates
import Marton.Uniform

/-! §§1–3: finite base-two counts and the complementary dimension budget. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ} {A : Family n}

/-- §1: monotonicity on positive counts. -/
theorem lg_mono_nat {a b : ℕ} (ha : 0 < a) (hle : a ≤ b) : lg a ≤ lg b :=
  Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hle)

/-- §1: nonnegativity on positive counts. -/
theorem lg_nat_nonneg {a : ℕ} (ha : 0 < a) : 0 ≤ lg a :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ a from ha))

/-- §1: the logarithm of an exact power of two. -/
@[simp] theorem lg_two_pow (k : ℕ) : lg (↑(2^k : ℕ)) = k := by
  simp [lg, Real.logb_pow]

/-- §1: logarithmic form of a product of positive counts. -/
theorem lg_nat_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    lg (↑(a*b : ℕ)) = lg a + lg b := by
  rw [Nat.cast_mul]
  exact Real.logb_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne'

/-- §1: t belongs to the profile interval. -/
theorem lg_card_mem (ha : A.Nonempty) : lg A.card ∈ Set.Icc (0:ℝ) n :=
  ⟨lg_nat_nonneg ha.card_pos, (lg_mono_nat ha.card_pos
    (by simpa only [card_F2] using A.card_le_univ : A.card ≤ 2^n)).trans_eq (lg_two_pow _)⟩

/-- §1: take logarithms in |A+A|=K |A|. -/
theorem lg_doubling (ha : A.Nonempty) :
    lg (doubling A) = lg (sumset A).card - lg A.card :=
  Real.logb_div (Nat.cast_pos.mpr (sumset_nonempty ha).card_pos).ne'
    (Nat.cast_pos.mpr ha.card_pos).ne'

/-- §2: the logarithm of a subgroup's order is its dimension. -/
theorem lg_order (H : AddSubgroup (F2 n)) : lg (Nat.card H) = dim H := by
  rw [order_dim H, lg_two_pow]

/-- §2: logarithm of the quotient size. -/
theorem lg_quotient (H : AddSubgroup (F2 n)) :
    lg (Nat.card (F2 n ⧸ H)) = (n:ℝ)-dim H := by
  rw [quotient_order (order_dim H),lg_two_pow,Nat.cast_sub (dim_le H)]

/-- §§2–3: occupied class count is bounded by the quotient size. -/
theorem lg_proj_le (ha : A.Nonempty) (H : AddSubgroup (F2 n)) :
    lg (projCount A H) ≤ (n:ℝ)-dim H :=
  (lg_mono_nat (projCount_pos ha H) (projCount_le_quotient A H)).trans_eq (lg_quotient H)

/-- §§2–3: the other inequality from counting points in occupied classes. -/
theorem lg_card_le_proj (ha : A.Nonempty) (H : AddSubgroup (F2 n)) :
    lg A.card ≤ lg (projCount A H) + dim H := by
  have hh : 0 < Nat.card H := by rw [order_dim]; positivity
  have he := lg_mono_nat ha.card_pos (card_le_projCount_mul A H)
  rwa [lg_nat_mul (projCount_pos ha H) hh, lg_order] at he

/-- Lemma 3.1: ceiling of complementary dimension, with the endpoint t=n. -/
theorem ceil_gap (ha : A.Nonempty) :
    ⌈(n:ℝ)-lg A.card⌉₊ = n-Nat.log 2 A.card := by
  have he := budget ha
  have hlo := Nat.floor_le (lg_card_mem ha).1
  have hhi := Nat.lt_floor_add_one (lg A.card)
  rw [floor_lg_card] at hlo hhi
  apply le_antisymm
  · rw [Nat.ceil_le, Nat.cast_sub he.2.2]
    linarith
  · have hh := Nat.le_ceil ((n:ℝ)-lg A.card)
    have hn : (n:ℝ) < (Nat.log 2 A.card:ℝ) + ⌈(n:ℝ)-lg A.card⌉₊ + 1 := by linarith
    have hn' : n < Nat.log 2 A.card + ⌈(n:ℝ)-lg A.card⌉₊ + 1 := by exact_mod_cast hn
    omega

/-- Lemma 3.1: extended saturation criterion involving the actual occupied count. -/
theorem ball_full_of_log {r : ℕ} (hA : ball n r ⊆ A) (H : AddSubgroup (F2 n))
    (h : lg (projCount A H) + ((n:ℝ)-lg A.card) ≤ r) : FullImage A H := by
  have ha := (ball_nonempty n r).mono hA
  have hl : (n:ℝ)-dim H ≤ r := by linarith [lg_card_le_proj ha H]
  have hr : n-dim H ≤ r := Nat.cast_le.mp (by rwa [Nat.cast_sub (dim_le H)] : (↑(n-dim H):ℝ) ≤ r)
  apply full_of_quotient_le hA
  rw [quotient_order (order_dim H)]
  exact Nat.pow_le_pow_right (by decide) hr

end Marton
