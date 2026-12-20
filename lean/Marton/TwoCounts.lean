import Marton.BallSum
import Marton.Targets

/-! §3, (3.4) and (3.5): exact counts in the original quotient space. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n m r s : ℕ} {J : Coords n}

/-- (3.5): head radius over a tail of weight j. -/
def headRadius (s r j : ℕ) := if j = 0 then 2*s else s+r-j

/-- (3.5): the bijection in each fiber is projection to the head with inverse
u ↦ u+y. The zero tail and the nonzero tails have different radii. -/
theorem sum_label_card (hrs : r ≤ s) (hj : Jᶜ.card ≤ r)
    (y : F2 n) (hy : y ∈ E Jᶜ) :
    ((sumset (ballUnion J s r)).filter (fun x => mask Jᶜ x = y)).card =
      volume J.card (headRadius s r (weight y)) := by
  have hwy := (weight_le_of_mem_E hy).trans hj
  have hi (x : F2 n) (he : mask Jᶜ x = y) :
      x ∈ sumset (ballUnion J s r) ↔ weight (mask J x) ≤ headRadius s r (weight y) := by
    have hpart := weight_partition x J
    rw [he] at hpart
    rw [mem_sum_ballUnion hrs hj,he,headRadius]
    by_cases h0 : y = 0
    · simp only [h0,weight_zero,if_true,add_zero] at hpart ⊢
      rw [hpart]
    · have hne : weight y ≠ 0 := fun h => h0 (weight_eq_zero.mp h)
      rw [if_neg h0,if_neg hne]
      omega
  rw [← card_section_ball]
  apply card_bij' (fun x _ => mask J x) (fun u _ => u+y)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_ball.mpr ((hi x he).mp hx),mask_mem_E J x⟩
  · intro u hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    obtain ⟨h1,h2⟩ := mask_pair he hy
    exact mem_filter.mpr ⟨(hi _ h2).mpr (by rw [h1]; exact mem_ball.mp hu),h2⟩
  · intro x hx
    rw [← (mem_filter.mp hx).2, mask_sum]
  · intro u hu
    exact (mask_pair (mem_filter.mp hu).2 hy).1

/-- (3.5): sum first over tail labels and then over their weights. -/
theorem sum_ballUnion_card (hrs : r ≤ s) (hj : Jᶜ.card ≤ r) :
    (sumset (ballUnion J s r)).card =
      volume J.card (2*s) + ∑ j ∈ Icc 1 Jᶜ.card,
        Jᶜ.card.choose j * volume J.card (s+r-j) := by
  let A := sumset (ballUnion J s r)
  have ht : Set.MapsTo (mask Jᶜ) (↑A : Set (F2 n)) (↑(cubeOn Jᶜ)) :=
    fun x _ => mem_cubeOn.mpr (mask_mem_E _ _)
  have he : A.card = ∑ y ∈ cubeOn Jᶜ, volume J.card (headRadius s r (weight y)) := by
    rw [card_eq_sum_card_fiberwise ht]
    exact sum_congr rfl (fun y hy => sum_label_card hrs hj y (mem_cubeOn.mp hy))
  have hi : Ico 1 (Jᶜ.card+1) = Icc 1 Jᶜ.card := Ico_succ_right_eq_Icc _ _
  rw [sum_by_weight Jᶜ (fun j => volume J.card (headRadius s r j)),
    sum_range_eq_add_Ico _ (Nat.succ_pos _), hi,
    Nat.choose_zero_right,one_mul] at he
  refine he.trans ?_
  congr 1
  apply sum_congr rfl
  intro j hj'
  have hne : j ≠ 0 := by have := (mem_Icc.mp hj').1; omega
  rw [headRadius,if_neg hne]

/-- (3.5): exact integer formula for the two balls in the specified order. -/
theorem twoBalls_sum_card (n m : ℕ) (hm : m ≤ r) (hrs : r ≤ s) :
    (sumset (twoBalls n m s r)).card = volume n (2*s) +
      ∑ j ∈ Icc 1 m, m.choose j * volume n (s+r-j) := by
  let J := initial (n+m) n
  have h1 : J.card = n := card_initial (by omega)
  have h2 : Jᶜ.card = m := by rw [card_compl,Fintype.card_fin,h1]; omega
  have he := sum_ballUnion_card hrs (J := J) (h2.trans_le hm)
  rw [h1,h2] at he
  exact he

/-- Theorem 3.2, finite construction and Example 3.3, with arbitrary admissible parameters. -/
theorem two_ball_counts : TwoBallCounts := by
  intro n m s r hm hrs
  exact ⟨twoBalls_smd n m s r, twoBalls_card n m hrs, twoBalls_sum_card n m hm hrs⟩

end Marton
