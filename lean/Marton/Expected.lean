import Marton.Rounding

/-! §5 after (5.11): sum the savings and assemble the rounded score. -/
noncomputable section
open Finset
namespace Marton
variable {n b k : ℕ} {s : Fin n → ℝ} {hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1}

/-- §5 (5.11): total expected saving on the prefix. -/
theorem saving_sum (A : Allocation hs b) (hV : b = n ∨ 9/4 ≤ cumVar s b)
    (hB : cumVar s b ≤ 5/2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (d : Fin n → ℝ) (hd : ∀ i, SlackBound (s i) (d i)) :
    t * (∑ i ∈ initial n b, d i) ≤ (maskLaw hs).avg (fun I =>
      ∑ i ∈ initial n b, (1-s i)*loss t (reserve s b) (s i) (A.g I)) := by
  have hb : 1 ≤ reserve s b := le_max_left _ _
  have hb' : reserve s b ≤ 5/2 := max_le (by norm_num) hB
  rw [mul_sum, Law.avg_sum]
  apply sum_le_sum
  intro i _
  rw [Law.avg_mul]
  exact saving_bit _ A.centered (A.second_le hV) A.bounded ht hb hb' (hs i) (hd i)

/-- §5.2: bound the unpaid excess on the prefix by 11/20. -/
theorem head_excess (hB : cumVar s b ≤ 5/2)
    (d : Fin n → ℝ) (hd : ∀ i, SlackBound (s i) (d i)) :
    ∑ i ∈ initial n b, d i ≤ 11/20 := by
  calc
    _ ≤ ∑ i ∈ initial n b, 11/50 * bv (s i) := sum_le_sum fun i _ => (hd i).1
    _ = 11/50 * cumVar s b := by rw [← mul_sum]; rfl
    _ ≤ _ := by linarith

/-- Theorem 5.1: coordinatewise expected payoff, combined for the reserve and suffix. -/
theorem paid_score (A : Allocation hs b) (d : Fin n → ℝ) (e : Coords n → Fin n → ℝ)
    (hh : ∀ I (i : Fin n), i.val < b → e I i = s i)
    (htail : ∀ i : Fin n, b ≤ i.val →
      s i^2 + d i ≤ (maskLaw hs).avg (fun I => A.r I i * e I i)) :
    ∑ i, (s i^2 + d i) ≤
      (maskLaw hs).avg (fun I => ∑ i, A.r I i * e I i) + ∑ i ∈ initial n b, d i := by
  have he : ∑ i ∈ initial n b, d i = ∑ i, if i ∈ initial n b then d i else 0 := by
    rw [sum_ite_mem, univ_inter]
  rw [Law.avg_sum, he, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i.val < b
  · have hm : (maskLaw hs).avg (fun I => A.r I i * e I i) = s i^2 := by
      simp_rw [fun I => A.head I i hi, fun I => hh I i hi]
      rw [Law.avg_mul', Law.avg_add, Law.avg_const, Law.avg_mul, A.centered]
      ring
    rw [hm, if_pos (mem_initial.mpr hi)]
  · rw [if_neg (mt mem_initial.mp hi), add_zero]
    exact htail i (le_of_not_gt hi)

/-- Theorem 5.1: abstract rounding lemma combining the pointwise score, the
conditional payments and (5.11). All sums are finite, including the empty prefix. -/
theorem expected_rounding (A : Allocation hs b) (hV : b = n ∨ 9/4 ≤ cumVar s b)
    (hB : cumVar s b ≤ 5/2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hk : k ≤ n) (heq : ∑ i, s i = (k:ℝ) + t)
    (d : Fin n → ℝ) (hd : ∀ i, SlackBound (s i) (d i))
    (e : Coords n → Fin n → ℝ) (he : ∀ I i, e I i ∈ Set.Icc (0:ℝ) 1)
    (hh : ∀ I (i : Fin n), i.val < b → e I i = s i)
    (htail : ∀ i : Fin n, b ≤ i.val →
      s i^2 + d i ≤ (maskLaw hs).avg (fun I => A.r I i * e I i))
    {C : ℝ} (hC : ∀ I (K : Coords n), K.card = k → ∑ i ∈ K, e I i ≤ C) :
    ∑ i, (s i^2 + d i) ≤ C + 1 := by
  let score := fun I => ∑ i, A.r I i * e I i
  let saving := fun I => ∑ i ∈ initial n b, (1-s i)*loss t (reserve s b) (s i) (A.g I)
  have hpt : (maskLaw hs).avg (fun I => score I + saving I) ≤
      (maskLaw hs).avg (fun _ => C+t) :=
    Law.avg_mono _ (fun I => pointwise_rounding A ht hk heq I (e I) (he I) (hh I) (hC I))
  rw [Law.avg_add, Law.avg_const] at hpt
  have hpay := paid_score A d e hh htail
  have hsave := saving_sum A hV hB ht d hd
  have hsmall := head_excess hB d hd
  have hprod := mul_nonneg (sub_nonneg.mpr ht.2)
    (sub_nonneg.mpr (show ∑ i ∈ initial n b, d i ≤ 1 by linarith))
  unfold score saving at hpt
  linarith

end Marton
