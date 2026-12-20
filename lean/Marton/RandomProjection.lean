import Marton.Split
import Marton.Targets

/-! Theorem 4.2 from the scalar comparison in Lemma 4.1. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ}

/-- §4 (4.3): apply Lemma 4.1 at a given history of the first sample.
The histories of the second sample are averaged using Jensen. -/
theorem conditional_binary (hb : BinaryComparison) (q : Law (F2 n)) (i : Fin n)
    {a : ℝ} (ha : a ∈ halfRange) :
    h a + q.bitH i - q.avg (fun y => h (star a (q.minority i y))) ≤ psi (q.bitH i) a := by
  obtain ⟨hc,he⟩ := hb a ha
  have hq (y) : h (q.minority i y) ∈ Set.Ici (0:ℝ) := by
    rw [Law.minority, h_small]
    exact (h_mem (q.nextP_mem i y)).1
  have hj := q.jensen (X := fun y => h (q.minority i y)) hc hq
  rw [q.avg_h_minority] at hj
  refine le_trans ?_ hj
  have hm := q.avg_mono (f := fun y => h a + h (q.minority i y) - h (star a (q.minority i y)))
    (g := fun y => psi (h (q.minority i y)) a)
    (fun y => he _ (q.minority_mem i y))
  rwa [Law.avg_sub, Law.avg_add, Law.avg_const, q.avg_h_minority] at hm

/-- §4 (4.3): average over the first sample as well. -/
theorem mixed_bit_lower (hb : BinaryComparison) (p q : Law (F2 n)) (i : Fin n) :
    p.bitH i + q.bitH i - p.mixedBit q i ≤
      p.avg (fun x => psi (q.bitH i) (p.minority i x)) := by
  have hh := p.avg_mono (f := fun x => h (p.minority i x) + q.bitH i -
      q.avg (fun y => h (star (p.minority i x) (q.minority i y))))
    (g := fun x => psi (q.bitH i) (p.minority i x))
    (fun x => conditional_binary hb q i (p.minority_mem i x))
  rw [Law.avg_sub, Law.avg_add, p.avg_h_minority, Law.avg_const] at hh
  rw [Law.mixedBit, Law.avg_prod]
  exact hh

/-- Theorem 4.2: the averaged entropy contribution of a selected bit. -/
theorem random_bit_payoff (p q : Law (F2 n)) (i : Fin n) :
    let R := (randomSplit q.bitH_mem).toRule p
    (maskLaw q.bitH_mem).avg (fun I => if i ∈ I then (R.tilt I).bitH i else 0) =
      p.avg (fun x => psi (q.bitH i) (p.minority i x)) := by
  let D := randomSplit q.bitH_mem
  let c (b : Bool) : ℝ := if b then 1 else 0
  have he := D.payoff p q.bitH_mem i c
  dsimp only
  calc
    _ = (maskLaw q.bitH_mem).avg
        (fun I => c (decide (i ∈ I)) * ((D.toRule p).tilt I).bitH i) := by
      apply Law.avg_congr
      intro I _
      by_cases hi : i ∈ I <;> simp [hi, c, D]
    _ = _ := by
      rw [he]
      simp [c, D, randomSplit, psi, selected]

/-- (4.2). All hypotheses other than the binary comparison have been discharged. -/
theorem random_projection_of_binary (hb : BinaryComparison) : RandomProjection := by
  intro n A p q hp
  have ha : A.Nonempty := by
    by_contra he
    have hzero (x) : p.w x = 0 := hp x (fun hx => he ⟨x,hx⟩)
    have ht := p.total
    simp [hzero] at ht
  let R := (randomSplit q.bitH_mem).toRule p
  let M := maskLaw q.bitH_mem
  calc
    p.ent + q.ent - p.sumEnt q ≤ ∑ i, (p.bitH i + q.bitH i - p.mixedBit q i) := by
      rw [sum_sub_distrib, sum_add_distrib, Law.sum_bitH, Law.sum_bitH]
      linarith [p.sum_mixedBit_le q]
    _ ≤ ∑ i, M.avg (fun I => if i ∈ I then (R.tilt I).bitH i else 0) := by
      apply sum_le_sum
      intro i _
      exact (mixed_bit_lower hb p q i).trans_eq (random_bit_payoff p q i).symm
    _ = M.avg (fun I => ∑ i ∈ I, (R.tilt I).bitH i) := by
      rw [← M.avg_sum univ (fun I i => if i ∈ I then (R.tilt I).bitH i else 0)]
      apply Law.avg_congr
      intro I _
      rw [sum_ite_mem, univ_inter]
    _ ≤ M.avg (fun I => lg (traceOn A I).card) := by
      apply Law.avg_mono
      intro I
      exact (R.tilt I).bitH_le_trace ha (R.tilt_supported hp I) I

end Marton
