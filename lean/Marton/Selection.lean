import Marton.Chain
import Marton.Variance

/-! §5, after (5.10). Select k coordinates with the largest conditional entropies.
The fractional vector may still have surplus mass, charged at most one per unit.
-/
noncomputable section
open Finset
namespace Marton
variable {n k : ℕ}

/-- Theorem 5.1: an exchange argument for the k largest scores. -/
theorem top_scores (e : Fin n → ℝ) (hk : k ≤ n) :
    ∃ J : Coords n, J.card = k ∧ ∀ i ∈ J, ∀ j ∉ J, e j ≤ e i := by
  let S := (univ : Coords n).powersetCard k
  have hn : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨J,hJ,hmax⟩ := S.exists_max_image (fun J => ∑ i ∈ J, e i) hn
  have hj := (mem_powersetCard.mp hJ).2
  refine ⟨J, hj, ?_⟩
  intro i hi j hnj
  have hj' : j ∉ J.erase i := notMem_mono (erase_subset _ _) hnj
  have hs : insert j (J.erase i) ∈ S := by
    apply mem_powersetCard.mpr
    exact ⟨subset_univ _, by rw [card_insert_of_notMem hj', card_erase_add_one hi, hj]⟩
  have hm := hmax _ hs
  rw [sum_insert hj'] at hm
  linarith [J.sum_erase_add e hi]

/-- Theorem 5.1: choose a threshold separating selected and unselected scores,
including the case k = 0. -/
theorem top_threshold (e : Fin n → ℝ) (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ n) :
    ∃ J : Coords n, ∃ t : ℝ, J.card = k ∧ t ≤ 1 ∧
      (∀ i ∈ J, t ≤ e i) ∧ ∀ i ∉ J, e i ≤ t := by
  obtain ⟨J,hj,ht⟩ := top_scores e hk
  by_cases hn : J.Nonempty
  · obtain ⟨i,hi,hm⟩ := J.exists_min_image e hn
    exact ⟨J, e i, hj, (he i).2, hm, ht i hi⟩
  · exact ⟨J, 1, hj, le_rfl, fun i hi => (hn ⟨i,hi⟩).elim, fun i _ => (he i).2⟩

/-- Theorem 5.1: charge surplus above k at the threshold, bounded by one.
No unspecified rounding or choice of partial coordinates is needed. -/
theorem fractional_selection (e r : Fin n → ℝ) (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ n) (ht : (k:ℝ) ≤ ∑ i, r i) :
    ∃ J : Coords n, J.card = k ∧
      ∑ i, r i * e i ≤ (∑ i ∈ J, e i) + ((∑ i, r i) - k) := by
  obtain ⟨J,t,hj,ht1,hin,hout⟩ := top_threshold e he hk
  refine ⟨J,hj,?_⟩
  have hi (i : Fin n) : r i * (e i - t) ≤ if i ∈ J then e i - t else 0 := by
    split
    next h => exact mul_le_of_le_one_left (sub_nonneg.mpr (hin i h)) (hr i).2
    next h => exact mul_nonpos_of_nonneg_of_nonpos (hr i).1 (sub_nonpos.mpr (hout i h))
  have hsum := sum_le_sum (s := univ) (fun i _ => hi i)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_ite_mem, univ_inter, sum_const,
    nsmul_eq_mul, hj] at hsum
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr ht) ht1]

/-- Theorem 5.1: deterministic conversion from fractional conditional entropies
to the logarithm of an actual coordinate projection. -/
theorem fractional_trace {A : Family n} (ha : A.Nonempty) (p : Law (F2 n))
    (hp : p.SupportedOn A) (r : Fin n → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1)
    (hk : k ≤ n) (ht : (k:ℝ) ≤ ∑ i, r i) :
    ∃ J : Coords n, J.card = k ∧
      ∑ i, r i * p.bitH i ≤ lg (traceOn A J).card + ((∑ i, r i) - k) := by
  obtain ⟨J,hj,h⟩ := fractional_selection _ r p.bitH_mem hr hk ht
  exact ⟨J,hj, h.trans (add_le_add (p.bitH_le_trace ha hp J) le_rfl)⟩

/-- Theorem 5.1: the dimension budget fits in the ambient cube. -/
theorem Law.budget_le (p : Law (F2 n)) : ⌊p.ent⌋₊ ≤ n := by
  have he : p.ent ≤ (n : ℝ) := by
    rw [← p.sum_bitH]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := sum_le_sum (fun i _ => (p.bitH_mem i).2)
      _ = _ := by simp
  have hp : 0 ≤ p.ent := p.H_nonneg id
  exact_mod_cast (Nat.floor_le hp).trans he

/-- Theorem 5.1: one maximizing coordinate set works for every realized mask. -/
theorem best_trace (A : Family n) (hk : k ≤ n) :
    ∃ J : Coords n, J.card = k ∧ ∀ I : Coords n, I.card = k →
      lg (traceOn A I).card ≤ lg (traceOn A J).card := by
  let S := (univ : Coords n).powersetCard k
  have hn : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨J,hj,hm⟩ := S.exists_max_image (fun J => lg (traceOn A J).card) hn
  exact ⟨J, (mem_powersetCard.mp hj).2, fun I hi => hm I (mem_powersetCard.mpr ⟨subset_univ _,hi⟩)⟩

end Marton
