import Marton.Saving
import Marton.Selection

/-! §5.2: take the k best conditional entropies after using the reserve. -/
noncomputable section
open Finset
namespace Marton
variable {n k : ℕ} {s : Fin n → ℝ} {hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1}

/-- Theorem 5.1: the cap used to compute ℓ_i. -/
def reserve (s : Fin n → ℝ) (b : ℕ) := max 1 (cumVar s b)

/-- Theorem 5.1: ℓ_i over the prefix takes at most θ units. -/
theorem loss_sum_le (s : Fin n → ℝ) (b : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (g : ℝ) :
    ∑ i ∈ initial n b, loss t (reserve s b) (s i) g ≤ t := by
  have hb : 1 ≤ reserve s b := le_max_left _ _
  have hp : 0 < reserve s b := by linarith
  calc
    _ ≤ ∑ i ∈ initial n b, t * bv (s i) / reserve s b :=
      sum_le_sum fun i _ => min_le_right _ _
    _ = t * cumVar s b / reserve s b := by
      rw [← sum_div, ← mul_sum]
      rfl
    _ ≤ t := (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)

/-- Theorem 5.1: accounting identity for a fractional allocation after removal
of ℓ_i, with possible surplus. -/
theorem rounded_score (e r : Fin n → ℝ) (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ n)
    (J : Coords n) (l : Fin n → ℝ) (hl : ∀ i ∈ J, 0 ≤ l i ∧ l i ≤ r i)
    (ht : (k:ℝ) + (∑ i ∈ J, l i) ≤ ∑ i, r i) :
    ∃ K : Coords n, K.card = k ∧
      (∑ i, r i * e i) + (∑ i ∈ J, (1-e i)*l i) ≤
        (∑ i ∈ K, e i) + ((∑ i, r i) - k) := by
  let r' := fun i => r i - (if i ∈ J then l i else 0)
  have hr' (i) : r' i ∈ Set.Icc (0:ℝ) 1 := by
    unfold r'
    split
    next hi => exact ⟨sub_nonneg.mpr (hl i hi).2, (sub_le_self _ (hl i hi).1).trans (hr i).2⟩
    next => simpa using hr i
  have heq : ∑ i, r' i = (∑ i, r i) - ∑ i ∈ J, l i := by
    unfold r'
    rw [sum_sub_distrib, sum_ite_mem, univ_inter]
  have heq' : ∑ i, r' i * e i = (∑ i, r i * e i) - ∑ i ∈ J, l i * e i := by
    simp only [r', sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_mem, univ_inter]
  obtain ⟨K,hK,hscore⟩ := fractional_selection e r' he hr' hk (by rw [heq]; linarith)
  refine ⟨K,hK,?_⟩
  rw [heq,heq'] at hscore
  simp only [sub_mul, one_mul, sum_sub_distrib, mul_comm (e _) (l _)]
  linarith

/-- Theorem 5.1: pointwise trace estimate, before taking expectations. -/
theorem pointwise_rounding {b : ℕ} (a : Allocation hs b)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ n)
    (heq : ∑ i, s i = (k:ℝ) + t) (I : Coords n) (e : Fin n → ℝ)
    (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1) (hh : ∀ i : Fin n, i.val < b → e i = s i)
    {C : ℝ} (hC : ∀ K : Coords n, K.card = k → ∑ i ∈ K, e i ≤ C) :
    (∑ i, a.r I i * e i) +
      (∑ i ∈ initial n b, (1-s i)*loss t (reserve s b) (s i) (a.g I)) ≤ C + t := by
  let l := fun i => loss t (reserve s b) (s i) (a.g I)
  have hl (i) (hi : i ∈ initial n b) : 0 ≤ l i ∧ l i ≤ a.r I i := by
    have hl' := a.head I i (mem_initial.mp hi)
    have hpos := (budget_per_bit ht (show 1 ≤ reserve s b from le_max_left _ _) (hs i)).1
    unfold l loss
    rw [← hl']
    exact ⟨le_min (a.mem I i).1 hpos, min_le_left _ _⟩
  have htotal := (a.total I).trans heq
  have hsum : ∑ i ∈ initial n b, l i ≤ t := loss_sum_le s b ht.1 _
  obtain ⟨K,hK,hscore⟩ :=
    rounded_score e (a.r I) he (a.mem I) hk (initial n b) l hl (by linarith)
  have hreplace : ∑ i ∈ initial n b, (1-e i)*l i = ∑ i ∈ initial n b, (1-s i)*l i :=
    sum_congr rfl (fun i hi => by rw [hh i (mem_initial.mp hi)])
  rw [hreplace, htotal] at hscore
  change (∑ i, a.r I i * e i) + (∑ i ∈ initial n b, (1-s i)*l i) ≤ _
  linarith [hC K hK]

end Marton
