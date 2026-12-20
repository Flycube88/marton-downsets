import Marton.Comparison

/-! Lemmas 4.3 and 5.4. Elementary facts about Bernoulli variances. -/
noncomputable section
open Finset
namespace Marton

/-- §5.2: Bernoulli variance. -/
def bv (s : ℝ) := s*(1-s)

/-- Lemma 5.4: admissible variance. -/
theorem bv_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ bv x :=
  mul_nonneg hx.1 (sub_nonneg.mpr hx.2)

/-- Lemma 5.4: maximal variance of one bit. -/
theorem bv_le (x : ℝ) : bv x ≤ 1/4 := by
  unfold bv
  nlinarith [sq_nonneg (x-1/2)]

variable {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)

/-- Lemma 5.4: cumulative variance at zero. -/
@[simp] theorem cumVar_zero (s : Fin n → ℝ) : cumVar s 0 = 0 := by simp [cumVar]

/-- Lemma 5.4: cumulative variance recursion. -/
theorem cumVar_succ (s : Fin n → ℝ) (i : Fin n) :
    cumVar s (i.val+1) = cumVar s i.val + bv (s i) := by
  unfold cumVar bv
  rw [initial_succ, sum_insert (notMem_initial i), add_comm]

include hs in
/-- Lemma 5.4: cumulative variance increases with the prefix length. -/
theorem cumVar_mono : Monotone (cumVar s) := by
  intro k l hkl
  unfold cumVar
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun i hi => mem_initial.mpr ((mem_initial.mp hi).trans_le hkl)
  · exact fun i _ _ => bv_nonneg (hs i)

/-- Lemma 5.4: choose the first crossing, or stop at n when there is none. -/
theorem exists_cut :
    ∃ b : ℕ, b ≤ n ∧ (b = n ∨ 9/4 ≤ cumVar s b) ∧
      (∀ j < b, cumVar s j < 9/4) ∧ cumVar s b ≤ 5/2 := by
  let P := fun b => b = n ∨ 9/4 ≤ cumVar s b
  have hex : ∃ b, P b := ⟨n, Or.inl rfl⟩
  let b := Nat.find hex
  have hb : b ≤ n := Nat.find_min' hex (Or.inl rfl)
  have hlt (j) (hj : j < b) : cumVar s j < 9/4 :=
    lt_of_not_ge (fun h => Nat.find_min hex hj (Or.inr h))
  refine ⟨b, hb, Nat.find_spec hex, hlt, ?_⟩
  by_cases hz : b = 0
  · rw [hz, cumVar_zero]; norm_num
  · let i : Fin n := ⟨b-1, by omega⟩
    have he : b = i.val+1 := by dsimp [i]; omega
    have hl := hlt i.val (by omega)
    rw [he, cumVar_succ]
    linarith [bv_le (s i)]

/-- §5: dependence on the current bit alone. -/
theorem mark_dep (i : Fin n) : Depends {i} (mark i) := by
  intro I J he
  simp [mark, he i (mem_singleton_self _)]

/-- Lemma 4.3: the variance of one mask bit. -/
theorem avg_mark_sq (i : Fin n) :
    (maskLaw hs).avg (fun I => (mark i I - s i)^2) = bv (s i) := by
  rw [mask_resample hs i]
  simp only [mark, if_neg (notMem_erase _ _), if_pos (mem_insert_self _ _), Law.avg_const]
  unfold bv
  ring

/-- Lemma 4.3: centering. -/
theorem avg_mark_center (i : Fin n) :
    (maskLaw hs).avg (fun I => mark i I - s i) = 0 := by
  rw [Law.avg_sub, avg_mark, Law.avg_const, sub_self]

/-- Lemma 4.3: number of selected positions as an indicator sum. -/
theorem sum_mark (I : Coords n) : ∑ i, mark i I = I.card := by
  simp [mark]

/-- Lemma 4.3: expected dimension. -/
theorem expected_size : (maskLaw hs).avg (fun I => (I.card : ℝ)) = ∑ i, s i := by
  simp_rw [← sum_mark]
  rw [Law.avg_sum]
  simp only [avg_mark]

/-- Lemma 4.3: distinct centered coordinates are orthogonal. -/
theorem centered_pair (i j : Fin n) (hne : i ≠ j) :
    (maskLaw hs).avg (fun I => (mark i I - s i)*(mark j I - s j)) = 0 := by
  have hd (k : Fin n) : Depends {k} (fun I => mark k I - s k) := by
    intro I J he
    simp only [mark_dep k I J he]
  rw [mask_independent hs (hd i) (hd j) (by simp [hne.symm]), avg_mark_center, zero_mul]

/-- Lemma 4.3: exact variance formula for the dimension. -/
theorem variance_size :
    (maskLaw hs).avg (fun I => ((I.card : ℝ) - ∑ i, s i)^2) = ∑ i, bv (s i) := by
  let d (i : Fin n) (I : Coords n) := mark i I - s i
  have he (I : Coords n) : ((I.card : ℝ) - ∑ i, s i)^2 = ∑ i, ∑ j, d i I*d j I := by
    unfold d
    simp only [← mul_sum, ← sum_mul, sum_sub_distrib, sum_mark, sq]
  simp_rw [he]
  rw [Law.avg_sum]
  apply sum_congr rfl
  intro i _
  rw [Law.avg_sum, sum_eq_single i]
  · simp only [d, ← sq]
    exact avg_mark_sq hs i
  · exact fun j _ hne => centered_pair hs i j hne.symm
  · simp

end Marton
