import Marton.Redistribute

/-! §5.2. Reverse allocation of the dimension, Lemma 5.4. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ} {s : Fin n → ℝ} {hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1}
namespace Allocation

/-- Lemma 5.4: extend the allocation of a suffix by one position. -/
theorem previous (i : Fin n) (hV : 9/4 ≤ cumVar s i.val) (A : Allocation hs (i.val+1)) :
    Nonempty (Allocation hs i.val) := by
  let V := cumVar s i.val
  have hpos : 0 < V := by unfold V; linarith
  have hlarge : 9/4 ≤ cumVar s (i.val+1) :=
    hV.trans (cumVar_mono hs (Nat.le_succ _))
  obtain ⟨D, hd, hb, hm⟩ := choose_amplitude hs A.g _ A.dep A.bounded
    (A.second_le (Or.inr hlarge))
  let z := shock s i D
  let g' := fun I => A.g I - z I / V
  let r' := fun I => redistribute s i (A.r I) (z I)
  have hmark (I) : mark i I = 0 ∨ mark i I = 1 := by unfold mark; split <;> simp
  have hg (I) : |g' I| ≤ 1 :=
    state_step_bound (hs i) (hb I).1 (hb I).2.2 (hmark I) hV
  have hpre (I) (j : Fin n) (hj : j.val < i.val) :
      r' I j = s j + bv (s j) * g' I := by
    dsimp only [r',g',V]
    rw [redistribute_before hj, A.head I j (by omega)]
    ring
  have hcur (I) : r' I i = s i + bv (s i)*A.g I + z I := by
    unfold r'
    rw [redistribute_here, A.head I i (by omega)]
  have hsuf (I) (j : Fin n) (hj : i.val < j.val) : r' I j = A.r I j :=
    redistribute_after hj _ _
  refine ⟨⟨r', g', reverse_dep hd A.dep V, hg, ?_, ?_, ?_,
    fun I => (redistribute_total i (A.r I) (z I) hpos).trans (A.total I), hpre, ?_⟩⟩
  · change (maskLaw hs).avg (fun I => A.g I - z I / V) = 0
    simp only [div_eq_mul_inv]
    rw [Law.avg_sub, Law.avg_mul', A.centered, show (maskLaw hs).avg z = 0 from shock_mean hs hd]
    ring
  · have hD2 := amplitude_sq _ _ (fun I => ⟨(hb I).1,(hb I).2.1⟩) hm
    have hz2 := shock_sq hs hd hD2
    have hvar := div_le_div_of_nonneg_right hz2 (sq_nonneg (cumVar s i.val))
    have hstep := variance_step_bound (bv_nonneg (hs i)) (bv_le _) hV
    have hsec := A.second
    rw [cumVar_succ] at hsec
    dsimp only [g',z,V]
    rw [reverse_variance hs hd A.dep]
    linarith
  · intro I j
    by_cases he : j = i
    · subst j
      rw [hcur]
      exact perturbed_mem (hs i) (A.bounded I) (hb I).1 (hb I).2.2 (hmark I)
    by_cases hlt : j.val < i.val
    · rw [hpre I j hlt]
      exact head_mem (hs j) (hg I)
    · rw [hsuf I j (by omega)]
      exact A.mem I j
  · intro j hj e he
    by_cases hji : j = i
    · subst j
      simp_rw [hcur]
      exact reverse_payoff hs hd A.dep he A.centered hm
    · have hlt : i.val < j.val := by omega
      simp_rw [fun I => hsuf I j hlt]
      exact A.tail j hlt e he

/-- Lemma 5.4: reverse induction from n down to the stopping point b. -/
theorem exists_at (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    (b : ℕ) (hb : b ≤ n) (hV : b = n ∨ 9/4 ≤ cumVar s b) :
    Nonempty (Allocation hs b) := by
  refine Nat.decreasingInduction' (P := fun k => Nonempty (Allocation hs k)) ?_ hb ⟨start hs⟩
  intro k hk hbk hex
  obtain ⟨A⟩ := hex
  have hv : 9/4 ≤ cumVar s k := by
    rcases hV with he | hv
    · omega
    · exact hv.trans (cumVar_mono hs hbk)
  exact previous ⟨k,hk⟩ hv A

end Allocation

/-- Lemma 5.4, tested on each prefix event, including zero-probability events. -/
theorem reverse_allocation : ReverseAllocation := by
  intro n s hs b hb hV _
  obtain ⟨A⟩ := Allocation.exists_at hs b hb hV
  refine ⟨A.r, A.g, A.mem, A.total, ?_, A.head, A.centered, A.bounded, A.second_le hV⟩
  intro i hi J
  let e (I : Coords n) : ℝ := if I ∩ initial n (i.val+1) = J then 1 else 0
  have he : Depends (initial n (i.val+1)) e := by
    intro I K he
    have h : I ∩ initial n (i.val+1) = K ∩ initial n (i.val+1) := by
      ext j
      by_cases hj : j ∈ initial n (i.val+1)
      · simp only [mem_inter, he j hj]
      · simp only [mem_inter, hj, and_false]
    simp only [e, h]
  have heq := A.tail i hi e he
  have hid (I : Coords n) :
      (if I ∩ initial n (i.val+1) = J then
        A.r I i - (s i + alpha * ((if i ∈ I then 1 else 0) - s i)) else 0) =
      A.r I i*e I - reward s i I*e I := by
    unfold e reward mark
    split <;> simp
  change (maskLaw hs).avg _ = 0
  simp_rw [hid]
  rw [Law.avg_sub, heq, sub_self]

end Marton
