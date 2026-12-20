import Marton.TraceBudget
import Marton.MaskLoss
import Marton.Comparison

/-! Theorem 4.4. The estimates here are independent of the arithmetic
certificate for Lemma 5.3. -/
noncomputable section
namespace Marton
variable {n k : ℕ} {A : Family n}

/-- Theorem 4.4: (4.2) with two independent copies of the uniform law. -/
theorem uniform_random (ha : A.Nonempty) :
    let p := Law.uniform A ha
    lg A.card-p.dist ≤ (maskLaw p.bitH_mem).avg (fun I => lg (traceOn A I).card) := by
  let p := Law.uniform A ha
  have ht : p.ent = lg A.card := Law.uniform_ent A ha
  have he := random_projection A p p (Law.uniform_supported A ha)
  change p.ent+p.ent-p.sumEnt p ≤ (maskLaw p.bitH_mem).avg _ at he
  change lg A.card-p.dist ≤ (maskLaw p.bitH_mem).avg _
  unfold Law.dist
  linarith

/-- (4.6): the maximizing section has the desired size at the prescribed rank. -/
theorem mask_section (ha : A.Nonempty) (hd : IsDownset A) (hk : k ≤ n) :
    let p := Law.uniform A ha
    let ρ := maskAvg p.bitH (fun I => max ((I.card : ℝ)-k) 0)
    ∃ J : Coords n, J.card = k ∧ lg A.card-p.dist-ρ ≤ lg (sectionOn A J).card := by
  obtain ⟨J,hj,hm⟩ := best_adjusted ha hd hk
  let p := Law.uniform A ha
  let μ := maskLaw p.bitH_mem
  have hh := μ.avg_mono (f := fun I => lg (traceOn A I).card - max ((I.card:ℝ)-k) 0)
    (g := fun _ => lg (sectionOn A J).card) hm
  rw [Law.avg_sub,Law.avg_const] at hh
  exact ⟨J,hj,(sub_le_sub (uniform_random ha) le_rfl).trans hh⟩

/-- (4.6): count disjoint translates for the very same coordinate set. -/
theorem projection_of_section (ha : A.Nonempty) (hd : IsDownset A) {J : Coords n}
    {d : ℝ} (h : lg A.card-d ≤ lg (sectionOn A J).card) :
    lg (projCount A (E J)) ≤ lg (doubling A)+d := by
  have he := lg_mono_nat
    (Nat.mul_pos (projCount_pos ha (E J)) (hd.section_nonempty ha J).card_pos)
    (section_mul_bound A J)
  rw [lg_nat_mul (projCount_pos ha _) (hd.section_nonempty ha J).card_pos] at he
  rw [lg_doubling ha]
  linarith

/-- Theorem 4.4: the supporting line at t bounds all traces and is affine
under the mask expectation. There is no rounding loss in D. -/
theorem downset_dense_le (ha : A.Nonempty) (hd : IsDownset A) :
    denseCost A ≤ (Law.uniform A ha).dist := by
  let p := Law.uniform A ha
  let μ := maskLaw p.bitH_mem
  obtain ⟨u,a,h⟩ := (b_unit ha).contact (lg_card_mem ha)
  have he : μ.avg (fun I => (I.card:ℝ)) = lg A.card :=
    (fluctuation p).1.trans (Law.uniform_ent A ha)
  have hm := μ.avg_mono (f := fun I => lg (traceOn A I).card) (g := fun I => u+a*I.card)
    (fun I => (trace_le_b ha hd I).trans (h.major _ (by simpa using I.card_le_univ)))
  rw [Law.avg_add,Law.avg_const,Law.avg_mul,he] at hm
  rw [h.dense]
  exact sub_le_comm.mp ((uniform_random ha).trans hm)

/-- Theorem 4.4: rate bound for every nonempty downset. -/
theorem downset_rate_le (ha : A.Nonempty) (hd : IsDownset A) :
    tensorRate A ≤ lg (doubling A)+(Law.uniform A ha).dist :=
  (dense_rate_bounds ha).2.trans (add_le_add_left (downset_dense_le ha hd) _)

/-- Theorem 4.4: all the bounds (4.6), (4.7) and the unrounded estimates. -/
theorem downset_projection : DownsetProjection := by
  intro n A ha hd
  let p := Law.uniform A ha
  let k := Nat.log 2 A.card
  obtain ⟨J,hj,hm⟩ := mask_section ha hd (budget ha).2.2
  refine ⟨⟨J,hj,hm,?_⟩,?_,downset_dense_le ha hd,downset_rate_le ha hd⟩
  · rw [add_assoc]
    apply projection_of_section ha hd
    rwa [← sub_sub]
  · have he := p.mask_loss k
    rw [show p.ent = lg A.card from Law.uniform_ent A ha] at he
    exact he

end Marton
