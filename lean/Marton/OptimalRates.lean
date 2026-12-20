import Marton.AsymptoticUpper
import Marton.DenseLimits

/-! Equations (4.8) and (1.1), independent of the fixed-constant proof.
Use a single filter across all dimensions to express K → ∞. -/
noncomputable section
open Filter
open scoped Topology
namespace Marton
variable {C : ClassOfFamilies}

/-- Theorem 4.4: it suffices to work with any subclass of downsets
which contains all the shift-minimal downsets. -/
structure BetweenClasses (C : ClassOfFamilies) : Prop where
  down : ∀ {n : ℕ} {A : Family n}, C n A → IsDownset A
  smd : ∀ {n : ℕ} {A : Family n}, IsShiftMinimalDownset A → C n A

/-- (1.1): both inclusions for the class of downsets. -/
theorem downset_class : BetweenClasses (fun _ => IsDownset) :=
  ⟨fun h => h,fun h => h.1⟩

/-- (1.1): both inclusions for the class of shift-minimal downsets. -/
theorem smd_class : BetweenClasses (fun _ => IsShiftMinimalDownset) :=
  ⟨fun h => h.1,fun h => h⟩

/-- (4.8): nonempty members of a class in arbitrary ambient dimension. -/
structure FamilyPoint (C : ClassOfFamilies) where
  n : ℕ
  A : Family n
  nonempty : A.Nonempty
  member : C n A

/-- (4.8): the filter selects families with arbitrarily large doubling. -/
def largeDoubling (C : ClassOfFamilies) : Filter (FamilyPoint C) :=
  comap (fun x => doubling x.A) atTop

/-- (4.8): the explicit sequence converges to the large-doubling filter.
In particular this is a nontrivial filter. -/
theorem BetweenClasses.example_tendsto (h : BetweenClasses C) :
    Tendsto (fun m => (⟨_,exampleFamily m,example_nonempty m,h.smd (example_smd m)⟩ : FamilyPoint C))
      atTop (largeDoubling C) := by
  rw [largeDoubling,tendsto_comap_iff]
  exact doubling_top

/-- (4.8): witnesses above every prescribed doubling threshold. -/
theorem BetweenClasses.lower_witness (h : BetweenClasses C) (ε : ℝ) (he : 0 < ε) (M : ℝ) :
    ∃ (n : ℕ) (A : Family n), A.Nonempty ∧ C n A ∧ 1 < doubling A ∧ M ≤ doubling A ∧
      2-ε ≤ lg (coverNumber A)/lg (doubling A) := by
  obtain ⟨m,hm1,hm2,hm3⟩ := ((doubling_top.eventually_gt_atTop 1).and
    ((doubling_top.eventually_ge_atTop M).and
      (cover_ratio_limit.eventually_const_le (by linarith : 2-ε < 2)))).exists
  exact ⟨_,_,example_nonempty m,h.smd (example_smd m),hm1,hm2,hm3⟩

/-- Theorem 4.4, (4.8): literal limsup across the dependent type of all
eligible families, as their doubling constants tend to infinity. -/
theorem BetweenClasses.limsup_eq_two (h : BetweenClasses C) :
    limsup (fun x : FamilyPoint C => lg (coverNumber x.A) / lg (doubling x.A))
      (largeDoubling C) = 2 := by
  let f := fun x : FamilyPoint C => lg (coverNumber x.A)/lg (doubling x.A)
  have hu (ε : ℝ) (he : 0 < ε) : ∀ᶠ x in largeDoubling C, f x ≤ 2+ε := by
    obtain ⟨M,_,hm⟩ := downset_upper_threshold ε he
    apply eventually_comap.mpr
    filter_upwards [eventually_ge_atTop M] with y hy
    intro x hx
    exact hm _ x.A x.nonempty (h.down x.member) (hx.symm ▸ hy)
  rw [limsup_eq]
  refine IsGLB.csInf_eq ?_ ⟨_,hu 1 zero_lt_one⟩
  constructor
  · intro b hb
    have he := h.example_tendsto.eventually (show ∀ᶠ x in largeDoubling C, f x ≤ b from hb)
    exact le_of_tendsto cover_ratio_limit he
  · intro b hb
    by_contra! hh
    have he := hb (show 2+(b-2)/2 ∈ {z | ∀ᶠ x in largeDoubling C, f x ≤ z} from
      hu _ (by linarith))
    linarith

/-- Theorem 4.4, (4.8): exact supremum over all positive logarithmic
doubling constants. The upper bound uses the unrounded rate inequality. -/
theorem BetweenClasses.rate_sup (h : BetweenClasses C) :
    sSup {v : ℝ | ∃ (n : ℕ) (A : Family n), A.Nonempty ∧ C n A ∧
      1 < doubling A ∧ v = tensorRate A / lg (doubling A)} = 2 := by
  obtain ⟨m,hm⟩ := (doubling_top.eventually_gt_atTop 1).exists
  refine IsLUB.csSup_eq ?_ ⟨_,_,_,example_nonempty m,h.smd (example_smd m),hm,rfl⟩
  constructor
  · rintro _ ⟨n,A,ha,hc,hk,rfl⟩
    exact (div_le_iff₀ (Real.logb_pos (by norm_num) hk)).mpr
      (downset_rate_two ha (h.down hc))
  · intro b hb
    apply le_of_tendsto rate_ratio_limit
    filter_upwards [doubling_top.eventually_gt_atTop 1] with i hi
    exact hb ⟨_,_,example_nonempty i,h.smd (example_smd i),hi,rfl⟩

end Marton
