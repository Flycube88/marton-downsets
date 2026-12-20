import Marton.HullLimits
import Marton.Selection

/-! Theorem 4.4: deleting coordinates and counting complementary traces. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n k : ℕ} {I J : Coords n} {A : Family n}

/-- Theorem 4.4: adding coordinates only enlarges a section. -/
theorem section_subset (A : Family n) (h : I ⊆ J) : sectionOn A I ⊆ sectionOn A J := by
  intro x hx
  obtain ⟨ha,hi⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨ha,mem_E_iff_supp.mpr (Subset.trans (mem_E_iff_supp.mp hi) h)⟩

/-- Theorem 4.4: for downsets projection to the quotient by E_J is
exactly the section on the complementary coordinates. -/
theorem IsDownset.proj_eq_section (hd : IsDownset A) (J : Coords n) :
    projCount A (E J) = (sectionOn A Jᶜ).card := by
  apply le_antisymm
  · apply projCount_of_centers
    intro x hx
    refine ⟨mask Jᶜ x,mem_filter.mpr ⟨hd.mask_mem hx _,mask_mem_E _ _⟩,?_⟩
    rw [show x - mask Jᶜ x = mask J x from sub_eq_iff_eq_add.mpr (mask_sum x J).symm]
    exact mask_mem_E J x
  · have hi : IndependentCoords (E J) Jᶜ := by
      intro x hx hy
      exact (mask_eq_self hy).symm.trans (mask_other hx)
    rw [← hi.count (A := sectionOn A Jᶜ) (fun _ h => (mem_filter.mp h).2)]
    exact projCount_mono (filter_subset _ _) _

/-- (4.6): deletion of d coordinates costs at most a factor of 2^d. -/
theorem section_delete (hd : IsDownset A) (I J : Coords n) :
    (sectionOn A J).card ≤ (sectionOn A I).card * 2^(J \ I).card := by
  rw [← card_cubeOn,← card_product]
  refine card_le_card_of_injOn (fun x => (mask I x,mask Iᶜ x)) ?_ ?_
  · intro x hx
    obtain ⟨ha,hj⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_filter.mpr ⟨hd.mask_mem ha I,mask_mem_E _ _⟩,mem_cubeOn.mpr ?_⟩
    intro i hi
    by_cases he : i ∈ I
    · simp [mask,he]
    · have hji : i ∉ J := fun h => hi (mem_sdiff.mpr ⟨h,he⟩)
      simp [mask,(mem_E.mp hj) i hji]
  · intro x _ y _ he
    have h1 : mask I x = mask I y := congrArg Prod.fst he
    have h2 : mask Iᶜ x = mask Iᶜ y := congrArg Prod.snd he
    exact (mask_sum x I).symm.trans ((congrArg₂ (· + ·) h1 h2).trans (mask_sum y I))

/-- (4.6): adjust any realized mask to size k with the stated pointwise cost. -/
theorem trace_adjust (ha : A.Nonempty) (hd : IsDownset A) (hk : k ≤ n) (I : Coords n) :
    ∃ J : Coords n, J.card = k ∧
      lg (traceOn A I).card - max ((I.card:ℝ)-k) 0 ≤ lg (traceOn A J).card := by
  rcases le_total I.card k with hl|hl
  · obtain ⟨J,hj,hc⟩ := exists_superset_card_eq hl (by simpa using hk : k ≤ Fintype.card (Fin n))
    refine ⟨J,hc,?_⟩
    rw [hd.trace_eq_section,hd.trace_eq_section,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hl)),
      sub_zero]
    exact lg_mono_nat (hd.section_nonempty ha I).card_pos (card_le_card (section_subset A hj))
  · obtain ⟨J,hj,hc⟩ := exists_subset_card_eq hl
    have he := lg_mono_nat (hd.section_nonempty ha I).card_pos (section_delete hd J I)
    rw [lg_nat_mul (hd.section_nonempty ha J).card_pos (by positivity),lg_two_pow,
      card_sdiff_of_subset hj,hc,Nat.cast_sub hl] at he
    refine ⟨J,hc,?_⟩
    rw [hd.trace_eq_section,hd.trace_eq_section,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hl))]
    linarith

/-- (4.6): a single maximizing trace works simultaneously for all masks. -/
theorem best_adjusted (ha : A.Nonempty) (hd : IsDownset A) (hk : k ≤ n) :
    ∃ J : Coords n, J.card = k ∧ ∀ I : Coords n,
      lg (traceOn A I).card - max ((I.card:ℝ)-k) 0 ≤ lg (sectionOn A J).card := by
  obtain ⟨J,hj,hm⟩ := best_trace A hk
  refine ⟨J,hj,?_⟩
  intro I
  obtain ⟨U,hu,he⟩ := trace_adjust ha hd hk I
  rw [← hd.trace_eq_section]
  exact he.trans (hm _ hu)

end Marton
