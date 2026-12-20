import Marton.HullLimits

/-! §2 and the paragraph after Example 3.3. Match P and F with the
optimization over subgroups and identify the maximal coordinate fiber. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n : ℕ} {A : Family n}

/-- §2: logarithmic loss relative to the size of the family. -/
def rMinus (A : Family n) (H : AddSubgroup (F2 n)) := lg A.card-maxSectionLog A H

/-- §2: logarithmic loss relative to the volume of the direction. -/
def rPlus (A : Family n) (H : AddSubgroup (F2 n)) := (dim H:ℝ)-maxSectionLog A H

/-- §2: the dimension minimum for P is the actual optimum over all subgroups. -/
theorem peak_direction_min (A : Family n) :
    IsLeast {v | ∃ H : AddSubgroup (F2 n), v = max (rMinus A H) (rPlus A H)} (peakCost A) := by
  constructor
  · obtain ⟨k,hk,he⟩ := (peak_minimum A).1
    obtain ⟨H,hh,ht⟩ := b_attained A hk
    exact ⟨H,by rw [he,rMinus,rPlus,max_sub_sub_right,ht,dim_of_order hh]⟩
  · rintro _ ⟨H,rfl⟩
    rw [rMinus,rPlus,max_sub_sub_right]
    exact (peak_le _ (dim_le H)).trans (sub_le_sub_left (le_b A (order_dim H)) _)

/-- §2: F_α is the optimum weighted sum of the two losses. -/
theorem slope_direction_min (A : Family n) (a : ℝ) :
    IsLeast {v | ∃ H : AddSubgroup (F2 n), v = (1-a)*rMinus A H + a*rPlus A H}
      (slopeCost A a) := by
  constructor
  · obtain ⟨k,hk,he⟩ := (slope_minimum A a).1
    obtain ⟨H,hh,ht⟩ := b_attained A hk
    exact ⟨H,by rw [he,rMinus,rPlus,ht,dim_of_order hh]; ring⟩
  · rintro _ ⟨H,rfl⟩
    rw [rMinus,rPlus]
    linarith [slope_le A a (dim_le H),le_b A (order_dim H)]

/-- §2: the maximum over slopes is attained, agreeing with the supremum. -/
theorem dense_maximum (ha : A.Nonempty) :
    IsGreatest (slopeCost A '' Set.Icc 0 1) (denseCost A) := by
  obtain ⟨u,a,h⟩ := (b_unit ha).contact (lg_card_mem ha)
  have hh (c : ℝ) : slopeCost A c ≤ denseCost A := by
    rw [h.dense]
    have he := h.compare (w := (1-c)*lg A.card - slopeCost A c) (c := c)
      (fun k hk => by linarith [slope_le A c hk])
    linarith
  constructor
  · refine ⟨a,h.slope,le_antisymm (hh a) ?_⟩
    obtain ⟨k,hk,he⟩ := (slope_minimum A a).1
    rw [h.dense]
    linarith [h.major k hk]
  · rintro _ ⟨c,_,rfl⟩
    exact hh c

/-- §2 and §3: the weighted cost cannot exceed the peak cost. -/
theorem dense_le_peak (ha : A.Nonempty) : denseCost A ≤ peakCost A := by
  obtain ⟨a,ha',he⟩ := (dense_maximum ha).1
  obtain ⟨k,hk,hp⟩ := (peak_minimum A).1
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (lg A.card) (k:ℝ)) (sub_nonneg.mpr ha'.2)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (lg A.card) (k:ℝ)) ha'.1
  linarith [slope_le A a hk]

/-- §§3–4: for a downset the zero translate of a coordinate direction
maximizes its affine fiber among all translates. -/
theorem IsDownset.maxFiber_eq (hd : IsDownset A) (J : Coords n) :
    maxFiber A (E J) = (sectionOn A J).card := by
  apply le_antisymm
  · obtain ⟨x,hx⟩ := maxFiber_attained A (E J)
    rw [hx]
    refine card_le_card_of_injOn (mask J) ?_ ?_
    · intro y hy
      exact mem_filter.mpr ⟨hd.mask_mem (mem_fiber.mp hy).1 J,mask_mem_E J y⟩
    · intro y hy z hz he
      have hc (u : F2 n) (hu : u ∈ fiber A (E J) x) : mask Jᶜ u = mask Jᶜ x := by
        have hh := mask_other (mem_fiber.mp hu).2
        have he' := mask_add Jᶜ (u-x) x
        rwa [sub_add_cancel,hh,zero_add] at he'
      exact (mask_sum y J).symm.trans ((congrArg₂ (· + ·) he
        ((hc y hy).trans (hc z hz).symm)).trans (mask_sum z J))
  · have he : fiber A (E J) 0 = sectionOn A J := by ext; simp [sectionOn]
    rw [← he]
    exact fiber_le_max A (E J) 0

end Marton
