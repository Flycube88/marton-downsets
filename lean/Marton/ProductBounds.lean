import Marton.ProductDirections

/-! Theorem 2.1: both directions of each product inequality before
optimization or taking logarithms. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {N n m : ℕ} {A : Family n} {B : Family m} {C : Family N}
variable {e : F2 N ≃+ F2 n × F2 m} (hc : IsProduct e C A B)
variable (H : AddSubgroup (F2 N)) (V : AddSubgroup (F2 n)) (W : AddSubgroup (F2 m))
include hc

/-- (2.5): fix the first coordinate of an affine section. Its vertical
coordinates inject into a translate of W intersected with B. -/
theorem vertical_slice (x : F2 N) (a : F2 n) :
    ((fiber C H x).filter (fun y => (e y).1 = a)).card ≤ maxFiber B (verticalDir e H) := by
  let S := (fiber C H x).filter (fun y => (e y).1 = a)
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨hzf,hza⟩ := mem_filter.mp hz
    refine le_trans (card_le_card_of_injOn (fun y => (e y).2) ?_ ?_)
      (fiber_le_max B (verticalDir e H) (e z).2)
    · intro y hy
      obtain ⟨hyf,hya⟩ := mem_filter.mp hy
      obtain ⟨hcy,hhy⟩ := mem_fiber.mp hyf
      refine mem_fiber.mpr ⟨((hc _).mp hcy).2,?_⟩
      have hh : y-z ∈ H := by simpa using H.sub_mem hhy (mem_fiber.mp hzf).2
      have he : e (y-z) = (0,(e y).2-(e z).2) := by
        apply Prod.ext <;> simp [hya,hza]
      change e.symm (0,(e y).2-(e z).2) ∈ H
      rw [← he,e.symm_apply_apply]
      exact hh
    · intro y hy w hw he
      exact e.injective (Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hw).2.symm) he)
  · change S.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hn]

/-- (2.5): sum the vertical slices over the projected affine section. -/
theorem split_maxFiber :
    maxFiber C H ≤ maxFiber A (imageDir e H) * maxFiber B (verticalDir e H) := by
  obtain ⟨x,hx⟩ := maxFiber_attained C H
  let T := fiber A (imageDir e H) (e x).1
  have hm : Set.MapsTo (fun y => (e y).1) (fiber C H x : Set (F2 N)) (T : Set (F2 n)) := by
    intro y hy
    obtain ⟨hcy,hhy⟩ := mem_fiber.mp hy
    refine mem_fiber.mpr ⟨((hc _).mp hcy).1,?_⟩
    simpa only [map_sub,Prod.fst_sub] using fst_mem_image e H hhy
  rw [hx,card_eq_sum_card_fiberwise hm]
  refine le_trans (b := ∑ _ ∈ T, maxFiber B (verticalDir e H))
    (sum_le_sum (fun a _ => vertical_slice hc H x a)) ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (fiber_le_max _ _ _)

/-- (2.5): in a product direction the maximizing sections give a product section. -/
theorem product_section :
    maxFiber A V * maxFiber B W ≤ maxFiber C (productDir e V W) := by
  obtain ⟨x,hx⟩ := maxFiber_attained A V
  obtain ⟨y,hy⟩ := maxFiber_attained B W
  rw [hx,hy,← card_product]
  refine le_trans (card_le_card_of_injOn e.symm ?_ (fun _ _ _ _ h => e.symm.injective h))
    (fiber_le_max C (productDir e V W) (e.symm (x,y)))
  intro p hp
  obtain ⟨hu,hv⟩ := mem_product.mp hp
  obtain ⟨ha,hd⟩ := mem_fiber.mp hu
  obtain ⟨hb,hw⟩ := mem_fiber.mp hv
  rw [mem_coe,mem_fiber,hc,mem_productDir,map_sub,e.apply_symm_apply,e.apply_symm_apply]
  exact ⟨⟨ha,hb⟩,hd,hw⟩

/-- (2.6): pairs of transversal elements label distinct classes modulo H. -/
theorem split_projection :
    projCount A (imageDir e H) * projCount B (verticalDir e H) ≤ projCount C H := by
  obtain ⟨R,hR,hr,_,hir⟩ := representatives A (imageDir e H)
  obtain ⟨S,hS,hs,_,his⟩ := representatives B (verticalDir e H)
  rw [← hr,← hs,← card_product]
  refine card_le_card_of_injOn (fun p => QuotientAddGroup.mk' H (e.symm p)) ?_ ?_
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    refine mem_image_of_mem _ ((hc _).mpr ?_)
    rw [e.apply_symm_apply]
    exact ⟨hR hx,hS hy⟩
  · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hq
    have hh : e.symm (x,y) - e.symm (u,v) ∈ H := quotient_eq.mp he
    have hf := fst_mem_image e H hh
    rw [map_sub,e.apply_symm_apply,e.apply_symm_apply,Prod.mk_sub_mk] at hf
    have hxu := hir x hx u hu hf
    subst u
    rw [← map_sub,Prod.mk_sub_mk,sub_self] at hh
    exact Prod.ext rfl (his y hy v hv hh)

/-- (2.6): products of transversals cover the product in the product direction. -/
theorem product_projection :
    projCount C (productDir e V W) ≤ projCount A V * projCount B W := by
  obtain ⟨R,_,hr,hm,_⟩ := representatives A V
  obtain ⟨S,_,hs,hn,_⟩ := representatives B W
  rw [← hr,← hs,← card_product]
  refine le_trans (b := ((R ×ˢ S).image e.symm).card) (projCount_of_centers ?_) card_image_le
  intro z hz
  obtain ⟨ha,hb⟩ := (hc _).mp hz
  obtain ⟨x,hx,hu⟩ := hm _ ha
  obtain ⟨y,hy,hv⟩ := hn _ hb
  refine ⟨e.symm (x,y),mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩),?_⟩
  rw [mem_productDir,map_sub,e.apply_symm_apply]
  exact ⟨hu,hv⟩

end Marton
