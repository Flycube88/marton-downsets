import Marton.TwoCosets

/-! §2: count occupied cosets by a transversal and control a change of rank. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n : ℕ} {A B : Family n} {H K : AddSubgroup (F2 n)} {v : F2 n}

/-- (2.6): choose a representative of each occupied class in A itself. -/
theorem representatives (A : Family n) (H : AddSubgroup (F2 n)) :
    ∃ R : Family n, R ⊆ A ∧ R.card = projCount A H ∧
      (∀ x ∈ A, ∃ y ∈ R, x-y ∈ H) ∧ (∀ x ∈ R, ∀ y ∈ R, x-y ∈ H → x=y) := by
  let q := QuotientAddGroup.mk' H
  let S := A.image q
  have hex : ∀ c ∈ S, ∃ x ∈ A, q x = c := fun _ h => mem_image.mp h
  let rep : (F2 n ⧸ H) → F2 n := fun c => if hc : c ∈ S then (hex c hc).choose else 0
  have hrep (c) (hc : c ∈ S) : rep c ∈ A ∧ q (rep c) = c := by
    simpa only [rep, dif_pos hc] using (hex c hc).choose_spec
  refine ⟨S.image rep,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    exact (hrep c hc).1
  · apply card_image_of_injOn
    intro c hc d hd he
    exact (hrep c hc).2.symm.trans ((congrArg q he).trans (hrep d hd).2)
  · intro x hx
    have hs : q x ∈ S := mem_image_of_mem _ hx
    exact ⟨_,mem_image_of_mem rep hs,quotient_eq.mp (hrep _ hs).2.symm⟩
  · intro x hx y hy hxy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    have he : q (rep c) = q (rep d) := quotient_eq.mpr hxy
    rw [(hrep _ hc).2,(hrep _ hd).2] at he
    exact congrArg rep he

/-- (2.6): an arbitrary list of centers covering A bounds the projected size. -/
theorem projCount_of_centers (h : ∀ x ∈ A, ∃ y ∈ B, x-y ∈ H) : projCount A H ≤ B.card := by
  refine le_trans (b := projCount B H) (card_le_card ?_) (projCount_le_card _ _)
  intro c hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨y,hy,he⟩ := h _ hx
  exact mem_image.mpr ⟨y,hy,(quotient_eq.mpr he).symm⟩

/-- §2: enlarging a direction decreases the number of occupied classes. -/
theorem projCount_anti (A : Family n) (h : H ≤ K) : projCount A K ≤ projCount A H := by
  obtain ⟨R,_,hc,hm,_⟩ := representatives A H
  rw [← hc]
  refine projCount_of_centers ?_
  intro x hx
  obtain ⟨y,hy,he⟩ := hm x hx
  exact ⟨y,hy,h he⟩

/-- §2: subdivision splits each occupied class into at most two. -/
theorem TwoCosets.projection (h : TwoCosets H K v) (A : Family n) :
    projCount A H ≤ projCount A K * 2 := by
  obtain ⟨R,_,hc,hm,_⟩ := representatives A K
  let S := R.image (· + v)
  rw [← hc,mul_two]
  refine le_trans (b := (R ∪ S).card) (projCount_of_centers ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  intro x hx
  obtain ⟨y,hy,he⟩ := hm x hx
  rcases (h.2 _).mp he with ht|ht
  · exact ⟨y,mem_union_left _ hy,ht⟩
  · exact ⟨y+v,mem_union_right _ (mem_image_of_mem _ hy),by rwa [← sub_sub]⟩

/-- §2: enlarging a direction increases the maximal section. -/
theorem maxFiber_mono (A : Family n) (h : H ≤ K) : maxFiber A H ≤ maxFiber A K := by
  obtain ⟨x,hx⟩ := maxFiber_attained A H
  rw [hx]
  refine le_trans (card_le_card ?_) (fiber_le_max A K x)
  intro y hy
  exact mem_fiber.mpr ⟨(mem_fiber.mp hy).1,h (mem_fiber.mp hy).2⟩

/-- §2: a translate of the larger direction is a union of two translates. -/
theorem TwoCosets.section_bound (h : TwoCosets H K v) (A : Family n) :
    maxFiber A K ≤ maxFiber A H * 2 := by
  obtain ⟨x,hx⟩ := maxFiber_attained A K
  rw [hx,mul_two]
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (Nat.add_le_add (fiber_le_max A H x) (fiber_le_max A H (x+v))))
  intro y hy
  obtain ⟨ha,he⟩ := mem_fiber.mp hy
  rcases (h.2 _).mp he with ht|ht
  · exact mem_union_left _ (mem_fiber.mpr ⟨ha,ht⟩)
  · exact mem_union_right _ (mem_fiber.mpr ⟨ha,by rwa [← sub_sub]⟩)

end Marton
