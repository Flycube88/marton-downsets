import Marton.Costs

/-! Equations (2.5) and (2.6): the image and vertical kernel of a direction
under any additive splitting of the ambient space. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {N n m : ℕ} {A : Family n} {B : Family m} {C : Family N}
variable (e : F2 N ≃+ F2 n × F2 m)

/-- §2: C is the product of A and B in the coordinates e. -/
def IsProduct (C : Family N) (A : Family n) (B : Family m) : Prop :=
  ∀ x, x ∈ C ↔ (e x).1 ∈ A ∧ (e x).2 ∈ B

/-- §2: products multiply cardinalities. -/
theorem product_card (hc : IsProduct e C A B) : C.card = A.card * B.card := by
  rw [← card_product]
  refine card_bij (fun x _ => e x) (fun x hx => mem_product.mpr ((hc x).mp hx))
    (fun _ _ _ _ h => e.injective h) ?_
  intro p hp
  refine ⟨e.symm p,(hc _).mpr ?_,e.apply_symm_apply _⟩
  rw [e.apply_symm_apply]
  exact mem_product.mp hp

/-- §2: a product of nonempty sets is nonempty. -/
theorem product_nonempty (hc : IsProduct e C A B) (ha : A.Nonempty) (hb : B.Nonempty) :
    C.Nonempty := by
  rw [← card_pos,product_card e hc]
  exact Nat.mul_pos ha.card_pos hb.card_pos

/-- (2.5)–(2.6): product direction used in the reverse bounds. -/
def productDir (V : AddSubgroup (F2 n)) (W : AddSubgroup (F2 m)) : AddSubgroup (F2 N) :=
  (V.prod W).comap e.toAddMonoidHom

/-- (2.5)–(2.6): membership in the product direction is coordinatewise. -/
theorem mem_productDir {V : AddSubgroup (F2 n)} {W : AddSubgroup (F2 m)} {x : F2 N} :
    x ∈ productDir e V W ↔ (e x).1 ∈ V ∧ (e x).2 ∈ W := Iff.rfl

/-- (2.5)–(2.6): order of a product direction. -/
theorem productDir_order (V : AddSubgroup (F2 n)) (W : AddSubgroup (F2 m)) :
    Nat.card (productDir e V W) = Nat.card V * Nat.card W := by
  rw [← card_vectors,← card_vectors V,← card_vectors W]
  apply product_card e
  intro x
  simp [mem_productDir]

variable (H : AddSubgroup (F2 N))

/-- (2.5)–(2.6): projection of H on the first summand. -/
def imageDir : AddSubgroup (F2 n) where
  carrier := {x | ∃ y, e.symm (x,y) ∈ H}
  zero_mem' := ⟨0,by rw [show ((0:F2 n),(0:F2 m)) = 0 by rfl,map_zero]; exact H.zero_mem⟩
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [← Prod.mk_add_mk,map_add]; exact H.add_mem hu hv⟩
  neg_mem' := by
    rintro x ⟨y,hy⟩
    exact ⟨-y,by rw [show (-x,-y) = -(x,y) by rfl,map_neg]; exact H.neg_mem hy⟩

/-- (2.5)–(2.6): the vertical part of H. -/
def verticalDir : AddSubgroup (F2 m) where
  carrier := {y | e.symm (0,y) ∈ H}
  zero_mem' := by
    change e.symm 0 ∈ H
    rw [map_zero]
    exact H.zero_mem
  add_mem' := by
    intro x y hx hy
    change e.symm (0,x+y) ∈ H
    rw [show ((0:F2 n),x+y) = (0,x)+(0,y) by simp [Prod.mk_add_mk],map_add]
    exact H.add_mem hx hy
  neg_mem' := by
    intro x hx
    change e.symm (0,-x) ∈ H
    rw [show ((0:F2 n),-x) = -(0,x) by simp,map_neg]
    exact H.neg_mem hx

/-- (2.5)–(2.6): first coordinates of H are in its image. -/
theorem fst_mem_image {x : F2 N} (hx : x ∈ H) : (e x).1 ∈ imageDir e H :=
  ⟨(e x).2,by simpa using hx⟩

/-- (2.5)–(2.6): two points of H on the same vertical line differ in W. -/
theorem vertical_diff {x : F2 n} {y z : F2 m} (hy : e.symm (x,y) ∈ H)
    (hz : e.symm (x,z) ∈ H) : y-z ∈ verticalDir e H := by
  have hd := H.sub_mem hy hz
  rw [← map_sub,Prod.mk_sub_mk,sub_self] at hd
  exact hd

/-- (2.5)–(2.6): rank-nullity by a bijection, with an arbitrary lift for each
horizontal coordinate. No splitting assumption on H is made. -/
theorem split_order :
    Nat.card H = Nat.card (imageDir e H) * Nat.card (verticalDir e H) := by
  have hex (x : F2 n) : ∃ y, x ∈ imageDir e H → e.symm (x,y) ∈ H := by
    by_cases hx : x ∈ imageDir e H
    · obtain ⟨y,hy⟩ := hx
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose f hf using hex
  rw [← card_vectors,← card_vectors (imageDir e H),← card_vectors (verticalDir e H),
    ← card_product]
  symm
  refine card_bij (fun p _ => e.symm (p.1,f p.1+p.2)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have hz : e.symm (0,y) ∈ H := (mem_vectors (H := verticalDir e H)).mp hy
    apply mem_vectors.mpr
    simpa only [← map_add,Prod.mk_add_mk,add_zero] using H.add_mem (hf x (mem_vectors.mp hx)) hz
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ he
    have hh : (x,f x+y) = (x',f x'+y') := e.symm.injective he
    have h1 : x = x' := congrArg Prod.fst hh
    subst x'
    exact Prod.ext rfl (add_left_cancel (congrArg Prod.snd hh))
  · intro z hz
    have hv := fst_mem_image e H (mem_vectors.mp hz)
    have hw := vertical_diff e H (x := (e z).1) (y := (e z).2)
      (by simpa using (mem_vectors.mp hz)) (hf _ hv)
    refine ⟨((e z).1,(e z).2 - f (e z).1),mem_product.mpr
      ⟨mem_vectors.mpr hv,mem_vectors.mpr hw⟩,?_⟩
    simp

/-- (2.5)–(2.6): the dimensions are additive. -/
theorem split_dim : dim (imageDir e H) + dim (verticalDir e H) = dim H := by
  symm
  apply dim_of_order
  rw [split_order e,order_dim (imageDir e H),order_dim (verticalDir e H),pow_add]

end Marton
