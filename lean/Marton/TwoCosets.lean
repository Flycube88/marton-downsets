import Marton.Profiles

/-! §2: extend or cut any binary direction by a single dimension. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n k : ℕ} {H K : AddSubgroup (F2 n)} {v : F2 n}

/-- §2: enumerate all the vectors in a direction. -/
def vectors (H : AddSubgroup (F2 n)) : Family n := univ.filter (· ∈ H)

/-- §2: membership in the enumeration. -/
@[simp] theorem mem_vectors {x : F2 n} : x ∈ vectors H ↔ x ∈ H := by
  simp [vectors]

/-- §2: order equals the size of the finite enumeration. -/
@[simp] theorem card_vectors (H : AddSubgroup (F2 n)) : (vectors H).card = Nat.card H := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun x => x ∈ H)).symm

/-- §2: doubling a binary word gives zero. -/
theorem binary_twice (x : F2 n) : x+x = 0 := by
  funext i
  exact (by decide : ∀ a : Bit, a+a = 0) (x i)

/-- §2: index-two inclusion with an explicit second coset. -/
def TwoCosets (H K : AddSubgroup (F2 n)) (v : F2 n) : Prop :=
  v ∉ H ∧ ∀ x, x ∈ K ↔ x ∈ H ∨ x-v ∈ H

/-- §2: the smaller direction is a subgroup of the larger one. -/
theorem TwoCosets.le (h : TwoCosets H K v) : H ≤ K :=
  fun x hx => (h.2 x).mpr (.inl hx)

/-- §2: the two cosets have equal size and are disjoint. -/
theorem TwoCosets.order (h : TwoCosets H K v) : Nat.card K = Nat.card H * 2 := by
  have he : vectors K = vectors H ∪ (vectors H).image (· + v) := by
    ext x
    rw [mem_vectors,h.2,mem_union,mem_vectors]
    exact or_congr_right (by
      constructor
      · intro hx
        exact mem_image.mpr ⟨_,mem_vectors.mpr hx,sub_add_cancel _ _⟩
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        rwa [add_sub_cancel_right,← mem_vectors])
  have hd : Disjoint (vectors H) ((vectors H).image (· + v)) := by
    refine disjoint_left.mpr ?_
    intro x hx h'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h'
    apply h.1
    simpa using H.sub_mem (mem_vectors.mp hx) (mem_vectors.mp hy)
  rw [← card_vectors K,he,card_union_of_disjoint hd,
    card_image_of_injective _ (fun _ _ e => add_right_cancel e),card_vectors,mul_two]

/-- §2: adjoining a vector outside H produces the two cosets. -/
theorem extend_direction (hh : Nat.card H = 2^k) (hk : k < n) :
    ∃ K : AddSubgroup (F2 n), Nat.card K = 2^(k+1) ∧ ∃ v, TwoCosets H K v := by
  obtain ⟨v,hv⟩ : ∃ v, v ∉ H := by
    by_contra! hf
    have he : vectors H = univ := eq_univ_iff_forall.mpr fun x => mem_vectors.mpr (hf x)
    have ht := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
    rw [← hh, ← card_vectors,he,card_univ,card_F2] at ht
    exact lt_irrefl _ ht
  let K : AddSubgroup (F2 n) :=
    { carrier := {x | x ∈ H ∨ x-v ∈ H}
      zero_mem' := Or.inl H.zero_mem
      neg_mem' := by
        intro x hx
        rw [neg_eq_of_add_eq_zero_left (binary_twice x)]
        exact hx
      add_mem' := by
        intro x y hx hy
        change x+y ∈ H ∨ x+y-v ∈ H
        rcases hx with hx|hx <;> rcases hy with hy|hy
        · exact .inl (H.add_mem hx hy)
        · exact .inr (by rw [add_sub_assoc]; exact H.add_mem hx hy)
        · exact .inr (by rw [add_comm,add_sub_assoc]; exact H.add_mem hy hx)
        · left
          have hd : x-v+(y-v) = x+y := by
            rw [show x-v+(y-v) = x+y-(v+v) by abel,binary_twice,sub_zero]
          rw [← hd]
          exact H.add_mem hx hy }
  have ht : TwoCosets H K v := ⟨hv,fun _ => Iff.rfl⟩
  exact ⟨K,by rw [ht.order,hh,pow_succ],v,ht⟩

/-- §2: the kernel of a nonzero coordinate on K has exactly half its order. -/
theorem cut_direction (hh : Nat.card K = 2^(k+1)) :
    ∃ H : AddSubgroup (F2 n), Nat.card H = 2^k ∧ ∃ v, TwoCosets H K v := by
  have hl : 1 < (vectors K).card := by
    rw [card_vectors,hh]
    exact one_lt_pow₀ (by decide) (by omega)
  obtain ⟨v,hv,hne⟩ := exists_mem_ne hl 0
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext hne)
  have he : v i = 1 := (bit_cases (v i)).resolve_left hi
  let H := K ⊓ E (univ.erase i)
  have hm (x : F2 n) : x ∈ H ↔ x ∈ K ∧ x i = 0 := by
    simp [H, AddSubgroup.mem_inf]
  have hvk := mem_vectors.mp hv
  have ht : TwoCosets H K v := by
    refine ⟨by simp [hm,he],?_⟩
    intro x
    rw [hm,hm]
    constructor
    · intro hx
      rcases bit_cases (x i) with hz|hz
      · exact .inl ⟨hx,hz⟩
      · exact .inr ⟨K.sub_mem hx hvk,by simp [hz,he]⟩
    · rintro (⟨hx,_⟩|⟨hx,_⟩)
      · exact hx
      · simpa using K.add_mem hx hvk
  refine ⟨H,Nat.mul_right_cancel (by decide : 0 < 2) ?_,v,ht⟩
  rw [← ht.order,hh,pow_succ]

end Marton
