import Marton.Cube

/-! §2 (2.1), §4 Theorem 4.4 and §5 Corollary 5.2: quotient and fiber counting. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n : ℕ} {A B : Family n} {H : AddSubgroup (F2 n)}

/-- §1: two words label the same class if and only if their difference lies in H. -/
theorem quotient_eq {x y : F2 n} :
    QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H y ↔ x-y ∈ H :=
  QuotientAddGroup.eq_iff_sub_mem

/-- §1: projecting a finite set does not increase its size. -/
theorem projCount_le_card (A : Family n) (H : AddSubgroup (F2 n)) :
    projCount A H ≤ A.card := card_image_le

/-- §1: every nonempty set occupies at least one coset. -/
theorem projCount_pos (ha : A.Nonempty) (H : AddSubgroup (F2 n)) :
    0 < projCount A H := (ha.image _).card_pos

/-- §2: a quotient has the expected number of elements. -/
theorem quotient_card (H : AddSubgroup (F2 n)) :
    Nat.card (F2 n ⧸ H) * Nat.card H = 2^n := by
  rw [← H.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_eq_fintype_card, card_F2]

/-- §2: even the whole quotient gives an upper bound on occupied classes. -/
theorem projCount_le_quotient (A : Family n) (H : AddSubgroup (F2 n)) :
    projCount A H ≤ Nat.card (F2 n ⧸ H) := by
  rw [Nat.card_eq_fintype_card]
  exact card_le_univ _

/-- §2 (2.1): count A by its occupied classes. -/
theorem card_le_projCount_mul (A : Family n) (H : AddSubgroup (F2 n)) :
    A.card ≤ projCount A H * Nat.card H := by
  let q := QuotientAddGroup.mk' H
  let S := A.image q
  have hmap : Set.MapsTo q (A : Set (F2 n)) (S : Set (F2 n ⧸ H)) :=
    fun x hx => mem_image_of_mem _ hx
  calc
    A.card = ∑ c ∈ S, (A.filter (fun x => q x = c)).card :=
      card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _c ∈ S, Nat.card H := by
      apply sum_le_sum
      intro c hc
      obtain ⟨x, _, rfl⟩ := mem_image.mp hc
      let T := A.filter (fun y => q y = q x)
      let f : T → H := fun y => ⟨y.val - x, quotient_eq.mp (mem_filter.mp y.property).2⟩
      have hi : Function.Injective f := by
        intro y z he
        have hsub : y.val - x = z.val - x := congrArg Subtype.val he
        exact Subtype.ext (sub_left_inj.mp hsub)
      have h := Nat.card_le_card_of_injective f hi
      rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at h
    _ = projCount A H * Nat.card H := by
      rw [sum_const, smul_eq_mul]
      rfl

/-- §1: every admissible subgroup gives a bound on the minimum. -/
theorem coverNumber_le (hH : Nat.card H ≤ A.card) :
    coverNumber A ≤ projCount A H := Nat.sInf_le ⟨H, hH, rfl⟩

/-- §1: the trivial subgroup makes the set of admissible counts nonempty. -/
theorem coverNumber_attained (ha : A.Nonempty) :
    ∃ H : AddSubgroup (F2 n), Nat.card H ≤ A.card ∧ projCount A H = coverNumber A := by
  let S := {c : ℕ | ∃ H : AddSubgroup (F2 n), Nat.card H ≤ A.card ∧ projCount A H = c}
  have hb : Nat.card (⊥ : AddSubgroup (F2 n)) ≤ A.card := by
    rw [AddSubgroup.card_bot]
    exact ha.card_pos
  have hs : S.Nonempty := ⟨_, ⊥, hb, rfl⟩
  exact Nat.sInf_mem hs

/-- §1: logarithms of covering numbers are taken at positive arguments. -/
theorem coverNumber_pos (ha : A.Nonempty) : 0 < coverNumber A := by
  obtain ⟨H, _, h⟩ := coverNumber_attained ha
  rw [← h]
  exact projCount_pos ha H

/-- §1: the cover by singleton cosets is always admissible for nonempty A. -/
theorem coverNumber_le_card (ha : A.Nonempty) : coverNumber A ≤ A.card := by
  obtain ⟨H, _, h⟩ := coverNumber_attained ha
  rw [← h]
  exact projCount_le_card A H

/-- §2 (2.1): translates of any one fiber by representatives of distinct
occupied classes are disjoint in A+A. The fiber need not be the zero fiber. -/
theorem translates_bound (hB : B ⊆ A) (H : AddSubgroup (F2 n)) (z : F2 n)
    (hz : ∀ b ∈ B, b - z ∈ H) : projCount A H * B.card ≤ (sumset A).card := by
  let q := QuotientAddGroup.mk' H
  let S := A.image q
  have hex : ∀ c ∈ S, ∃ x ∈ A, q x = c := fun _ h => mem_image.mp h
  let rep : (F2 n ⧸ H) → F2 n := fun c => if hc : c ∈ S then (hex c hc).choose else 0
  have hrep (c) (hc : c ∈ S) : rep c ∈ A ∧ q (rep c) = c := by
    simpa only [rep, dif_pos hc] using (hex c hc).choose_spec
  change S.card * B.card ≤ _
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => rep p.1 + p.2) ?_ ?_
  · intro p hp
    obtain ⟨hc, hb⟩ := mem_product.mp hp
    exact mem_image₂.mpr ⟨_, (hrep _ hc).1, _, hB hb, rfl⟩
  · intro p hp t ht he
    obtain ⟨hc, hb⟩ := mem_product.mp hp
    obtain ⟨hd, he'⟩ := mem_product.mp ht
    change rep p.1 + p.2 = rep t.1 + t.2 at he
    have heq := congrArg q he
    have hpz : q p.2 = q z := quotient_eq.mpr (hz _ hb)
    have htz : q t.2 = q z := quotient_eq.mpr (hz _ he')
    rw [map_add, map_add, (hrep _ hc).2, (hrep _ hd).2, hpz, htz] at heq
    have h1 : p.1 = t.1 := add_right_cancel heq
    rw [h1] at he
    exact Prod.ext h1 (add_left_cancel he)

/-- Theorem 4.4 and Corollary 5.2: apply (2.1) to the zero fiber. -/
theorem section_mul_bound (A : Family n) (J : Coords n) :
    projCount A (E J) * (sectionOn A J).card ≤ (sumset A).card := by
  apply translates_bound (filter_subset _ _) _ 0
  intro b hb
  rw [sub_zero]
  exact (mem_filter.mp hb).2

end Marton
