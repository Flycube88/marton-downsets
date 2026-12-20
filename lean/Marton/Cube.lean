import Marton.Basic

/-! §1 and §4. The Boolean lattice inside the binary additive group. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ} {A : Family n} {x : F2 n} {J : Coords n}

/-- §1: all possible values of a bit. -/
theorem bit_cases : ∀ a : Bit, a = 0 ∨ a = 1 := by decide

/-- §1: the ambient dimension has the advertised meaning. -/
@[simp] theorem card_F2 (n : ℕ) : Fintype.card (F2 n) = 2 ^ n := by
  simp [F2, Bit, ZMod.card]

/-- §1: a nonempty set stays nonempty after doubling. -/
theorem sumset_nonempty (ha : A.Nonempty) : (sumset A).Nonempty :=
  ha.image₂ ha

/-- §1: translate A by any one of its elements. -/
theorem card_le_sumset (A : Family n) : A.card ≤ (sumset A).card := by
  by_cases ha : A.Nonempty
  · obtain ⟨x, hx⟩ := ha
    refine card_le_card_of_injOn (fun y => x + y) ?_ ?_
    · exact fun y hy => mem_image₂.mpr ⟨x, hx, y, hy, rfl⟩
    · exact fun _ _ _ _ he => add_left_cancel he
  · simp [not_nonempty_iff_eq_empty.mp ha]

/-- §1: exact integer budget and its ambient bound. -/
theorem budget (ha : A.Nonempty) :
    2 ^ Nat.log 2 A.card ≤ A.card ∧ A.card < 2 ^ (Nat.log 2 A.card + 1) ∧
    Nat.log 2 A.card ≤ n := by
  refine ⟨Nat.pow_log_le_self 2 ha.card_pos.ne', Nat.lt_pow_succ_log_self (by decide) _, ?_⟩
  have h := Nat.log_mono_right (b := 2) A.card_le_univ
  rwa [card_F2, Nat.log_pow (by decide : 1 < 2)] at h

/-- §4: a zero remains zero even if the coordinate was already vacant. -/
theorem IsDownset.clear (hd : IsDownset A) (hx : x ∈ A) (i : Fin n) :
    clearBit x i ∈ A := by
  rcases bit_cases (x i) with hi | hi
  · unfold clearBit
    rw [← hi, Function.update_eq_self]
    exact hx
  · exact hd _ hx _ hi

/-- §4, proof of Theorem 4.4: iterate single deletions over a finite set. -/
theorem IsDownset.mask_mem (hd : IsDownset A) (hx : x ∈ A) (J : Coords n) :
    mask J x ∈ A := by
  suffices h : ∀ S : Coords n, mask Sᶜ x ∈ A by simpa using h Jᶜ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h0 : mask (∅ : Coords n)ᶜ x = x := by funext i; simp [mask]
    rwa [h0]
  | @insert i S _ ih =>
    have he : mask (insert i S)ᶜ x = clearBit (mask Sᶜ x) i := by
      funext j
      by_cases hj : j = i
      · subst j; simp [mask, clearBit]
      · simp [mask, clearBit, hj]
    rw [he]
    exact hd.clear ih i

/-- §4: support condition for the coordinate subspace. -/
@[simp] theorem mem_E : x ∈ E J ↔ ∀ i ∉ J, x i = 0 := Iff.rfl

/-- §4: padding with zeroes lands in E_J. -/
theorem mask_mem_E (J : Coords n) (x : F2 n) : mask J x ∈ E J := by
  intro i hi
  simp [mask, hi]

/-- §4: restriction and padding fix vectors already in the coordinate subspace. -/
theorem mask_eq_self (hx : x ∈ E J) : mask J x = x := by
  funext i
  by_cases hi : i ∈ J
  · simp [mask, hi]
  · simp [mask, hi, (mem_E.mp hx) i hi]

/-- Theorem 4.4 and Corollary 5.2: for a downset the projection is a section. -/
theorem IsDownset.trace_eq_section (hd : IsDownset A) (J : Coords n) :
    traceOn A J = sectionOn A J := by
  classical
  ext x
  rw [traceOn, sectionOn, mem_image, mem_filter]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hd.mask_mem hy J, mask_mem_E J y⟩
  · rintro ⟨hx, he⟩
    exact ⟨x, hx, mask_eq_self he⟩

/-- Theorem 4.4: sections used inside logarithms are nonempty. -/
theorem IsDownset.section_nonempty (hd : IsDownset A) (ha : A.Nonempty) (J : Coords n) :
    (sectionOn A J).Nonempty := by
  rw [← hd.trace_eq_section]
  exact ha.image _

/-- §4: a nonempty downset contains the origin. -/
theorem IsDownset.zero_mem (hd : IsDownset A) (ha : A.Nonempty) : 0 ∈ A := by
  obtain ⟨x, hx⟩ := ha
  have he : mask ∅ x = 0 := by ext; simp [mask]
  rw [← he]
  exact hd.mask_mem hx _

/-- §4: explicit equivalence between E_J and the functions on J. -/
def coordEquiv (J : Coords n) : E J ≃ (J → Bit) where
  toFun x i := x.1 i
  invFun f := ⟨fun i => if hi : i ∈ J then f ⟨i, hi⟩ else 0, by
    intro i hi
    simp [hi]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, (mem_E.mp x.2) i hi]
  right_inv f := by
    funext i
    simp [i.property]

/-- §4: the size of the coordinate subgroup is exactly the power of two. -/
@[simp] theorem card_E (J : Coords n) : Nat.card (E J) = 2^J.card := by
  rw [Nat.card_congr (coordEquiv J), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_coe, ZMod.card]

end Marton
