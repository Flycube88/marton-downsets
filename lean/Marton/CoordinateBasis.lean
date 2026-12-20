import Marton.Layers

/-! Lemma 3.1 and the SMD remarks after Theorem 4.4. Choose a maximal
independent set of coordinate images in the quotient. The elimination
argument works directly with additive subgroups. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n : ℕ} {A B : Family n} {H : AddSubgroup (F2 n)} {J : Coords n}

/-- Lemma 3.1: every quotient class is occupied. -/
def FullImage (A : Family n) (H : AddSubgroup (F2 n)) : Prop :=
  ∀ x : F2 n, ∃ y ∈ A, x-y ∈ H

/-- Lemma 3.1: passing to a superset preserves surjectivity. -/
theorem FullImage.mono (hf : FullImage A H) (hab : A ⊆ B) : FullImage B H := by
  intro x
  obtain ⟨y,hy,h⟩ := hf x
  exact ⟨y,hab hy,h⟩

/-- Lemma 3.1: full image is equivalent to equality of the two finite counts. -/
theorem full_iff_count :
    FullImage A H ↔ projCount A H = Nat.card (F2 n ⧸ H) := by
  rw [projCount, Nat.card_eq_fintype_card, card_eq_iff_eq_univ]
  constructor
  · intro hf
    ext c
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H c
    obtain ⟨y,hy,he⟩ := hf x
    exact iff_of_true (mem_image.mpr ⟨y,hy,(quotient_eq.mpr he).symm⟩) (mem_univ _)
  · intro he x
    have hh : QuotientAddGroup.mk' H x ∈ A.image (QuotientAddGroup.mk' H) := by
      rw [he]; exact mem_univ _
    obtain ⟨y,hy,hh⟩ := mem_image.mp hh
    exact ⟨y,hy,quotient_eq.mp hh.symm⟩

/-- Lemma 3.1: coordinate images on J are independent in G/H. -/
def IndependentCoords (H : AddSubgroup (F2 n)) (J : Coords n) : Prop :=
  ∀ x ∈ H, x ∈ E J → x = (0 : F2 n)

/-- Lemma 3.1: independence is precisely the injectivity needed on E_J. -/
theorem IndependentCoords.inj (h : IndependentCoords H J) {x y : F2 n}
    (hx : x ∈ E J) (hy : y ∈ E J)
    (he : QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H y) : x = y :=
  sub_eq_zero.mp (h _ (quotient_eq.mp he) ((E J).sub_mem hx hy))

/-- Lemma 3.1: projection counts all elements on any independent coordinate block. -/
theorem IndependentCoords.count (h : IndependentCoords H J)
    (ha : ∀ x ∈ A, x ∈ E J) : projCount A H = A.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  exact h.inj (ha x hx) (ha y hy) he

/-- Lemma 3.1: a maximal independent set spans every other coordinate
modulo the subgroup. The relation vector can be chosen with pivot bit one. -/
theorem independent_pivots (H : AddSubgroup (F2 n)) :
    ∃ J : Coords n, IndependentCoords H J ∧
      ∀ i ∉ J, ∃ v ∈ H, v ∈ E (insert i J) ∧ v i = 1 := by
  let S : Finset (Coords n) := univ.filter (IndependentCoords H)
  have h0 : IndependentCoords H ∅ := by
    intro x hx he
    funext i
    exact (mem_E.mp he) i (by simp)
  have hn : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,h0⟩⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image S card hn
  have h : IndependentCoords H J := (mem_filter.mp hJ).2
  refine ⟨J,h,?_⟩
  intro i hi
  have hf : ¬ IndependentCoords H (insert i J) := by
    intro hf
    have hle := hmax _ (mem_filter.mpr ⟨mem_univ _,hf⟩)
    rw [card_insert_of_notMem hi] at hle
    omega
  unfold IndependentCoords at hf
  push_neg at hf
  obtain ⟨v,hv,he,hne⟩ := hf
  refine ⟨v,hv,he,?_⟩
  rcases bit_cases (v i) with e|e
  · refine (hne (h v hv ?_)).elim
    intro k hk
    by_cases heq : k = i
    · rwa [heq]
    · exact (mem_E.mp he) k (by simp [heq,hk])
  · exact e

/-- Lemma 3.1: eliminate the pivots outside J. No choice of basis for H
is needed, and n = 0 is included. -/
theorem pivots_span (hh : ∀ i ∉ J, ∃ v ∈ H, v ∈ E (insert i J) ∧ v i = 1) :
    FullImage (cubeOn J) H := by
  suffices main : ∀ S : Coords n, ∀ x ∈ E (J ∪ S), ∃ y ∈ cubeOn J, x-y ∈ H by
    exact fun x => main univ x (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x hx
    rw [union_empty] at hx
    exact ⟨x,mem_cubeOn.mpr hx,by simp⟩
  | @insert i S _ ih =>
    intro x hx
    rw [union_insert] at hx
    by_cases hi : i ∈ J
    · exact ih x (by
        intro k hk
        have he : k ≠ i := by rintro rfl; exact hk (mem_union_left _ hi)
        exact (mem_E.mp hx) k (by simp [he,hk]))
    rcases bit_cases (x i) with hz|hz
    · exact ih x (by
        intro k hk
        by_cases he : k = i
        · rwa [he]
        · exact (mem_E.mp hx) k (by simp [he,hk]))
    obtain ⟨v,hv,hI,h1⟩ := hh i hi
    have hw : x-v ∈ E (J ∪ S) := by
      intro k hk
      by_cases he : k = i
      · simp [he,hz,h1]
      · have hn : k ∉ J := fun h => hk (mem_union_left _ h)
        simp [(mem_E.mp hx) k (by simp [he,hk]),(mem_E.mp hI) k (by simp [he,hn])]
    obtain ⟨y,hy,hxy⟩ := ih _ hw
    refine ⟨y,hy,?_⟩
    have hd : x-(x-v) ∈ H := by rw [sub_sub_cancel]; exact hv
    simpa only [sub_add_sub_cancel] using H.add_mem hd hxy

/-- Lemma 3.1: a basis drawn from the images of the coordinates. -/
theorem coordinate_basis (H : AddSubgroup (F2 n)) :
    ∃ J : Coords n, IndependentCoords H J ∧ FullImage (cubeOn J) H ∧
      Nat.card (F2 n ⧸ H) = 2^J.card := by
  obtain ⟨J,h,hp⟩ := independent_pivots H
  have hf := pivots_span hp
  exact ⟨J,h,hf,(full_iff_count.mp hf).symm.trans ((h.count
    (fun _ hx => mem_cubeOn.mp hx)).trans (card_cubeOn J))⟩

end Marton
