import Marton.BallShift

/-! §3, (3.5): the sumset over each possible tail label. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n r s : ℕ} {x : F2 n} {J : Coords n}

/-- (3.5): if the tail fits the second radius, choose enough occupied
head coordinates for the first summand and put the rest in the second. -/
theorem split_support (ht : weight (mask Jᶜ x) ≤ r) (hw : weight x ≤ s+r) :
    ∃ y ∈ sectionOn (ball n s) J, ∃ z ∈ ball n r, y+z = x := by
  have hj : weight x - r ≤ (supp x ∩ J).card := by
    rw [← supp_mask,card_supp]
    have := weight_partition x J
    omega
  obtain ⟨I,hi,hc⟩ := exists_subset_card_eq hj
  have h1 : I ⊆ supp x := fun _ h => (mem_inter.mp (hi h)).1
  have h2 : I ⊆ J := fun _ h => (mem_inter.mp (hi h)).2
  have he : supp (mask I x) = I := by rw [supp_mask,inter_eq_right.mpr h1]
  have hp : weight (mask I x) = weight x-r := by rw [← card_supp,he,hc]
  have hy : mask I x ∈ sectionOn (ball n s) J :=
    mem_filter.mpr ⟨mem_ball.mpr (by omega),mem_E_iff_supp.mpr (by rw [he]; exact h2)⟩
  have hz : mask Iᶜ x ∈ ball n r := mem_ball.mpr (by
    have := weight_partition x I
    omega)
  exact ⟨_, hy, _, hz, mask_sum x I⟩

/-- (3.5): the zero label is obtained by adding two head words. -/
theorem split_section (hx : x ∈ E J) (hw : weight x ≤ 2*s) :
    ∃ y ∈ sectionOn (ball n s) J, ∃ z ∈ sectionOn (ball n s) J, y+z = x := by
  obtain ⟨y,hy,z,hz,he⟩ := split_support (s := s) (r := s) (x := x) (J := J)
    (by rw [mask_other hx,weight_zero]; exact Nat.zero_le _) (by omega)
  have hy' : y ∈ E J := (mem_filter.mp hy).2
  have hz' : z ∈ E J := by
    have hh := (E J).sub_mem hx hy'
    rwa [← he, add_sub_cancel_left] at hh
  exact ⟨y,hy,z,mem_filter.mpr ⟨hz,hz'⟩,he⟩

/-- Proposition 3.4: doubling a single Hamming ball doubles its radius. -/
theorem sumset_ball (n s : ℕ) : sumset (ball n s) = ball n (2*s) := by
  ext x
  rw [sumset, mem_image₂, mem_ball]
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    have he := (weight_add_le y z).trans (Nat.add_le_add (mem_ball.mp hy) (mem_ball.mp hz))
    omega
  · intro hw
    obtain ⟨y,hy,z,hz,he⟩ := split_section (x := x) (J := univ) (by simp) hw
    exact ⟨y,(mem_filter.mp hy).1,z,(mem_filter.mp hz).1,he⟩

/-- (3.4) on an arbitrary block J. -/
def ballUnion (J : Coords n) (s r : ℕ) : Family n :=
  sectionOn (ball n s) J ∪ ball n r

/-- (3.5): every word in the union has weight at most s. -/
theorem ballUnion_weight (hrs : r ≤ s) (hx : x ∈ ballUnion J s r) : weight x ≤ s := by
  rcases mem_union.mp hx with h|h
  · exact mem_ball.mp (mem_filter.mp h).1
  · exact (mem_ball.mp h).trans hrs

/-- (3.5): a nonzero tail of a sum forces at least one small-ball summand. -/
theorem ballUnion_sum_weight (hrs : r ≤ s) (hx : x ∈ sumset (ballUnion J s r))
    (ht : x ∉ E J) : weight x ≤ s+r := by
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_image₂.mp hx
  have h := weight_add_le y z
  have h1 := ballUnion_weight hrs hy
  have h2 := ballUnion_weight hrs hz
  rcases mem_union.mp hy with hy|hy
  · rcases mem_union.mp hz with hz|hz
    · exact (ht ((E J).add_mem (mem_filter.mp hy).2 (mem_filter.mp hz).2)).elim
    · exact h.trans (Nat.add_le_add h1 (mem_ball.mp hz))
  · have := mem_ball.mp hy
    omega

/-- (3.5): exact support of the sumset. The bound on the tail block is
needed for surjectivity at every nonzero label. -/
theorem mem_sum_ballUnion (hrs : r ≤ s) (hj : Jᶜ.card ≤ r) :
    x ∈ sumset (ballUnion J s r) ↔
      weight x ≤ if mask Jᶜ x = 0 then 2*s else s+r := by
  simp only [mask_other_iff]
  split
  · rename_i he
    constructor
    · intro hx
      obtain ⟨y,hy,z,hz,hx⟩ := mem_image₂.mp hx
      rw [← hx]
      have h := (weight_add_le y z).trans
        (Nat.add_le_add (ballUnion_weight hrs hy) (ballUnion_weight hrs hz))
      omega
    · intro hw
      obtain ⟨y,hy,z,hz,hx⟩ := split_section he hw
      exact mem_image₂.mpr ⟨y,mem_union_left _ hy,z,mem_union_left _ hz,hx⟩
  · rename_i he
    constructor
    · exact fun hx => ballUnion_sum_weight hrs hx he
    · intro hw
      obtain ⟨y,hy,z,hz,hx⟩ := split_support
        ((weight_le_of_mem_E (mask_mem_E Jᶜ x)).trans hj) hw
      exact mem_image₂.mpr ⟨y,mem_union_left _ hy,z,mem_union_right _ hz,hx⟩

end Marton
