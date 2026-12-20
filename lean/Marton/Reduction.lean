import Marton.Counting
import Marton.Targets

/-! Pure counting and clearing denominators in Corollary 5.2. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ} {A : Family n} {J : Coords n}

/-- (5.2). Use the disjoint translates in (2.1) and the section estimate. -/
theorem sharp_count_of_section
    (hsec : A.card ^ 2 ≤ 2 * (sumset A).card * (sectionOn A J).card) :
    projCount A (E J) * A.card ^ 2 ≤ 2 * (sumset A).card ^ 2 := by
  calc
    _ ≤ projCount A (E J) * (2 * (sumset A).card * (sectionOn A J).card) :=
      Nat.mul_le_mul_left _ hsec
    _ = 2 * (sumset A).card * (projCount A (E J) * (sectionOn A J).card) := by ring
    _ ≤ 2 * (sumset A).card * (sumset A).card :=
      Nat.mul_le_mul_left _ (section_mul_bound A J)
    _ = _ := by ring

/-- Supplement to (5.2). Both requested weaker bounds already follow from the
integer budget, nonemptiness of the section and |A| ≤ |A+A|. -/
theorem supplementary_bounds (ha : A.Nonempty) (hd : IsDownset A)
    (hJ : J.card = Nat.log 2 A.card) :
    A.card ≤ (sectionOn A J).card * 2^(J.card+1) ∧
    projCount A (E J) * A.card ≤ 2 * (sumset A).card * 2^J.card := by
  have hpow : A.card ≤ 2^(J.card+1) := by rw [hJ]; exact (budget ha).2.1.le
  constructor
  · exact hpow.trans (Nat.le_mul_of_pos_left _ (hd.section_nonempty ha J).card_pos)
  · calc
      _ ≤ 2^(J.card+1) * (sumset A).card :=
        Nat.mul_le_mul ((projCount_le_card A _).trans hpow) (card_le_sumset A)
      _ = _ := by ring

/-- (5.1) for the uniform law, in integer form, suffices for all four bounds
on a single coordinate subspace. -/
theorem fixed_dimension_of_trace (ht : UniformTrace) : FixedDimension := by
  intro n A ha hd
  obtain ⟨J, hj, ht'⟩ := ht A ha
  rw [hd.trace_eq_section] at ht'
  exact ⟨J, hj, ht', sharp_count_of_section ht', supplementary_bounds ha hd hj⟩

/-- (5.2). Pass from the common coordinate witness to an admissible subgroup. -/
theorem sharp_upper_of_fixed (hf : FixedDimension) : SharpUpper := by
  intro n A ha hd
  obtain ⟨J, hj, _, hp, _⟩ := hf A ha hd
  refine ⟨E J, ?_, hp⟩
  rw [card_E, hj]
  exact (budget ha).1

/-- (5.2). No floors, rounding or inequalities are lost in clearing denominators. -/
theorem clear_doubling_iff (ha : A.Nonempty) (c : ℕ) :
    (c : ℝ) ≤ 2 * doubling A ^ 2 ↔ c * A.card ^ 2 ≤ 2 * (sumset A).card ^ 2 := by
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  rw [doubling, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  norm_cast

/-- (5.2). Equivalence for each nonempty set, including sets which are not downsets. -/
theorem cover_iff_witness (ha : A.Nonempty) :
    (coverNumber A : ℝ) ≤ 2 * doubling A ^ 2 ↔
      ∃ H : AddSubgroup (F2 n), Nat.card H ≤ A.card ∧
        projCount A H * A.card^2 ≤ 2 * (sumset A).card^2 := by
  rw [clear_doubling_iff ha]
  constructor
  · intro hc
    obtain ⟨H, hadm, he⟩ := coverNumber_attained ha
    exact ⟨H, hadm, by rwa [he]⟩
  · rintro ⟨H, hadm, hp⟩
    exact (Nat.mul_le_mul_right _ (coverNumber_le hadm)).trans hp

/-- Corollary 5.2: equivalence of the two global formulations. -/
theorem sharp_real_iff_upper : SharpReal ↔ SharpUpper := by
  constructor
  · exact fun h n A ha hd => (cover_iff_witness ha).mp (h n A ha hd)
  · exact fun h n A ha hd => (cover_iff_witness ha).mpr (h n A ha hd)

end Marton
