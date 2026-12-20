import Marton.DownsetProjection
import Marton.ShiftSections

/-! Theorem 4.4, concluding remark: the initial segment is optimal even
among unrestricted quotient directions. -/
noncomputable section
open scoped Classical
namespace Marton
variable {n k : ℕ} {A : Family n} {H : AddSubgroup (F2 n)}

/-- Theorem 4.4: bound any quotient below using a section on independent
coordinates and then the final coordinate segment. -/
theorem IsShiftMinimalDownset.initial_optimal (hd : IsShiftMinimalDownset A)
    (hh : Nat.card H = 2^k) :
    projCount A (E (initial n k)) ≤ projCount A H := by
  obtain ⟨J,hi,_,he⟩ := coordinate_basis H
  have hk := (dim_of_order hh).symm.trans_le (dim_le H)
  have hc : J.card = n-k := by
    have hp := he.symm.trans (quotient_order hh)
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp.le)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp.ge)
  rw [hd.1.proj_eq_section]
  refine (hd.final_min hk hc).trans ?_
  rw [← hi.count (A := sectionOn A J) (fun _ h => (Finset.mem_filter.mp h).2)]
  exact projCount_mono (Finset.filter_subset _ _) _

/-- Theorem 4.4: exact SMD formula for the optimum projection profile. -/
theorem IsShiftMinimalDownset.q_eq (hd : IsShiftMinimalDownset A) (ha : A.Nonempty)
    (hk : k ≤ n) : qProfile A k = lg (sectionOn A (initial n k)ᶜ).card := by
  have hh : Nat.card (E (initial n k)) = 2^k := by rw [card_E,card_initial hk]
  rw [← hd.1.proj_eq_section]
  refine le_antisymm (q_le A hh) ?_
  obtain ⟨V,hv,he⟩ := q_attained A hk
  rw [← he]
  exact lg_mono_nat (projCount_pos ha _) (hd.initial_optimal hv)

/-- Theorem 4.4: exact integer covering number for an SMD. -/
theorem IsShiftMinimalDownset.cover_eq (hd : IsShiftMinimalDownset A) (ha : A.Nonempty) :
    coverNumber A = (sectionOn A (initial n (Nat.log 2 A.card))ᶜ).card := by
  have hk := (budget ha).2.2
  have he := (cover_profile ha).trans (hd.q_eq ha hk)
  rcases lt_trichotomy (coverNumber A) (sectionOn A (initial n (Nat.log 2 A.card))ᶜ).card with
    h|h|h
  · exact (ne_of_lt (Real.logb_lt_logb (by norm_num : (1:ℝ)<2)
      (Nat.cast_pos.mpr (coverNumber_pos ha)) (Nat.cast_lt.mpr h)) he).elim
  · exact h
  · exact (ne_of_lt (Real.logb_lt_logb (by norm_num : (1:ℝ)<2)
      (Nat.cast_pos.mpr (hd.1.section_nonempty ha _).card_pos) (Nat.cast_lt.mpr h)) he.symm).elim

/-- Theorem 4.4: both finite estimates hold with the explicit initial segment. -/
theorem smd_projection (ha : A.Nonempty) (hd : IsShiftMinimalDownset A) :
    let p := Law.uniform A ha
    let k := Nat.log 2 A.card
    let ρ := maskAvg p.bitH (fun I => max ((I.card : ℝ) - k) 0)
    lg A.card - p.dist - ρ ≤ lg (sectionOn A (initial n k)).card ∧
    lg (projCount A (E (initial n k))) ≤ lg (doubling A)+p.dist+ρ := by
  obtain ⟨⟨J,hj,hl,hu⟩,_⟩ := downset_projection A ha hd.1
  have he : Nat.card (E J) = 2^Nat.log 2 A.card := by rw [card_E,hj]
  exact ⟨hl.trans (lg_mono_nat (hd.1.section_nonempty ha J).card_pos (hd.initial_max hj)),
    (lg_mono_nat (projCount_pos ha _) (hd.initial_optimal he)).trans hu⟩

end Marton
