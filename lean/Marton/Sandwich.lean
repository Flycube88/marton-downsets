import Marton.Profiles

/-! §2: elementary bounds and the point-counting sandwich (2.1). -/
noncomputable section
open Finset
namespace Marton
variable {n k : ℕ} {A : Family n}

/-- §2: the section profile is nonnegative and bounded above by t. -/
theorem b_bounds (ha : A.Nonempty) (hk : k ≤ n) :
    0 ≤ bProfile A k ∧ bProfile A k ≤ lg A.card := by
  obtain ⟨H,_,he⟩ := b_attained A hk
  rw [← he,maxSectionLog_eq]
  exact ⟨lg_nat_nonneg (maxFiber_pos ha H),lg_mono_nat (maxFiber_pos ha H) (maxFiber_le A H)⟩

/-- §2: elementary projection bounds, independent of the section profile. -/
theorem q_bounds (ha : A.Nonempty) (hk : k ≤ n) :
    0 ≤ qProfile A k ∧ qProfile A k ≤ (n:ℝ)-k ∧ lg A.card ≤ qProfile A k + k := by
  obtain ⟨H,hH,he⟩ := q_attained A hk
  rw [← he, ← dim_of_order hH]
  exact ⟨lg_nat_nonneg (projCount_pos ha H),lg_proj_le ha H,lg_card_le_proj ha H⟩

/-- (2.1): use a projection minimizer on the left and a section maximizer
on the right. They need not be the same direction. -/
theorem profile_sandwich (ha : A.Nonempty) (hk : k ≤ n) :
    lg A.card - bProfile A k ≤ qProfile A k ∧
    qProfile A k ≤ lg (doubling A) + lg A.card - bProfile A k := by
  constructor
  · obtain ⟨H,hH,he⟩ := q_attained A hk
    have hl := lg_mono_nat ha.card_pos (card_le_proj_mul_max A H)
    rw [lg_nat_mul (projCount_pos ha H) (maxFiber_pos ha H),he,← maxSectionLog_eq] at hl
    linarith [le_b A hH]
  · obtain ⟨H,hH,he⟩ := b_attained A hk
    have hl := lg_mono_nat (Nat.mul_pos (projCount_pos ha H) (maxFiber_pos ha H))
      (proj_mul_max_le_sum A H)
    rw [lg_nat_mul (projCount_pos ha H) (maxFiber_pos ha H),← maxSectionLog_eq,he] at hl
    rw [lg_doubling ha]
    linarith [q_le A hH]

/-- Theorem 2.1: both bounds for e_k, with no strict positivity condition on K−1. -/
theorem slack_interval (ha : A.Nonempty) (hk : k ≤ n) :
    let e := lg A.card + lg (doubling A) - bProfile A k - qProfile A k
    0 ≤ e ∧ e ≤ lg (doubling A) := by
  obtain ⟨hl,hu⟩ := profile_sandwich ha hk
  dsimp only
  constructor <;> linarith

/-- Theorem 4.4: any coordinate trace of a downset is a lower bound for b. -/
theorem trace_le_b (ha : A.Nonempty) (hd : IsDownset A) (J : Coords n) :
    lg (traceOn A J).card ≤ bProfile A J.card := by
  have he : fiber A (E J) 0 = sectionOn A J := by
    ext x
    simp [sectionOn]
  rw [hd.trace_eq_section]
  refine le_trans ?_ (le_b A (card_E J))
  rw [maxSectionLog_eq]
  exact lg_mono_nat (hd.section_nonempty ha J).card_pos
    (by rw [← he]; exact fiber_le_max A (E J) 0)

/-- Lemma 3.1, (3.1): the projection profile on the entire low-rank range. -/
theorem q_ball {r : ℕ} (ha : ball n r ⊆ A) (hk : k ≤ n) (hr : n-k ≤ r) :
    qProfile A k = (n:ℝ)-k := by
  obtain ⟨H,hH,he⟩ := q_attained A hk
  rw [← he,full_ball_count ha hH hr,lg_two_pow,Nat.cast_sub hk]

end Marton
