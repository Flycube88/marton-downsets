import Marton.Scales

/-! Theorem 3.2, (3.4): verify existence, maximality and location of the
actual radius defined by the integer threshold in Rates.lean. -/
noncomputable section
open Finset
namespace Marton
variable {m n s : ℕ}

/-- Theorem 3.2: integer upper and lower threshold tests at adjacent radii. -/
structure AtThreshold (n m s : ℕ) : Prop where
  lower : m * volume n s ≤ (m-1)*2^(n-m)
  upper : (m-1)*2^(n-m) < m * volume n (s+1)

/-- Theorem 3.2: a feasible radius is strictly below the middle. -/
theorem threshold_below (hm : 2 ≤ m) (hn : m ≤ n)
    (hv : m * volume n s ≤ (m-1)*2^(n-m)) :
    volume n s < 2^(n-m) ∧ 2*s < n := by
  have hu : volume n s < 2^(n-m) := by
    exact Nat.lt_of_mul_lt_mul_left (hv.trans_lt (Nat.mul_lt_mul_of_pos_right
      (by omega : m-1 < m) (by positivity)))
  refine ⟨hu,?_⟩
  by_contra! hh
  have hl := volume_half hh
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show n-m+1 ≤ n by omega)
  rw [pow_succ] at he
  omega

/-- Theorem 3.2: the finite search set is nonempty, its top belongs to it,
and the next radius is still in range but fails the test. -/
theorem LargeScale.threshold (h : LargeScale m) : AtThreshold (headSize m) m (largeRadius m) := by
  obtain ⟨hm,hr,hw,hn,_⟩ := h.sizes
  let n := headSize m
  have hn' : m+1 ≤ n := by unfold n; omega
  let S := (range (n+1)).filter (fun j => m*volume n j ≤ (m-1)*2^(n-m))
  have hs : S.Nonempty := by
    have hp : 2 ≤ 2^(n-m) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ n-m by omega)
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    rw [volume_zero,mul_one]
    exact le_trans (by omega) (Nat.mul_le_mul_left (m-1) hp)
  obtain ⟨s,hsm,he⟩ := exists_mem_eq_sup S hs id
  change largeRadius m = s at he
  rw [he]
  have hv : m*volume n s ≤ (m-1)*2^(n-m) := (mem_filter.mp hsm).2
  refine ⟨hv,?_⟩
  have hh := (threshold_below (by omega) (by omega) hv).2
  change (m-1)*2^(n-m) < m*volume n (s+1)
  by_contra! hbad
  have he' : s+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),hbad⟩
  have hle : s+1 ≤ largeRadius m := le_sup (f := id) he'
  omega

/-- Theorem 3.2: the first volume above the threshold exceeds half of 2^(n-m). -/
theorem AtThreshold.next_volume (h : AtThreshold n m s) (hm : 2 ≤ m) (hn : m+1 ≤ n) :
    2^(n-(m+1)) < volume n (s+1) := by
  apply Nat.lt_of_mul_lt_mul_left (a := m)
  refine lt_of_le_of_lt ?_ h.upper
  rw [show n-m = n-(m+1)+1 by omega,pow_succ,← mul_assoc,
    mul_right_comm (m-1) _ 2]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Theorem 3.2: the deficit in the central coordinate is at most 2√(mn)
up to the one-step rounding at the threshold. -/
theorem AtThreshold.distance (h : AtThreshold n m s) (hm : 2 ≤ m) (hn : m+1 ≤ n) :
    (n-2*(s+1))^2 ≤ 4*m*n := by
  refine le_trans (distance_to_middle (by omega) (h.next_volume hm hn).le) ?_
  exact Nat.mul_le_mul_right _ (by omega)

end Marton
