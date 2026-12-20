import Marton.ExampleSize

/-! Theorem 3.2: sharp leading constant for the sumset from the exact
fiber formula (3.5). -/
noncomputable section
open Finset
namespace Marton
variable {n m r s : ℕ}

/-- (3.5): count the nonzero labels by weight. -/
theorem count_labels (m : ℕ) : 1 + ∑ j ∈ Icc 1 m, m.choose j = 2^m := by
  have he := Nat.sum_range_choose m
  rw [sum_range_eq_add_Ico _ (Nat.succ_pos _),show Ico 1 m.succ = Icc 1 m from Ico_succ_right_eq_Icc _ _,Nat.choose_zero_right] at he
  exact he

/-- (3.5): a bound on the sumset for arbitrary radii in the construction.
The lower inequality keeps the zero-label correction on the right. -/
theorem two_sum_bounds (hm : m ≤ r) (hrs : r ≤ s) (hs : n ≤ 3*s) :
    2^n+2^m*volume n s ≤ (sumset (twoBalls n m s r)).card + 2*volume n s ∧
    (sumset (twoBalls n m s r)).card ≤ 2^n+2^m*volume n (s+r) := by
  rw [twoBalls_sum_card n m hm hrs]
  have h1 : (∑ j ∈ Icc 1 m, m.choose j)*volume n s ≤
      ∑ j ∈ Icc 1 m, m.choose j*volume n (s+r-j) := by
    rw [sum_mul]
    refine sum_le_sum ?_
    intro j hj
    have := (mem_Icc.mp hj).2
    exact Nat.mul_le_mul_left _ (volume_mono _ (by omega))
  have h2 : (∑ j ∈ Icc 1 m, m.choose j*volume n (s+r-j)) ≤
      (∑ j ∈ Icc 1 m, m.choose j)*volume n (s+r) := by
    rw [sum_mul]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (volume_mono _ (Nat.sub_le _ _))
  have he (v : ℕ) : 2^m*v = v + (∑ j ∈ Icc 1 m, m.choose j)*v := by
    rw [← count_labels,add_mul,one_mul]
  rw [he (volume n s),he (volume n (s+r))]
  have h3 := twice_volume hs
  have h4 := volume_le n (2*s)
  constructor <;> omega

/-- Theorem 3.2: combine the normalized volume estimates into a single
uniform integer error bound of 5/⌈log₂ m⌉ about the leading constant 2. -/
theorem LargeScale.sum_size (h : LargeScale m) :
    let L := Nat.clog 2 m
    let T := (sumset (exampleFamily m)).card
    let B := 2^(headSize m)
    L*(2*B) ≤ L*T+5*B ∧ L*T ≤ L*(2*B)+5*B := by
  let L := Nat.clog 2 m
  let U := 2^m
  let B := 2^(headSize m)
  let T := (sumset (exampleFamily m)).card
  obtain ⟨_,hr,hw,_⟩ := h.sizes
  obtain ⟨hs,hw',_⟩ := h.location
  obtain ⟨hl,hu⟩ := two_sum_bounds hr (hw.trans hw') hs
  change B+U*coreVolume m ≤ T+2*coreVolume m at hl
  change T ≤ B+U*mixedVolume m at hu
  have he : baseVolume m * U = B := h.base
  have hL : L ≤ U := h.logs.2.trans Nat.lt_two_pow_self.le
  have h1 := Nat.mul_le_mul_right U (reduce_multiplier h.logs.2 h.core.1)
  have h2 := Nat.mul_le_mul_right U h.mixed
  have h3 : L*coreVolume m ≤ B :=
    (Nat.mul_le_mul hL h.core.2.le).trans_eq ((mul_comm _ _).trans he)
  have h4 := Nat.mul_le_mul_left L hl
  have h5 := Nat.mul_le_mul_left L hu
  have h6 := congrArg (fun b => L*b) he
  change L*(2*B) ≤ L*T+5*B ∧ L*T ≤ L*(2*B)+5*B
  constructor
  · linarith only [h1,h3,h4,h6,he]
  · linarith only [h2,h5,h6,he,Nat.zero_le B]

end Marton
