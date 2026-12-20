import Marton.CentralWindow

/-! Theorem 3.2: sum a whole window of comparable binomial coefficients,
then telescope the consecutive volume inequalities. -/
noncomputable section
open Finset
namespace Marton
variable {m w i t d : ℕ}

/-- Theorem 3.2: a linear form of Bernoulli's inequality for consecutive
terms. The sequence need not be monotone. -/
theorem window_compare (f : ℕ → ℕ) (hw : 0 < w) (he : i+d = t)
    (hf : ∀ j ≥ i, (2*w-1)*f (j+1) ≤ 2*w*f j) :
    2*w*f t ≤ 2*w*f i + d*f t := by
  induction d generalizing i with
  | zero => simp [← he]
  | succ d ih =>
    have hi := ih (i := i+1) (by omega) (fun j hj => hf j (by omega))
    have hh := hf i le_rfl
    have hs (b : ℕ) : (2*w-1)*b + b = 2*w*b := by
      rw [← Nat.succ_mul,show (2*w-1).succ = 2*w by omega]
    rw [Nat.succ_mul d (f t)]
    rcases le_total (f t) (f (i+1)) with hl|hl
    · have hm := (Nat.mul_le_mul_left (2*w-1) hl).trans hh
      rw [← hs (f t)]
      omega
    · have hl' := hs (f (i+1))
      omega

/-- Theorem 3.2: every layer in the window carries at least half as much
mass as the first subsequent layer. -/
theorem window_half (f : ℕ → ℕ) (hw : 0 < w) (hi : i ≤ t) (ht : t ≤ i+w)
    (hf : ∀ j ≥ i, (2*w-1)*f (j+1) ≤ 2*w*f j) : f t ≤ 2*f i := by
  have h := window_compare f hw (show i+(t-i) = t by omega) hf
  have hle := Nat.mul_le_mul_right (f t) (show t-i ≤ w by omega)
  apply Nat.le_of_mul_le_mul_left _ hw
  linarith only [h,hle]

/-- Theorem 3.2: the next binomial coefficient costs at most 2/w
times the current volume, expressed with natural numbers. -/
theorem LargeScale.boundary (h : LargeScale m) (hi : largeRadius m ≤ i) :
    window m*(headSize m).choose (i+1) ≤ 2*volume (headSize m) i := by
  let w := window m
  let n := headSize m
  let start := i+1-w
  have hw : w ≤ i := h.location.2.1.trans hi
  have hp : 0 < w := by
    obtain ⟨hm,hr,hw',_⟩ := h.sizes
    unfold w
    omega
  have he : start+w = i+1 := by unfold start; omega
  have hm : ∀ j ∈ range w, n.choose (i+1) ≤ 2*n.choose (start+j) := by
    intro j hj
    rw [mem_range] at hj
    exact window_half (Nat.choose n) hp (by omega) (by omega)
      (fun u hu => h.layer (by omega))
  have hs := sum_le_sum hm
  rw [sum_const,card_range,smul_eq_mul,← mul_sum] at hs
  refine hs.trans (Nat.mul_le_mul_left _ ?_)
  change _ ≤ ∑ j ∈ range (i+1), n.choose j
  rw [← he,sum_range_add]
  exact Nat.le_add_left _ _

/-- Theorem 3.2: a uniform bound for d successive increases.
For d=r the relative loss 2d/w is exactly 2/⌈log₂ m⌉. -/
theorem LargeScale.growth (h : LargeScale m) (d : ℕ) :
    window m*volume (headSize m) (largeRadius m+d) ≤
      window m*volume (headSize m) (largeRadius m) +
      2*d*volume (headSize m) (largeRadius m+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hv := volume_mono (headSize m)
      (show largeRadius m+d ≤ largeRadius m+(d+1) by omega)
    have he := Nat.mul_le_mul_left (2*(d+1)) hv
    have hh := h.boundary (show largeRadius m ≤ largeRadius m+d by omega)
    rw [show largeRadius m+(d+1)=largeRadius m+d+1 by omega,volume_succ] at he ⊢
    linarith only [ih,he,hh]

end Marton
