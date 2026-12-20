import Marton.WindowSum

/-! Theorem 3.2: explicit integer relative errors for the two head volumes. -/
noncomputable section
namespace Marton
variable {m : ℕ}

/-- Theorem 3.2: target volume of the large ball before the (1−1/m) factor. -/
def baseVolume (m : ℕ) := 2^(headSize m-m)

/-- Theorem 3.2: volume of the head ball. -/
def coreVolume (m : ℕ) := volume (headSize m) (largeRadius m)

/-- Theorem 3.2: upper volume bound for all nonzero labels. -/
def mixedVolume (m : ℕ) := volume (headSize m) (largeRadius m + smallRadius m)

/-- Theorem 3.2: compare the two denominators used in relative errors. -/
theorem LargeScale.logs (h : LargeScale m) : 8 ≤ m ∧ Nat.clog 2 m ≤ m := by
  have he := h.2.1
  have ht := h.2.2
  have hp := Nat.le_self_pow (by decide : 4 ≠ 0) (Nat.clog 2 m)
  omega

/-- Theorem 3.2: exact normalization for the ambient head. -/
theorem LargeScale.base (h : LargeScale m) : baseVolume m * 2^m = 2^(headSize m) := by
  obtain ⟨_,hr,hw,hn,_⟩ := h.sizes
  exact Nat.pow_sub_mul_pow _ (by omega : m ≤ headSize m)

/-- Theorem 3.2: decreasing the multiplier in an additive relative error. -/
theorem reduce_multiplier {x y a b e : ℕ} (hab : a ≤ b) (he : b*x ≤ b*y+e) :
    a*x ≤ a*y+e := by
  rcases le_total x y with h|h
  · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hab
    rw [hd,add_mul,add_mul] at he
    have ht := Nat.mul_le_mul_left d h
    omega

/-- Theorem 3.2: the next step past the threshold gives an explicit
lower estimate. The uncertainty is at most three units of 1/m. -/
theorem LargeScale.core (h : LargeScale m) :
    m*baseVolume m ≤ m*coreVolume m + 3*baseVolume m ∧ coreVolume m < baseVolume m := by
  obtain ⟨hm,hr,hw,hn,_⟩ := h.sizes
  have ht := h.threshold
  have he := threshold_below (by omega) (by omega) ht.lower
  refine ⟨?_,he.1⟩
  let X := volume (headSize m) (largeRadius m+1)
  have hu : (m-1)*baseVolume m < m*X := ht.upper
  have hg : m*X ≤ m*coreVolume m + 2*X := by
    have hh := h.growth 1
    rw [mul_one] at hh
    exact reduce_multiplier (by omega) hh
  have hid (v : ℕ) : (m-1)*v+v=m*v := by
    rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  rcases le_total X (baseVolume m) with hx|hx
  · have := hid (baseVolume m)
    omega
  · have hm' := Nat.mul_le_mul_left (m-2) hx
    have he' (v : ℕ) : (m-2)*v+2*v=m*v := by
      rw [← add_mul,show m-2+2=m by omega]
    have h1 := he' (baseVolume m)
    have h2 := he' X
    omega

/-- Theorem 3.2: the upper volume at s+r differs from the reference
by at most 4/⌈log₂ m⌉ on the relative scale. -/
theorem LargeScale.mixed (h : LargeScale m) :
    Nat.clog 2 m * mixedVolume m ≤ Nat.clog 2 m * baseVolume m + 4*baseVolume m := by
  let L := Nat.clog 2 m
  let X := mixedVolume m
  let B := baseVolume m
  have hp : 0 < smallRadius m := by obtain ⟨hm,hr,_⟩ := h.sizes; omega
  have ht : L*X ≤ L*B+2*X := by
    have hh := h.growth (smallRadius m)
    change smallRadius m*L*X ≤ smallRadius m*L*coreVolume m+2*smallRadius m*X at hh
    have he := Nat.mul_le_mul_left (smallRadius m*L) h.core.2.le
    apply Nat.le_of_mul_le_mul_left _ hp
    unfold B
    linarith only [hh,he]
  have hx : X ≤ 2*B := by
    have he := reduce_multiplier (show 4 ≤ L from h.2.1) ht
    omega
  change L*X ≤ L*B+4*B
  omega

end Marton
