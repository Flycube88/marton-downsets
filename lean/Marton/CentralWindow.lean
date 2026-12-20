import Marton.Threshold

/-! Theorem 3.2: one uniform, division-free comparison for all adjacent
layers from s−w onwards. -/
noncomputable section
namespace Marton
variable {m n s w i : ℕ}

/-- Theorem 3.2: two usable integer estimates for the central deficit. -/
theorem window_distance (hd : (n-2*(s+1))^2 ≤ 4*m*n) (hw : 1024*m*w^2 ≤ n) :
    8*w*(n-2*(s+1)) ≤ n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  calc
    _ ≤ (8*w)^2*(4*m*n) := Nat.mul_le_mul_left _ hd
    _ = 256*m*w^2*n := by ring
    _ ≤ 1024*m*w^2*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by decide)))
    _ ≤ n^2 := by rw [sq n]; exact Nat.mul_le_mul_right _ hw

/-- Theorem 3.2: the search radius is large enough for the mixed fibers
and twice the radius has negligible complement. -/
theorem LargeScale.location (h : LargeScale m) :
    headSize m ≤ 3*largeRadius m ∧ window m ≤ largeRadius m ∧
      2*largeRadius m < headSize m := by
  obtain ⟨hm,hr,hw,hn,_⟩ := h.sizes
  have hd := h.threshold.distance (by omega) (by omega)
  have he := window_distance hd h.dimension
  have hl := Nat.mul_le_mul_right (headSize m-2*(largeRadius m+1))
    (show 8 ≤ 8*window m by omega)
  have ht := (threshold_below (by omega) (by omega) h.threshold.lower).2
  omega

/-- Theorem 3.2: sufficient control of the ratio of adjacent binomial coefficients. -/
theorem window_arithmetic (hw' : 1024*w^2 ≤ n)
    (hd : 8*w*(n-2*(s+1)) ≤ n) (hi : s ≤ i+w) :
    4*w*n ≤ 8*w*i+n := by
  have he : n ≤ 2*(i+w+1)+(n-2*(s+1)) := by omega
  have he' := Nat.mul_le_mul_left (4*w) he
  have hx := Nat.le_self_pow (by decide : 2 ≠ 0) w
  linarith only [he',hd,hw',hx]

/-- Theorem 3.2: on this range, an earlier layer is at least
1−1/(2w) times the next one, also if the next layer is empty. -/
theorem window_layer (hw : 0 < w) (hi : 4*w*n ≤ 8*w*i+n) :
    (2*w-1)*n.choose (i+1) ≤ 2*w*n.choose i := by
  rcases lt_or_ge i n with h|h
  · have ha : (2*w-1)*(n-i) ≤ 2*w*(i+1) := by
      have hs : (2*w-1)*(n-i) + (n-i) = 2*w*(n-i) := by
        rw [← Nat.succ_mul,show (2*w-1).succ=2*w by omega]
      have ht : 2*w*(n-i)+2*w*i = 2*w*n := by rw [← mul_add,Nat.sub_add_cancel h.le]
      rcases le_total (2*i) n with he|he
      · have hl : n ≤ 2*(n-i) := by omega
        linarith only [hl,hs,ht,hi,hw]
      · have hx := Nat.mul_le_mul_left (2*w) (show n-i ≤ i+1 by omega)
        exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hx
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n-i by omega)
    calc
      _ = ((2*w-1)*(n-i))*n.choose (i+1) := by ring
      _ ≤ (2*w*(i+1))*n.choose (i+1) := Nat.mul_le_mul_right _ ha
      _ = 2*w * (n.choose (i+1)*(i+1)) := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < i+1),mul_zero]
    exact Nat.zero_le _

/-- Theorem 3.2: apply the uniform comparison to the actual parameters. -/
theorem LargeScale.layer (h : LargeScale m) (hi : largeRadius m ≤ i+window m) :
    (2*window m-1)*(headSize m).choose (i+1) ≤ 2*window m*(headSize m).choose i := by
  obtain ⟨hm,hr,hw,hn,hn'⟩ := h.sizes
  have hd := window_distance (h.threshold.distance (by omega) (by omega)) h.dimension
  have hp : 0 < window m := by omega
  exact window_layer hp (window_arithmetic hn' hd hi)

end Marton
