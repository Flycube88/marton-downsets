import Marton.VolumeBounds

/-! Theorem 3.2: use (3.6) and the first term of the entropy series
in place of an exponential-moment estimate for the binomial tail. -/
noncomputable section
namespace Marton
variable {n r b : ℕ}

/-- Theorem 3.2: high-volume lower layers must be close to the middle.
All data in the conclusion are integers. -/
theorem distance_to_middle (hn : 0 < n) (hv : 2^(n-b) ≤ volume n r) :
    (n-2*r)^2 ≤ 2*b*n := by
  rcases le_total n (2*r) with he|he
  · rw [Nat.sub_eq_zero_of_le he,zero_pow (by decide : 2 ≠ 0)]
    exact Nat.zero_le _
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hr' : (2:ℝ)*r ≤ n := by exact_mod_cast he
  let p : ℝ := r/n
  have hp : p ∈ halfRange :=
    ⟨by unfold p; positivity,(div_le_iff₀ hn').mpr (by linarith)⟩
  have hs := sq_le_deficit hp
  have ht : 0 ≤ deficit p := deficit_nonneg hp
  have hh : (1-2*p)^2 ≤ 2*deficit p :=
    hs.trans (mul_le_mul_of_nonneg_right (by linarith [ln2_upper]) ht)
  have hv' := (lg_mono_nat (by positivity) hv).trans (log_volume_small hn he).2
  rw [lg_two_pow] at hv'
  have hd : (n:ℝ) * deficit p ≤ b := by
    have hcast : (n:ℝ) ≤ ↑(n-b:ℕ)+b := by exact_mod_cast (by omega : n ≤ n-b+b)
    change (↑(n-b:ℕ):ℝ) ≤ n*h p at hv'
    unfold deficit
    linarith
  have idn : (n:ℝ)-2*r = n*(1-2*p) := by unfold p; field_simp
  have hb : ((n:ℝ)-2*r)^2 ≤ 2*b*n := by
    rw [idn,mul_pow]
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (n:ℝ)),mul_le_mul_of_nonneg_right hd hn'.le]
  have hh' : (↑(n-2*r:ℕ):ℝ)^2 ≤ 2*b*n := by
    rw [Nat.cast_sub he,Nat.cast_mul,Nat.cast_ofNat]; exact hb
  exact_mod_cast hh'

/-- Theorem 3.2: quantitative smallness of a ball below a quarter of the dimension. -/
theorem small_volume (hn : 0 < n) (hr : 4*r ≤ n) (hb : 16*b ≤ n) :
    volume n r ≤ 2^(n-b) := by
  by_contra! hh
  have hd := distance_to_middle hn hh.le
  have he := Nat.pow_le_pow_left (show n ≤ 2*(n-2*r) by omega) 2
  nlinarith [Nat.mul_le_mul_right n hb]

/-- Theorem 3.2: twice a radius at least n/3 omits at most V(n,s) points. -/
theorem twice_volume {s : ℕ} (hs : n ≤ 3*s) :
    2^n ≤ volume n (2*s) + volume n s := by
  rcases le_or_gt n (2*s) with h|h
  · have he := volume_mono n h
    rw [volume_self] at he
    omega
  · have he := volume_complement (n := n) (r := 2*s) (s := n-2*s-1) (by omega)
    have hm := volume_mono n (show n-2*s-1 ≤ s by omega)
    omega

end Marton
