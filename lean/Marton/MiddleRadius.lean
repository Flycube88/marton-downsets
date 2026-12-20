import Marton.SingleGain
import Marton.Sandwich
import Marton.UnitProfiles

/-! Proposition 3.4: convert the entropy estimates to finite covering bounds. -/
noncomputable section
namespace Marton
variable {n r : ℕ} {A : Family n}

/-- Proposition 3.4: use either singletons or the whole quotient. -/
theorem cover_elementary (ha : A.Nonempty) :
    lg (coverNumber A) ≤ lg A.card ∧ lg (coverNumber A) ≤ (n:ℝ)-lg A.card+1 := by
  refine ⟨lg_mono_nat (coverNumber_pos ha) (coverNumber_le_card ha),?_⟩
  have he := Nat.lt_floor_add_one (lg A.card)
  rw [floor_lg_card] at he
  rw [cover_profile ha]
  linarith [(q_bounds ha (budget ha).2.2).2.1]

/-- Proposition 3.4: absorb the two logarithmic errors with a strict margin. -/
theorem middle_arithmetic {x y z e a b d : ℝ}
    (h1 : z ≤ x) (h2 : z ≤ y-x+1) (h3 : a-e ≤ x) (h4 : x ≤ a) (h5 : b-e ≤ d)
    (he : 1 ≤ e) (hm : 10000*e ≤ min a (y-a))
    (hg : 519/1000*min a (y-a) ≤ b-a) :
    z ≤ 1929/1000*(d-x) := by
  have hz : z ≤ min a (y-a)+2*e := by
    rcases le_total a (y-a) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  linarith only [hz,hg,he,hm,h4,h5]

/-- Proposition 3.4: the compact range from 1/1024 up to the quarter. -/
theorem middle_ball_gain (hn : 0 < n) (hr : n ≤ 1024*r) (hs : 4*r ≤ n)
    (ho : 5120000*lg ((n:ℝ)+1) ≤ n) :
    lg (coverNumber (ball n r)) ≤ 1929/1000*(lg (volume n (2*r))-lg (volume n r)) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hr' : (n:ℝ) ≤ 1024*r := by exact_mod_cast hr
  have hs' : (4:ℝ)*r ≤ n := by exact_mod_cast hs
  let p : ℝ := r/n
  have hp : p ∈ Set.Icc (1/1024:ℝ) (1/4) :=
    ⟨(le_div_iff₀ hn').mpr (by linarith),(div_le_iff₀ hn').mpr (by linarith)⟩
  have h1 := cover_elementary (ball_nonempty n r)
  rw [card_ball] at h1
  have h2 := log_volume_small hn (show 2*r ≤ n by omega)
  have h3 := (log_volume_small hn (show 2*(2*r) ≤ n by omega)).1
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] at h3
  have h4 := mul_le_mul_of_nonneg_left (single_min hp) hn'.le
  have h5 := mul_le_mul_of_nonneg_left (single_gain
    (p := p) ⟨by linarith [hp.1],hp.2⟩) hn'.le
  have he : min ((n:ℝ)*h p) (n-n*h p) = n*min (h p) (1-h p) := by
    rcases le_total (h p) (1-h p) with h|h
    · have hh := mul_le_mul_of_nonneg_left h hn'.le
      rw [min_eq_left h,min_eq_left (by linarith)]
    · have hh := mul_le_mul_of_nonneg_left h hn'.le
      rw [min_eq_right h,min_eq_right (by linarith)]
      ring
  apply middle_arithmetic h1.1 h1.2 h2.1 h2.2 h3 (overhead_one hn)
  · rw [he]; linarith only [ho,h4]
  · rw [he]; linarith only [h5]

end Marton
