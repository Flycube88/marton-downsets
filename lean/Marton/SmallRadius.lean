import Marton.VolumeBounds
import Marton.Fluctuation

/-! Proposition 3.4: small radii, with no asymptotic approximation. -/
noncomputable section
namespace Marton
variable {n r : ℕ}

/-- Proposition 3.4: the standard lower bound (n/r)^r ≤ choose n r. -/
theorem choose_power_lower (hr : r ≤ n) : n^r ≤ n.choose r * r^r := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases h0 : r = 0
      · subst r; simp
      have he : (n+1)^r ≤ n.choose r * (r+1)^r := by
        apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := r) (by omega : 0 < r))
        calc
          _ = ((n+1)*r)^r := (mul_pow _ _ _).symm
          _ ≤ (n*(r+1))^r := Nat.pow_le_pow_left (by nlinarith) _
          _ = n^r*(r+1)^r := mul_pow _ _ _
          _ ≤ n.choose r*r^r*(r+1)^r := Nat.mul_le_mul_right _ (ih (by omega))
          _ = _ := by ring
      calc
        _ = (n+1)*(n+1)^r := by rw [pow_succ,mul_comm]
        _ ≤ (n+1)*(n.choose r*(r+1)^r) := Nat.mul_le_mul_left _ he
        _ = n.succ.choose r.succ * r.succ^r.succ := by
          rw [← mul_assoc,Nat.succ_mul_choose_eq,pow_succ,mul_comm (r.succ^r),mul_assoc]

/-- Proposition 3.4: lower bound in bits even when the radius is fixed. -/
theorem log_choose_lower (hp : 0 < r) (hr : r ≤ n) :
    (r:ℝ)*(lg n-lg r) ≤ lg (volume n r) := by
  have h1 := (choose_power_lower hr).trans (Nat.mul_le_mul_right _ (choose_le_volume n r))
  have hh := lg_mono_nat (Nat.pow_pos (hp.trans_le hr)) h1
  rw [lg_nat_mul (volume_pos _ _) (Nat.pow_pos hp),Nat.cast_pow,Nat.cast_pow] at hh
  unfold lg at *
  rw [Real.logb_pow,Real.logb_pow] at hh
  linarith

/-- Proposition 3.4: for p ≤ 1/1024 the comparison with t alone suffices. -/
theorem rare_ball_gain (hr : 0 < r) (hs : 1024*r ≤ n) :
    lg (volume n r) ≤ 1929/1000*(lg (volume n (2*r))-lg (volume n r)) := by
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hs' : (1024:ℝ)*r ≤ n := by exact_mod_cast hs
  have hp : (r:ℝ)/n ∈ halfRange :=
    ⟨by positivity,(div_le_iff₀ hn').mpr (by linarith)⟩
  have hl := log_choose_lower (show 0 < 2*r by omega) (show 2*r ≤ n by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,lg,lg,Real.logb_mul (by norm_num) hr'.ne',
    Real.logb_self_eq_one (by norm_num)] at hl
  have hu := (log_volume_small hn (show 2*r ≤ n by omega)).2.trans
    (mul_le_mul_of_nonneg_left (h_upper hp) hn'.le)
  have he : 10 ≤ rarity ((r:ℝ)/n) :=
    le_rarity (k := 10) (by positivity) ((div_le_iff₀ hn').mpr (by norm_num; linarith))
  have hw := mul_le_mul_of_nonneg_right he hr'.le
  rw [show (n:ℝ)*((rarity ((r:ℝ)/n)+3/2)*(r/n)) =
    (rarity ((r:ℝ)/n)+3/2)*r by field_simp] at hu
  unfold rarity lg at *
  rw [Real.logb_div hr'.ne' hn'.ne'] at hw hu
  linarith

end Marton
