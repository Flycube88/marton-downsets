import Marton.Junction
import Marton.Scales

/-! Proposition 3.4: uniform entropy gain below a quarter radius. -/
noncomputable section
namespace Marton
variable {p : ℝ}

/-- Proposition 3.4: compare to each of the two numerators using the
chord from the junction to the appropriate endpoint. -/
theorem single_gain (hp : p ∈ Set.Icc (0:ℝ) (1/4)) :
    519/1000*min (h p) (1-h p) ≤ h (2*p)-h p := by
  obtain ⟨_,hu,hl⟩ := junction_check
  rw [show (22:ℝ)/100 = 2*(11/100) by norm_num] at hl
  rcases le_total p (11/100) with h1|h1
  · have he := (entropyDiff_concave (by norm_num : (1519:ℝ)/1000 ≤ 2)).min_le_of_mem_Icc
      (by norm_num : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/4))
      (by norm_num : (11:ℝ)/100 ∈ Set.Icc (0:ℝ) (1/4)) (z := p) ⟨hp.1,h1⟩
    unfold entropyDiff at he
    rw [mul_zero,h_zero] at he
    have hh := le_trans (le_min (by linarith) (by linarith) : (0:ℝ) ≤ _) he
    linarith [min_le_left (h p) (1-h p)]
  · have he := (entropyDiff_concave (by norm_num : (481:ℝ)/1000 ≤ 2)).min_le_of_mem_Icc
      (by norm_num : (11:ℝ)/100 ∈ Set.Icc (0:ℝ) (1/4))
      (by norm_num : (1:ℝ)/4 ∈ Set.Icc (0:ℝ) (1/4)) (z := p) ⟨h1,hp.2⟩
    unfold entropyDiff at he
    rw [show (2:ℝ)*(1/4)=1/2 by norm_num,h_half] at he
    have hu' := (h_mem (by norm_num : (1:ℝ)/4 ∈ Set.Icc (0:ℝ) 1)).2
    have hh := le_trans (le_min (by linarith) (by linarith) : (519:ℝ)/1000 ≤ _) he
    linarith [min_le_right (h p) (1-h p)]

/-- Proposition 3.4: in the middle range the minimum is uniformly positive. -/
theorem single_min (hp : p ∈ Set.Icc (1/1024:ℝ) (1/4)) :
    1/512 ≤ min (h p) (1-h p) := by
  have hh : p ∈ halfRange := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  apply le_min
  · linarith [chord_le_h hh,hp.1]
  · have he := (sq_le_deficit hh).trans
      (mul_le_mul_of_nonneg_right (show 2*Real.log 2 ≤ 2 by linarith [ln2_upper])
        (deficit_nonneg hh))
    unfold deficit at he
    nlinarith [hp.2,sq_nonneg (1/2-2*p)]

/-- Proposition 3.4: the logarithmic overhead is uniformly negligible. -/
theorem eventual_overhead : ∀ᶠ n : ℕ in Filter.atTop,
    5120000*lg ((n:ℝ)+1) ≤ n := by
  filter_upwards [eventually_clog_power 10240000 1,Filter.eventually_ge_atTop (2:ℕ)]
    with n hn h2
  rw [pow_one] at hn
  have hh := Nat.le_pow_clog (by decide : 1 < 2) n
  have hp : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) h2
  have he : n+1 ≤ 2^(Nat.clog 2 n+1) := by rw [pow_succ]; omega
  have hl := (lg_mono_nat (by omega) he).trans_eq (lg_two_pow _)
  have hc : 5120000*(Nat.clog 2 n+1) ≤ n := by omega
  have hc' : (5120000:ℝ)*((Nat.clog 2 n:ℝ)+1) ≤ n := by exact_mod_cast hc
  push_cast at hl
  linarith

end Marton
