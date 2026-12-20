import Marton.RateDeficit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Theorem 3.2: the sharp asymptotic construction, including the two
different limiting prefactors and the uniform saturation conclusion. -/
noncomputable section
open Filter
open scoped Topology
namespace Marton

/-- (3.3): the rounding contribution to the single-copy logarithm is one. -/
theorem log_cover_limit :
    Tendsto (fun m : ℕ => lg (coverNumber (exampleFamily m))-2*m) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' (eventually_scale.mono ?_)
  intro m h
  change 1 = lg (coverNumber (exampleFamily m))-2*m
  rw [h.cover,lg_two_pow]
  push_cast
  ring

/-- Theorem 3.2: convert additive o(1) into the multiplicative constant
relative to K², keeping the two powers of the small dimension explicit. -/
theorem prefactor_limit {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun m : ℕ => f m-2*m) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => (2:ℝ)^(f m) / doubling (exampleFamily m)^2) atTop
      (𝓝 ((2:ℝ)^c/4)) := by
  have hp := (tendsto_const_nhds (x := (2:ℝ))).rpow h (.inl (by norm_num))
  have ht := hp.div (doubling_limit.pow 2) (by norm_num)
  rw [show (2:ℝ)^(2:ℕ) = 4 by norm_num] at ht
  refine ht.congr ?_
  intro m
  change (2:ℝ)^(f m-2*m)/(doubling (exampleFamily m)/2^m)^2 =
    (2:ℝ)^(f m)/doubling (exampleFamily m)^2
  have he : (2:ℝ)^((2:ℝ)*m) = ((2:ℝ)^m)^2 := by
    rw [mul_comm,Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_two]
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),he,div_pow]
  have hk := doubling_pos (example_nonempty m)
  field_simp

/-- Theorem 3.2: single-copy prefactor one half. -/
theorem single_prefactor :
    Tendsto (fun m : ℕ => (coverNumber (exampleFamily m):ℝ) / doubling (exampleFamily m)^2)
      atTop (𝓝 (1/2)) := by
  have ht := prefactor_limit (f := fun m => lg (coverNumber (exampleFamily m))) log_cover_limit
  rw [show (2:ℝ)^(1:ℝ)/4 = 1/2 by norm_num] at ht
  refine ht.congr ?_
  intro m
  have hh : (0:ℝ) < coverNumber (exampleFamily m) :=
    Nat.cast_pos.mpr (coverNumber_pos (example_nonempty m))
  exact congrArg (fun v => v / doubling (exampleFamily m)^2)
    (Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) hh)

/-- Theorem 3.2: tensor prefactor one quarter. -/
theorem tensor_prefactor :
    Tendsto (fun m : ℕ => (2:ℝ)^tensorRate (exampleFamily m) / doubling (exampleFamily m)^2)
      atTop (𝓝 (1/4)) := by
  simpa only [Real.rpow_zero] using prefactor_limit
    (f := fun m => tensorRate (exampleFamily m)) rate_limit

/-- Theorem 3.2: after full saturation the cardinality ratio has
the same limiting prefactor, independent of the quotient. -/
theorem full_prefactor :
    Tendsto (fun m : ℕ => (2:ℝ)^(headSize m+m)/(exampleFamily m).card /
      doubling (exampleFamily m)^2) atTop (𝓝 (1/4)) := by
  have ht := prefactor_limit (f := exampleGap) gap_limit
  rw [Real.rpow_zero] at ht
  refine ht.congr ?_
  intro m
  have ha : (0:ℝ) < (exampleFamily m).card := Nat.cast_pos.mpr (example_nonempty m).card_pos
  change (2:ℝ)^(exampleGap m) / doubling (exampleFamily m)^2 =
    (2:ℝ)^(headSize m+m)/(exampleFamily m).card / doubling (exampleFamily m)^2
  rw [exampleGap,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast,lg,
    Real.rpow_logb (by norm_num) (by norm_num) ha]

/-- Theorem 3.2, (3.3) and its limiting constants, for the actual
radii of the sequence (3.4). -/
theorem two_ball_rates : TwoBallRates := by
  refine ⟨?_,doubling_limit,rate_limit,single_prefactor,tensor_prefactor,
    fun c _ => example_saturation c,full_prefactor⟩
  exact eventually_scale.mono fun m h => ⟨example_smd m,example_nonempty m,h.cover⟩

end Marton
