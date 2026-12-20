import Marton.Soundness
import Marton.Certificates

/-!
# Theorem 5.1 and Corollary 5.2

The two analytic tails meet a compact interval verified by the Lean kernel.
The primary covering statement uses only integers and the group quotient.
-/
noncomputable section
open Finset
namespace Marton

/-- Lemma 5.3, (5.3): the scalar estimate, including both endpoints. -/
theorem scalar_estimate : ScalarEstimate := by
  intro p hp
  refine ⟨excess_nonneg hp, ?_⟩
  change SmallAt p
  rcases le_total p (1/2^32) with h0|h0
  · exact (near_zero hp h0).1
  rcases le_total (15/32) p with h1|h1
  · exact small_near_half hp h1
  exact Cert.middle_sound Cert.covered_small h0 h1 (s := 1/2) ⟨by norm_num,by norm_num⟩

/-- Lemma 5.3, (5.4): for every selection frequency there exists an admissible shift. -/
theorem boost_estimate : BoostEstimate := by
  intro p hp s hs
  change BoostAt p s
  rcases le_total p (1/2^32) with h0|h0
  · exact (near_zero hp h0).2 s hs
  rcases le_total (15/32) p with h1|h1
  · exact boost_near_half hp h1 hs
  exact Cert.middle_sound Cert.covered_boost h0 h1 hs

/-- (5.5) and (5.6): the conditional law and entropy estimates. -/
theorem local_estimates : LocalEstimates := local_of_numeric scalar_estimate boost_estimate

/-- Theorem 5.1, (5.1): fixed dimension for every supported binary law. -/
theorem fixed_projection : FixedProjection := fixed_projection_of_local local_estimates

/-- Theorem 5.1 for the uniform law, with entropy eliminated. -/
theorem uniform_trace : UniformTrace := uniform_trace_of_fixed_projection fixed_projection

/-- Corollary 5.2: entropy-strengthened section and quotient bounds for the same J. -/
theorem downset_sharp_entropy : SharpEntropy :=
  sharp_entropy_of_fixed_projection fixed_projection

/-- Corollary 5.2: both strong integer bounds and the supplementary bounds
in the assignment hold for the same J with |J| = ⌊log₂ |A|⌋. -/
theorem downset_fixed_dimension : FixedDimension := fixed_dimension_of_trace uniform_trace

/-- Corollary 5.2, (5.2): the principal division-free statement. The chosen
subgroup is the coordinate subgroup of the fixed-size witness above. -/
theorem downset_sharp_upper (n : ℕ) (A : Finset (F2 n)) (hA : A.Nonempty)
    (hdown : IsDownset A) :
    ∃ H : AddSubgroup (F2 n), Nat.card H ≤ A.card ∧
      projCount A H * A.card^2 ≤ 2 * (sumset A).card^2 :=
  sharp_upper_of_fixed downset_fixed_dimension n A hA hdown

/-- Corollary 5.2, (5.2): the minimum over all admissible subgroups in integer form. -/
theorem downset_cover_integer {n : ℕ} {A : Family n} (hA : A.Nonempty)
    (hdown : IsDownset A) :
    coverNumber A * A.card^2 ≤ 2 * (sumset A).card^2 := by
  obtain ⟨H,hH,hbound⟩ := downset_sharp_upper n A hA hdown
  exact (Nat.mul_le_mul_right _ (coverNumber_le hH)).trans hbound

/-- Corollary 5.2, (5.2): the real formulation follows by clearing the positive denominator. -/
theorem downset_sharp_real (n : ℕ) (A : Finset (F2 n)) (hA : A.Nonempty)
    (hdown : IsDownset A) : (coverNumber A : ℝ) ≤ 2 * doubling A ^ 2 :=
  (clear_doubling_iff hA _).mpr (downset_cover_integer hA hdown)

end Marton
