import Marton.Covariance
import Marton.Fixed

/-! §5.1: from scalar diagonal bounds to arbitrary conditional laws.
No interchange of expectations with infinite sums is needed.
-/
noncomputable section
namespace Marton
variable {n : ℕ}

/-- §4: f = 1-h is nonnegative on the probability interval. -/
theorem deficit_nonneg {a : ℝ} (ha : a ∈ halfRange) : 0 ≤ deficit a :=
  sub_nonneg.mpr (h_mem (half_unit ha)).2

/-- §4: h is nonnegative on the interval used for minority probabilities. -/
theorem h_nonneg {a : ℝ} (ha : a ∈ halfRange) : 0 ≤ h a :=
  (h_mem (half_unit ha)).1

namespace Law
variable (p : Law (F2 n)) (i : Fin n)

/-- §5.1: expectation of the deficiency. -/
theorem avg_deficit :
    p.avg (fun x => deficit (p.minority i x)) = 1 - p.bitH i := by
  unfold deficit
  rw [avg_sub, avg_const, avg_h_minority]

/-- §5.1: the slack is the expectation of the covariance of two independent copies. -/
theorem slack_eq_cov :
    p.slack i = (p.prod p).avg (fun z => covariance (p.minority i z.1) (p.minority i z.2)) := by
  unfold covariance
  rw [avg_sub, p.avg_prod_mul p (fun x => deficit (p.minority i x))
    (fun x => deficit (p.minority i x)), avg_deficit]
  unfold deficit
  rw [avg_sub, avg_const]
  unfold slack mixedBit
  ring

/-- §5.1: factorized majorants of v yield a product bound for δ. -/
theorem slack_factor (u v : ℝ → ℝ)
    (hu : ∀ a ∈ halfRange, 0 ≤ u a) (hv : ∀ a ∈ halfRange, 0 ≤ v a)
    (hd : ∀ a ∈ halfRange, excess a ≤ u a * v a) :
    p.slack i ≤ p.avg (fun x => u (p.minority i x)) * p.avg (fun x => v (p.minority i x)) := by
  let P := p.minority i
  let U := fun x => u (P x)
  let V := fun x => v (P x)
  have hb (z : F2 n × F2 n) :
      2 * covariance (P z.1) (P z.2) ≤ U z.1*V z.2 + V z.1*U z.2 := by
    have hx := p.minority_mem i z.1
    have hy := p.minority_mem i z.2
    rw [mul_comm (V z.1)]
    exact covariance_bound hx hy (hu _ hx) (hv _ hx) (hu _ hy) (hv _ hy) (hd _ hx) (hd _ hy)
  have h := (p.prod p).avg_mono (f := fun z => 2*covariance (P z.1) (P z.2))
    (g := fun z => U z.1*V z.2 + V z.1*U z.2) hb
  rw [avg_mul, avg_add, avg_prod_mul, avg_prod_mul] at h
  rw [slack_eq_cov]
  change (p.prod p).avg (fun z => covariance (P z.1) (P z.2)) ≤ p.avg U * p.avg V
  linarith

/-- §5.1: direct variance proof of the only quadratic Jensen bound needed. -/
theorem avg_variance_le {Ω : Type} [Fintype Ω] (p : Law Ω) (f : Ω → ℝ) :
    p.avg (fun x => bv (f x)) ≤ bv (p.avg f) := by
  let m := p.avg f
  have he (x) : bv (f x) ≤ (1-2*m)*f x + m^2 := by
    unfold bv
    nlinarith [sq_nonneg (f x - m)]
  have hm := p.avg_mono (f := fun x => bv (f x)) (g := fun x => (1-2*m)*f x + m^2) he
  rw [avg_add, avg_mul, avg_const] at hm
  unfold m at hm
  unfold bv at *
  linarith

/-- (5.5). The stronger quadratic-in-(1-s) estimate uses the factorization
v ≤ (2 h f / 5) f, followed by Jensen on the first factor. -/
theorem slack_of_scalar (hs : ScalarEstimate) : SlackBound (p.bitH i) (p.slack i) := by
  constructor
  · have h1 := p.slack_factor i (fun x => 11/50*h x) deficit
      (fun _ ha => mul_nonneg (by norm_num) (h_nonneg ha)) (fun _ ha => deficit_nonneg ha)
      (fun a ha => (hs a ha).2.trans (min_le_left _ _))
    rw [avg_mul, avg_h_minority, avg_deficit] at h1
    unfold bv
    linarith
  · have h2 := p.slack_factor i (fun x => 2/5*bv (h x)) deficit
      (fun _ ha => mul_nonneg (by norm_num) (bv_nonneg (h_mem (half_unit ha))))
      (fun _ ha => deficit_nonneg ha) (fun a ha => by
        refine ((hs a ha).2.trans (min_le_right _ _)).trans_eq ?_
        unfold bv deficit
        ring)
    rw [avg_mul, avg_deficit] at h2
    have hj := p.avg_variance_le (fun x => h (p.minority i x))
    rw [avg_h_minority] at hj
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj (by norm_num)) (sub_nonneg.mpr (p.bitH_mem i).2))
end Law

/-- Lemma 4.3 (4.4), conditional on the stronger scalar estimate (5.3). -/
theorem fluctuation_of_scalar (hs : ScalarEstimate) : Fluctuation := by
  intro n p
  refine ⟨(expected_size p.bitH_mem).trans p.sum_bitH, ?_, ?_⟩
  · rw [← p.sum_bitH]
    exact variance_size p.bitH_mem
  · have h (i : Fin n) : p.bitH i + 1/2*bv (p.bitH i) ≤ p.mixedBit p i := by
      have hh := (p.slack_of_scalar i hs).1
      have hn := bv_nonneg (p.bitH_mem i)
      unfold bv Law.slack at *
      linarith
    have he := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans (p.sum_mixedBit_le p)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Law.sum_bitH] at he
    unfold bv at he
    rw [Law.dist]
    linarith

end Marton
