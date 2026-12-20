import Marton.Law
import Marton.Cube

/-! §1, §4: finite entropy, its support bound and uniform laws. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton

/-- §1, change of base with the zero-weight convention. -/
theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Supporting line to minus x log₂ x at 1/a. Used for the finite support bound. -/
theorem neg_lg_tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    -x * lg x ≤ x * lg a + (a⁻¹-x) / Real.log 2 := by
  rcases hx.eq_or_lt with h0 | hp
  · subst x
    simpa using div_nonneg (inv_nonneg.mpr ha.le) log_two_pos.le
  have h := Real.log_le_sub_one_of_pos (show 0 < a⁻¹ / x by positivity)
  rw [Real.log_div (by positivity) hp.ne', Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub x (a⁻¹ / x), mul_div_cancel₀ _ hp.ne', mul_one] at h'
  unfold lg Real.logb
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le

namespace Law
variable {Ω Γ α β : Type} [Fintype Ω] [Fintype Γ] [Fintype α] [Fintype β]

/-- §1: the expectation of a constant. -/
@[simp] theorem avg_const (p : Law Ω) (a : ℝ) : p.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, p.total, one_mul]

/-- §4 (4.3): positive averaging respects pointwise inequalities. -/
theorem avg_mono (p : Law Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    p.avg f ≤ p.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

omit [Fintype α] in
/-- §4: each projected probability is nonnegative. -/
theorem mass_nonneg (p : Law Ω) (X : Ω → α) (a : α) : 0 ≤ p.mass X a := by
  apply sum_nonneg
  intro x _
  split
  · exact p.nonneg x
  · exact le_rfl

/-- §4: summing over all fibers gives total mass one. -/
theorem mass_total (p : Law Ω) (X : Ω → α) : ∑ a, p.mass X a = 1 := by
  unfold mass
  rw [sum_comm]
  simpa using p.total

/-- §4: each projected probability is at most one. -/
theorem mass_le_one (p : Law Ω) (X : Ω → α) (a : α) : p.mass X a ≤ 1 := by
  rw [← p.mass_total X]
  exact single_le_sum (fun i _ => p.mass_nonneg X i) (mem_univ a)

/-- §1: identity pushforward. -/
@[simp] theorem mass_id (p : Law Ω) (x : Ω) : p.mass id x = p.w x := by
  simp [mass]

/-- §1: unprojected Shannon entropy. -/
theorem ent_eq (p : Law Ω) : p.ent = ∑ x, -p.w x * lg (p.w x) := by
  simp [ent, H]

/-- §1: entropy of a finite random variable is nonnegative. -/
theorem H_nonneg (p : Law Ω) (X : Ω → α) : 0 ≤ p.H X := by
  apply sum_nonneg
  intro a _
  have he := p.mass_nonneg X a
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr he)
    (Real.logb_nonpos (by norm_num) he (p.mass_le_one X a))

/-- §1: entropy is at most the logarithm of the size of any nonempty support.
The hypothesis allows atoms of zero weight outside that support. -/
theorem H_le_card (p : Law Ω) (X : Ω → α) (B : Finset α) (hb : B.Nonempty)
    (hs : ∀ a ∉ B, p.mass X a = 0) : p.H X ≤ lg B.card := by
  have ha : (0 : ℝ) < B.card := by exact_mod_cast hb.card_pos
  have h1 : ∑ x ∈ B, p.mass X x = 1 :=
    (sum_subset (subset_univ B) (fun x _ hx => hs x hx)).trans (p.mass_total X)
  calc
    p.H X = ∑ x ∈ B, -p.mass X x * lg (p.mass X x) := by
      symm
      exact sum_subset (subset_univ B) (fun x _ hx => by simp [hs x hx])
    _ ≤ ∑ x ∈ B, (p.mass X x * lg B.card +
          ((B.card : ℝ)⁻¹ - p.mass X x) / Real.log 2) :=
      sum_le_sum fun x _ => neg_lg_tangent (p.mass_nonneg X x) ha
    _ = lg B.card := by
      rw [sum_add_distrib, ← sum_mul, ← sum_div, sum_sub_distrib, sum_const, h1]
      simp [ha.ne']

/-- §1: uniform weights vanish outside A. -/
theorem uniform_supported (A : Finset Ω) (ha : A.Nonempty) :
    (uniform A ha).SupportedOn A := by
  intro x hx
  simp [uniform, hx]

/-- §1 and Theorem 5.1: normalized uniform entropy. -/
theorem uniform_ent (A : Finset Ω) (ha : A.Nonempty) :
    (uniform A ha).ent = lg A.card := by
  have hp : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  rw [ent_eq]
  calc
    _ = ∑ x ∈ A, (A.card : ℝ)⁻¹ * lg A.card := by
      conv_rhs =>
        rw [← univ_inter A, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ A <;> simp [uniform, hi, lg, Real.logb_inv]
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

variable {n : ℕ} {A : Family n}
/-- §1: the law of a sum of independent samples is supported on A+A. -/
theorem sumEnt_le (p q : Law (F2 n)) (ha : A.Nonempty)
    (hp : p.SupportedOn A) (hq : q.SupportedOn A) :
    p.sumEnt q ≤ lg (sumset A).card := by
  apply H_le_card _ _ _ (sumset_nonempty ha)
  intro z hz
  apply sum_eq_zero
  rintro ⟨x,y⟩ _
  split
  next he =>
    change p.w x * q.w y = 0
    by_cases hx : x ∈ A
    · have hy : y ∉ A := fun hy => hz (mem_image₂.mpr ⟨x,hx,y,hy,he⟩)
      rw [hq _ hy, mul_zero]
    · rw [hp _ hx, zero_mul]
  next => rfl

/-- §1: d ≤ L. -/
theorem uniform_dist_le (ha : A.Nonempty) :
    (uniform A ha).dist ≤ lg (doubling A) := by
  have ha' : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  have hs' : ((sumset A).card : ℝ) ≠ 0 := by
    exact_mod_cast (sumset_nonempty ha).card_pos.ne'
  rw [dist, uniform_ent, doubling]
  unfold lg
  rw [Real.logb_div hs' ha']
  exact sub_le_sub (sumEnt_le _ _ ha (uniform_supported A ha) (uniform_supported A ha)) le_rfl

end Law
end Marton
