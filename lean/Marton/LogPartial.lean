import Marton.RoundUnits

/-! §5.3: certified partial sums of the atanh series. The integer recursion
uses precisely 50 downward-rounded odd powers in the checker. -/
noncomputable section
open Finset
namespace Marton.Cert

/-- §5.3: partial sum with current power u and current denominator j. -/
def partialLn (x u : ℝ) (j k : ℕ) : ℝ :=
  ∑ i ∈ range k, u*(x^2)^i/((j:ℝ)+2*i)

/-- §5.3: peel off the first term, matching the recursive checker. -/
theorem partial_succ (x u : ℝ) (j k : ℕ) :
    partialLn x u j (k+1) = u/j + partialLn x (u*x^2) (j+2) k := by
  unfold partialLn
  rw [sum_range_succ', add_comm]
  congr 1
  · simp
  · apply sum_congr rfl
    intro i _
    rw [pow_succ', ← mul_assoc]
    push_cast
    ring

/-- §5.3: the sum of k terms differs from k integer divisions by at most 2k
units. The power invariant is kept at two units, sufficient also at j=1. -/
theorem rounded_steps {x : ℝ} {v : ℕ} (hx : x ∈ Set.Icc (0:ℝ) (1/3))
    (hv : Rounded (x^2) v 2) (k : ℕ) {j w : ℕ} {u : ℝ}
    (hj : 0 < j) (hu : u ≤ 1/3) (hw : Rounded u w 2) :
    Rounded (partialLn x u j k) (steps v k j w) (2*k) := by
  induction k generalizing j w u with
  | zero => simp [Rounded, partialLn, steps]
  | succ k ih =>
    have h1 := rounded_divide hw hj
    have h2 := rounded_next hx hu hw hv
    have hu' : u*x^2 ≤ 1/3 := by
      have he : x^2 ≤ 1 := pow_le_one₀ hx.1 (by linarith [hx.2])
      exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans
        (mul_le_of_le_one_right (by norm_num) he)
    have h3 := ih (j := j+2) (by omega) hu' h2
    rw [partial_succ, steps, Rounded, Nat.cast_add, Nat.cast_succ]
    constructor
    · linarith [h1.1,h3.1]
    · linarith [h1.2,h3.2]

/-- §5.3: term of ln((1+x)/(1-x)) at index i. -/
def logTerm (x : ℝ) (i : ℕ) : ℝ := 2 * (1/(2*(i:ℝ)+1)) * x^(2*i+1)

/-- §5.3: identify the implemented sum before rounding with the analytic series. -/
theorem partial_eq (x : ℝ) (k : ℕ) :
    ∑ i ∈ range k, logTerm x i = 2*partialLn x x 1 k := by
  unfold partialLn
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold logTerm
  rw [pow_succ', pow_mul, Nat.cast_one, add_comm (1:ℝ)]
  ring

/-- §5.3: the omitted terms after 50 are nonnegative and decay geometrically. -/
theorem term_majorant {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/3)) (i : ℕ) :
    0 ≤ logTerm x (i+50) ∧
    logTerm x (i+50) ≤ (2 * (1/3)^101) * (1/9)^i := by
  have h0 := hx.1
  unfold logTerm
  refine ⟨by positivity,?_⟩
  have hf : 1/(2*((i+50:ℕ):ℝ)+1) ≤ 1 :=
    div_le_self (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) (i+50))])
  refine (mul_le_mul (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) hf)
    (pow_le_pow_left₀ h0 hx.2 _) (pow_nonneg h0 _) (by norm_num)).trans_eq ?_
  rw [show 2*(i+50)+1 = 101+2*i by omega, pow_add, pow_mul, ← mul_assoc]
  norm_num

/-- §5.3: tail after the term with denominator 99 is at most 1/R. -/
theorem tail_units {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/3)) :
    let tail := Real.log (1+x) - Real.log (1-x) - 2*partialLn x x 1 50
    0 ≤ tail ∧ (R:ℝ)*tail ≤ 1 := by
  have hx' : |x| < 1 := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
  have hs : HasSum (logTerm x) (Real.log (1+x) - Real.log (1-x)) :=
    Real.hasSum_log_sub_log_of_abs_lt_one hx'
  have ht := (hasSum_nat_add_iff' 50).mpr hs
  rw [partial_eq] at ht
  refine ⟨ht.nonneg (fun i => (term_majorant hx i).1),?_⟩
  have hu := hasSum_le (fun i => (term_majorant hx i).2) ht
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num)).mul_left _)
  refine (mul_le_mul_of_nonneg_left hu scale_real_pos.le).trans ?_
  norm_num [R]

end Marton.Cert
