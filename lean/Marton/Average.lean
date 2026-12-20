import Marton.Entropy
import Mathlib.Analysis.Convex.Jensen

/-! §§4–5: algebra of finite averages, pushforward and conditioning. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
namespace Law
variable {Ω Γ α β : Type} [Fintype Ω] [Fintype Γ] [Fintype α] [Fintype β]
variable (p : Law Ω)

/-- §4 (4.3): linearity of expectation. -/
theorem avg_add (f g : Ω → ℝ) :
    p.avg (fun i => f i + g i) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

/-- §4 (4.3): subtraction under an expectation. -/
theorem avg_sub (f g : Ω → ℝ) :
    p.avg (fun i => f i - g i) = p.avg f - p.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

/-- §4 (4.3): multiplication by a constant. -/
theorem avg_mul (a : ℝ) (f : Ω → ℝ) :
    p.avg (fun i => a * f i) = a * p.avg f := by
  simp only [avg, mul_sum, mul_left_comm a]

/-- §4 (4.3): multiplication by a constant on the right. -/
theorem avg_mul' (f : Ω → ℝ) (a : ℝ) :
    p.avg (fun i => f i * a) = p.avg f * a := by
  simp only [avg, sum_mul, mul_assoc]

omit [Fintype α] in
/-- §4 (4.3): finite Fubini. -/
theorem avg_sum (s : Finset α) (f : Ω → α → ℝ) :
    p.avg (fun i => ∑ a ∈ s, f i a) = ∑ a ∈ s, p.avg (fun i => f i a) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

/-- §§4–5: expectations agree if the integrands agree on positive atoms. -/
theorem avg_congr {f g : Ω → ℝ} (he : ∀ x, 0 < p.w x → f x = g x) :
    p.avg f = p.avg g := by
  apply sum_congr rfl
  intro x _
  rcases (p.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · rw [he x hx]

/-- §4: work on each factor in turn. -/
theorem avg_prod (q : Law Γ) (f : Ω × Γ → ℝ) :
    (p.prod q).avg f = p.avg (fun x => q.avg (fun y => f (x,y))) := by
  simp only [avg, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

/-- §§4–5: independence of the coordinates in a product law. -/
theorem avg_prod_mul (q : Law Γ) (f : Ω → ℝ) (g : Γ → ℝ) :
    (p.prod q).avg (fun z => f z.1 * g z.2) = p.avg f * q.avg g := by
  rw [avg_prod]
  simp_rw [avg_mul, avg_mul']

/-- §§4–5: Jensen for concave functions and real-valued finite laws. -/
theorem jensen {s : Set ℝ} {f : ℝ → ℝ} {X : Ω → ℝ}
    (hf : ConcaveOn ℝ s f) (hX : ∀ i, X i ∈ s) :
    p.avg (fun i => f (X i)) ≤ f (p.avg X) := by
  simpa only [avg, smul_eq_mul] using hf.le_map_sum (w := p.w) (p := X)
    (fun i _ => p.nonneg i) p.total (fun i _ => hX i)

/-- §4: the pushforward identity. -/
theorem avg_mass (X : Ω → α) (f : α → ℝ) :
    ∑ a, p.mass X a * f a = p.avg (fun x => f (X x)) := by
  unfold mass avg
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- §4: an entropy expressed as average surprisal. -/
theorem H_eq_avg (X : Ω → α) :
    p.H X = p.avg (fun x => -lg (p.mass X (X x))) := by
  simpa only [H, neg_mul, mul_neg] using p.avg_mass X (fun a => -lg (p.mass X a))

/-- §4: the entropy depends only on the partition into fibers. -/
theorem H_congr {X : Ω → α} {Y : Ω → β}
    (he : ∀ x y, X x = X y ↔ Y x = Y y) :
    p.H X = p.H Y := by
  rw [H_eq_avg, H_eq_avg]
  apply avg_congr
  intro x _
  simp only [mass, he]

/-- §§4–5: the law induced by a projection. -/
def push (X : Ω → α) : Law α where
  w := p.mass X
  nonneg := p.mass_nonneg X
  total := p.mass_total X

/-- §4: normalization of a law restricted to a positive-probability event. -/
def given (Y : Ω → β) (b : β) (hb : 0 < p.mass Y b) : Law Ω where
  w i := (if Y i = b then p.w i else 0) / p.mass Y b
  nonneg i := div_nonneg (by split; exact p.nonneg i; exact le_rfl) hb.le
  total := by rw [← sum_div]; exact div_self hb.ne'

/-- §4: the weighted sum on a fiber, written as a sum with an indicator. -/
def fiberAvg (Y : Ω → β) (b : β) (f : Ω → ℝ) :=
  ∑ x, if Y x = b then p.w x * f x else 0

/-- §4: law of total expectation. -/
theorem sum_fiberAvg (Y : Ω → β) (f : Ω → ℝ) :
    ∑ b, p.fiberAvg Y b f = p.avg f := by
  unfold fiberAvg
  rw [sum_comm]
  simp [avg]

omit [Fintype β] in
/-- §4: the mass of one atom is bounded by that of its fiber. -/
theorem atom_le_mass (Y : Ω → β) (x : Ω) : p.w x ≤ p.mass Y (Y x) := by
  unfold mass
  simpa using (single_le_sum
    (f := fun i => if Y i = Y x then p.w i else 0)
    (fun i _ => by dsimp only; split; exact p.nonneg i; exact le_rfl) (mem_univ x))

omit [Fintype β] in
/-- §4: a zero-mass event contributes zero even with arbitrary values there. -/
theorem fiberAvg_zero (Y : Ω → β) (b : β) (f : Ω → ℝ) (hb : p.mass Y b = 0) :
    p.fiberAvg Y b f = 0 := by
  apply sum_eq_zero
  intro x _
  split
  next he =>
    have h := p.atom_le_mass Y x
    rw [he, hb] at h
    rw [le_antisymm h (p.nonneg x), zero_mul]
  next => rfl

omit [Fintype β] in
/-- §4: denominator cancellation on positive fibers. -/
theorem given_avg (Y : Ω → β) (b : β) (hb : 0 < p.mass Y b) (f : Ω → ℝ) :
    (p.given Y b hb).avg f = p.fiberAvg Y b f / p.mass Y b := by
  simp only [given, avg, fiberAvg, sum_div, div_mul_eq_mul_div, ite_mul, zero_mul]

end Law
end Marton
