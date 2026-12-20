import Marton.Binary

/-! §4, proof of Theorem 4.2: conditioning on a finer history. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton.Law
variable {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
variable (p : Law Ω) (X : Ω → Bit) (Y : Ω → α) (Z : Ω → β)

/-- §4: averaging conditional probabilities against a history-dependent test. -/
theorem prob_test (f : α → ℝ) :
    p.avg (fun x => p.prob X Y (Y x) * f (Y x)) =
    p.avg (fun x => if X x = 1 then f (Y x) else 0) := by
  rw [← p.avg_mass Y (fun a => p.prob X Y a * f a)]
  simp only [← mul_assoc, mass_mul_prob]
  simp only [ones, mass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  unfold avg
  apply sum_congr rfl
  intro x _
  by_cases hx : X x = 1 <;> simp [hx]

omit [Fintype α] in
/-- §4: law of iterated conditional probabilities for a deterministic coarsening. -/
theorem prob_tower (g : β → α) (he : ∀ x, Y x = g (Z x)) (a : α) :
    p.fiberAvg Y a (fun x => p.prob X Z (Z x)) = p.ones X Y a := by
  have ht := p.prob_test X Z (fun z => if g z = a then 1 else 0)
  calc
    _ = p.avg (fun x => p.prob X Z (Z x) * (if g (Z x) = a then 1 else 0)) := by
      unfold fiberAvg avg
      apply sum_congr rfl
      intro x _
      by_cases hz : g (Z x) = a <;> simp [he, hz]
    _ = _ := by
      rw [ht]
      unfold avg ones mass
      apply sum_congr rfl
      intro x _
      by_cases hx : X x = 1 <;> by_cases hz : g (Z x) = a <;> simp [he, hx, hz]

/-- §4 (4.3): conditioning a bit on the full history can only decrease its entropy. -/
theorem condH_mono (g : β → α) (he : ∀ x, Y x = g (Z x)) :
    p.condH X Z ≤ p.condH X Y := by
  rw [p.condH_bit X Z, p.condH_bit_sum X Y, ← p.sum_fiberAvg Y]
  apply sum_le_sum
  intro a _
  rcases (p.mass_nonneg Y a).eq_or_lt with hz | hz
  · rw [fiberAvg_zero _ _ _ _ hz.symm, ← hz, zero_mul]
  · have hj := (p.given Y a hz).jensen (X := fun x => p.prob X Z (Z x))
      h_concave (fun x => p.prob_mem X Z (Z x))
    rw [given_avg, given_avg, p.prob_tower X Y Z g he a, div_le_iff₀ hz] at hj
    rw [mul_comm]
    exact hj

/-- §4: binary conditional probabilities give the entropy of a joint bit/history
pair even when a specified transition is arbitrary on zero-weight histories. -/
theorem condH_of_transition (t : α → ℝ)
    (ht : ∀ a, p.mass Y a * t a = p.ones X Y a) :
    p.condH X Y = p.avg (fun x => h (t (Y x))) := by
  rw [p.condH_bit X Y]
  apply p.avg_congr
  intro x hx
  have hm := hx.trans_le (p.atom_le_mass Y x)
  have he := (p.mass_mul_prob X Y (Y x)).trans (ht (Y x)).symm
  exact congrArg h (mul_left_cancel₀ hm.ne' he)

end Marton.Law
