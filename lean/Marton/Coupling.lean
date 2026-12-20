import Marton.Tilt

/-! Theorems 4.2 and 5.1: averaging over the product mask.
The change of law preserves the marginal distribution of the entire word.
-/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ} {p : Law (F2 n)} {s : Fin n → ℝ}

/-- §§4–5: integrate one fresh mask bit against a function of its past. -/
theorem average_fresh (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) (i : Fin n)
    (f : Coords n → ℝ) (hf : Depends (initial n i.val) f) (g : Bool → ℝ) :
    (maskLaw hs).avg (fun I => f I * g (decide (i ∈ I))) =
    (maskLaw hs).avg f * ((1-s i)*g false + s i*g true) := by
  rw [mask_resample hs i, ← Law.avg_mul']
  apply Law.avg_congr
  intro I _
  simp only [hf.erase (notMem_initial i), hf.ins (notMem_initial i)]
  simp
  ring

/-- §§4–5: interchange two finite averages. -/
theorem Law.avg_swap {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (p : Law Ω) (q : Law Γ)
    (f : Ω → Γ → ℝ) :
    p.avg (fun x => q.avg (fun y => f x y)) = q.avg (fun y => p.avg (fun x => f x y)) := by
  simp only [Law.avg, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

namespace Rule
variable (R : Rule p s) (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)

/-- §4: averaged likelihood equals one at every prefix. -/
theorem density_avg (k : ℕ) (hk : k ≤ n) (x : F2 n) :
    (maskLaw hs).avg (fun I => R.density I k x) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    let g := fun b => likelihood (p.nextP i x) (R.step i b x) (x i)
    have he (I : Coords n) : R.density I (k+1) x =
        R.density I k x * g (decide (i ∈ I)) :=
      (R.density_succ I i x).trans (mul_comm _ _)
    simp_rw [he]
    rw [average_fresh hs i _ (R.density_dep i.val x) g]
    have hm : (1-s i)*g false + s i*g true = 1 :=
      likelihood_mix (R.mixture i (past i.val x)) (x i)
    rw [hm, mul_one]
    exact ih (by omega)

/-- Theorem 4.2 and proof of Theorem 5.1: the sample obtained by mixing over
all masks has exactly the original distribution. -/
theorem tilt_marginal (x : F2 n) :
    (maskLaw hs).avg (fun I => (R.tilt I).w x) = p.w x := by
  change (maskLaw hs).avg (fun I => p.w x * R.density I n x) = _
  rw [Law.avg_mul, R.density_avg hs n le_rfl, mul_one]

/-- Theorem 4.2 and (5.6)–(5.7): expected conditional entropy with an arbitrary
coefficient depending on the current mask bit. -/
theorem tilted_payoff (i : Fin n) (c : Bool → ℝ) :
    (maskLaw hs).avg (fun I => c (decide (i ∈ I)) * (R.tilt I).bitH i) =
    p.avg (fun x => (1-s i)*(c false*h (R.step i false x)) +
      s i*(c true*h (R.step i true x))) := by
  simp only [tilt_bitH]
  simp_rw [← Law.avg_mul]
  rw [Law.avg_swap]
  apply p.avg_congr
  intro x _
  let g := fun b => c b * h (R.step i b x)
  calc
    _ = (maskLaw hs).avg (fun I => R.density I i.val x * g (decide (i ∈ I))) := by
      apply Law.avg_congr
      intro I _
      unfold g
      ring
    _ = _ := by
      rw [average_fresh hs i _ (R.density_dep i.val x) g,
          R.density_avg hs _ i.isLt.le, one_mul]

/-- §5: if original transitions are kept on an initial block, every tilted
law has the original conditional entropies on that block. -/
theorem head_bitH (I : Coords n) (i : Fin n)
    (hh : ∀ j : Fin n, j.val ≤ i.val → ∀ b y, R.t j b y = p.atPast j y) :
    (R.tilt I).bitH i = p.bitH i := by
  have hr (a : ℝ) : ratio a a = 1 := by
    unfold ratio
    split
    · rfl
    next h => exact div_self h
  have hd (x : F2 n) : R.density I i.val x = 1 := by
    apply prod_eq_one
    intro j hj
    simp only [factor, step, hh j (mem_initial.mp hj).le, Law.atPast, Law.nextP, likelihood,
      hr, ite_self]
  rw [R.tilt_bitH, ← p.avg_h_minority]
  simp only [hd, one_mul, Law.minority, h_small, step, hh i le_rfl]
  rfl
end Rule
end Marton
