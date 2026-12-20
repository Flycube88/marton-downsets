import Marton.Basic

/-!
# Finite probability spaces
§1 and §4. Entropies are in bits. A random variable is an ordinary function
on a finite sample space. Zero-weight atoms are allowed.
-/

noncomputable section
open Finset
open scoped Classical
namespace Marton

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Law
variable {Ω Γ α β : Type} [Fintype Ω] [Fintype Γ] [Fintype α] [Fintype β]

def avg (p : Law Ω) (f : Ω → ℝ) : ℝ := ∑ x, p.w x * f x

def mass (p : Law Ω) (X : Ω → α) (a : α) : ℝ :=
  ∑ x, if X x = a then p.w x else 0

/-- The standard finite Shannon entropy, with logb 2 0 = 0. -/
def H (p : Law Ω) (X : Ω → α) : ℝ :=
  ∑ a, -(p.mass X a) * lg (p.mass X a)

def condH (p : Law Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  p.H (fun x => (X x, Y x)) - p.H Y

def mutualInfo (p : Law Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  p.H X - p.condH X Y

def prod (p : Law Ω) (q : Law Γ) : Law (Ω × Γ) where
  w z := p.w z.1 * q.w z.2
  nonneg _ := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, q.total, mul_one, p.total]

def uniform (A : Finset Ω) (hA : A.Nonempty) : Law Ω where
  w x := if x ∈ A then (A.card : ℝ)⁻¹ else 0
  nonneg x := by split <;> positivity
  total := by
    have hp : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
    simp [hp]

def SupportedOn (p : Law Ω) (A : Finset Ω) : Prop := ∀ x, x ∉ A → p.w x = 0

variable {n : ℕ}
def ent (p : Law Ω) := p.H id

def sumEnt (p q : Law (F2 n)) : ℝ := (p.prod q).H (fun z => z.1 + z.2)

def dist (p : Law (F2 n)) : ℝ := p.sumEnt p - p.ent

def bitH (p : Law (F2 n)) (i : Fin n) : ℝ :=
  p.condH (fun x => x i) (mask (initial n i.val))

end Law

/-- §4 and §5, normalized binary entropy. -/
def h (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2
def star (p q : ℝ) : ℝ := p + q - 2*p*q
def psi (s p : ℝ) : ℝ := s * h (min (p/s) (1/2))
def excess (p : ℝ) : ℝ := 2 * h p - (h p)^2 - h (star p p)
def alpha : ℝ := 27/50
def lam (s : ℝ) : ℝ := (9 - 5*s)/20

def boost (s p z : ℝ) : ℝ :=
  (alpha + (1-alpha)*s) * ((h (p+(1-s)*z) - h p)/(1-s)) -
  (1-alpha)*(h p - h (p-s*z))

def cost (s p : ℝ) : ℝ := lam s * (1-s)*h p + (1-lam s)*s*(1-h p)

def ValidStep (s p z : ℝ) : Prop := 0 ≤ z ∧ s*z ≤ p ∧ (1-s)*z ≤ 1/2 - p

/-- Bernoulli product weight on the subsets of coordinates (Theorem 4.2). -/
def maskProb {n : ℕ} (s : Fin n → ℝ) (I : Coords n) : ℝ :=
  ∏ i, if i ∈ I then s i else 1 - s i

def maskAvg {n : ℕ} (s : Fin n → ℝ) (f : Coords n → ℝ) : ℝ :=
  ∑ I, maskProb s I * f I

end Marton
