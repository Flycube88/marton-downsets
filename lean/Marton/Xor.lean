import Marton.Chain

/-! Theorem 4.2 (4.3) and Theorem 5.1 (5.10): independent binary vectors. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton.Law
variable {Ω Γ α β : Type} [Fintype Ω] [Fintype Γ]
variable (p : Law Ω) (q : Law Γ)

/-- Theorem 4.2: the joint past has product probabilities. -/
theorem mass_prod (X : Ω → α) (Y : Γ → β) (a : α) (b : β) :
    (p.prod q).mass (fun z => (X z.1, Y z.2)) (a,b) = p.mass X a * q.mass Y b := by
  unfold mass
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases hx : X x = a <;> by_cases hy : Y y = b <;> simp [prod, hx, hy]

/-- Theorem 4.2: a bit sum equals one exactly on the two off-diagonal events. -/
theorem ones_prod_add (X : Ω → Bit) (Y : Γ → Bit) (U : Ω → α) (V : Γ → β)
    (a : α) (b : β) :
    (p.prod q).ones (fun z => X z.1 + Y z.2) (fun z => (U z.1, V z.2)) (a,b) =
    p.ones X U a * q.mass (fun y => (Y y,V y)) (0,b) +
    p.mass (fun x => (X x,U x)) (0,a) * q.ones Y V b := by
  unfold ones mass
  rw [Fintype.sum_prod_type, sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have htwo : (1 : Bit) + 1 = 0 := by decide
  by_cases hu : U x = a
  · by_cases hv : V y = b
    · rcases bit_cases (X x) with hx|hx <;> rcases bit_cases (Y y) with hy|hy <;>
        simp [prod, hu, hv, hx, hy, htwo]
    · simp [hv]
  · simp [hu]

/-- (4.3). Compute the conditional probability directly, avoiding divisions at
zero-mass histories. -/
theorem star_transition (X : Ω → Bit) (Y : Γ → Bit) (U : Ω → α) (V : Γ → β)
    (a : α) (b : β) :
    (p.prod q).mass (fun z => (U z.1,V z.2)) (a,b) *
      star (p.prob X U a) (q.prob Y V b) =
    (p.prod q).ones (fun z => X z.1 + Y z.2) (fun z => (U z.1,V z.2)) (a,b) := by
  rw [mass_prod, ones_prod_add, ← p.mass_mul_prob, ← q.mass_mul_prob,
    ← p.mass_mul_compl, ← q.mass_mul_compl]
  unfold star
  ring

variable {n : ℕ}

/-- §4: conditional probability of a one at a particular history. -/
def nextP (p : Law (F2 n)) (i : Fin n) (x : F2 n) : ℝ :=
  p.prob (fun z => z i) (past i.val) (past i.val x)

/-- §4: random less likely probability P_i. -/
def minority (p : Law (F2 n)) (i : Fin n) (x : F2 n) : ℝ := small (p.nextP i x)

/-- §4: all transitions stay in the probability interval. -/
theorem nextP_mem (p : Law (F2 n)) (i : Fin n) (x : F2 n) :
    p.nextP i x ∈ Set.Icc (0:ℝ) 1 := p.prob_mem _ _ _

/-- §4: the range required in Lemmas 4.1 and 5.3. -/
theorem minority_mem (p : Law (F2 n)) (i : Fin n) (x : F2 n) :
    p.minority i x ∈ Set.Icc (0:ℝ) (1/2) := small_mem (p.nextP_mem i x)

/-- §4: s_i = E h(P_i). -/
theorem avg_h_minority (p : Law (F2 n)) (i : Fin n) :
    p.avg (fun x => h (p.minority i x)) = p.bitH i := by
  simp only [minority, h_small]
  exact (p.condH_bit (fun x => x i) (past i.val)).symm

/-- §4: the conditional entropy of the sum bit given both histories. -/
def mixedBit (p q : Law (F2 n)) (i : Fin n) : ℝ :=
  (p.prod q).avg (fun z => h (star (p.minority i z.1) (q.minority i z.2)))

/-- The equality in (4.3), for a fixed coordinate. -/
theorem mixedBit_eq (p q : Law (F2 n)) (i : Fin n) :
    p.mixedBit q i = (p.prod q).condH (fun z => z.1 i + z.2 i)
      (fun z => (past i.val z.1, past i.val z.2)) := by
  let t : F2 n × F2 n → ℝ := fun y =>
    star (p.prob (fun x => x i) (past i.val) y.1) (q.prob (fun x => x i) (past i.val) y.2)
  rw [condH_of_transition _ _ _ t (fun y => p.star_transition q
    (fun x => x i) (fun x => x i) (past i.val) (past i.val) y.1 y.2)]
  simp only [mixedBit, minority, h_star_small]
  rfl

/-- First inequality of (4.3), for arbitrary independent laws p and q. -/
theorem sum_mixedBit_le (p q : Law (F2 n)) :
    ∑ i, p.mixedBit q i ≤ p.sumEnt q := by
  rw [sumEnt, chain_rule]
  apply sum_le_sum
  intro i _
  rw [mixedBit_eq]
  exact (p.prod q).condH_mono (fun z => z.1 i + z.2 i)
    (fun z => past i.val (z.1 + z.2)) (fun z => (past i.val z.1,past i.val z.2))
    (fun z => z.1 + z.2) (fun z => past_add z.1 z.2 _)

/-- §5 (5.5): local entropy excess δ(P_i). -/
def slack (p : Law (F2 n)) (i : Fin n) :=
  2 * p.bitH i - p.bitH i ^ 2 - p.mixedBit p i

/-- §5 (5.10), with no numerical lemma required. -/
theorem entropy_need (p : Law (F2 n)) :
    p.ent - p.dist ≤ ∑ i, (p.bitH i ^ 2 + p.slack i) := by
  have he : ∀ i, p.bitH i ^ 2 + p.slack i = 2 * p.bitH i - p.mixedBit p i := by
    intro i; unfold slack; ring
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, sum_bitH, dist]
  linarith [p.sum_mixedBit_le p]

end Marton.Law
