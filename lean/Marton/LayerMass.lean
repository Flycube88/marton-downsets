import Marton.Example
import Marton.BitBounds
import Marton.LogCounts

/-! Proposition 3.4, (3.6): compare binomial layer probabilities and the
probability of a single word at the chosen radius. -/
noncomputable section
open Finset
namespace Marton
variable {n r k : ℕ} {p : ℝ}

/-- (3.6): probability of one fixed word of weight k. -/
def wordMass (n : ℕ) (p : ℝ) (k : ℕ) := p^k * (1-p)^(n-k)

/-- (3.6): total probability of the k-th layer. -/
def layerMass (n : ℕ) (p : ℝ) (k : ℕ) := wordMass n p k * n.choose k

/-- (3.6): positivity on the open unit interval. -/
theorem wordMass_pos (hp : 0 < p) (hq : p < 1) (n k : ℕ) : 0 < wordMass n p k :=
  mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hq) _)

/-- (3.6): probability normalization by the binomial theorem. -/
theorem sum_layerMass (n : ℕ) (p : ℝ) : ∑ k ∈ range (n+1), layerMass n p k = 1 := by
  unfold layerMass wordMass
  rw [← add_pow,add_sub_cancel,one_pow]

/-- (3.6): the ratio of consecutive individual probabilities in product form. -/
theorem wordMass_step (hk : k < n) (p : ℝ) :
    wordMass n p (k+1)*(1-p) = wordMass n p k*p := by
  unfold wordMass
  rw [show n-k = n-(k+1)+1 by omega,pow_succ (1-p),pow_succ p]
  ring

/-- (3.6): for p at most 1/2 each word in the ball has probability
at least the boundary word probability. -/
theorem wordMass_anti (hp : 0 < p) (hq : p ≤ 1/2) (hkr : k ≤ r) (hr : r ≤ n) :
    wordMass n p r ≤ wordMass n p k := by
  induction r,hkr using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine le_trans ?_ (ih (by omega))
    apply le_of_mul_le_mul_right _ (show 0 < 1-p by linarith)
    rw [wordMass_step (show j < n from hr)]
    exact mul_le_mul_of_nonneg_left (by linarith) (wordMass_pos hp (by linarith) _ _).le

/-- (3.6): adjacent weighted layer identity, with no division by a probability. -/
theorem layerMass_step (hk : k < n) (p : ℝ) :
    ((k:ℝ)+1)*(1-p)*layerMass n p (k+1) = ((n:ℝ)-k)*p*layerMass n p k := by
  have hc := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq n k)
  dsimp only at hc
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk.le,Nat.cast_add,Nat.cast_one] at hc
  unfold layerMass
  rw [show ((k:ℝ)+1)*(1-p)*(wordMass n p (k+1)*n.choose (k+1)) =
      wordMass n p (k+1)*(1-p)*((n.choose (k+1):ℝ)*(k+1)) by ring,
    wordMass_step hk,hc]
  ring

/-- (3.6): the chosen layer has maximal mass when n p is its index. -/
theorem layerMass_mode (hp : 0 < p) (hq : p < 1) (he : n*p = (r:ℝ)) (hr : r ≤ n)
    (hk : k ≤ n) : layerMass n p k ≤ layerMass n p r := by
  have hn (i : ℕ) : 0 ≤ layerMass n p i :=
    mul_nonneg (wordMass_pos hp hq n i).le (Nat.cast_nonneg _)
  rcases le_total k r with h|h
  · have hs (j : ℕ) (hj : j < r) : layerMass n p j ≤ layerMass n p (j+1) := by
      have ht : (j:ℝ)+1 ≤ r := by exact_mod_cast hj
      apply le_of_mul_le_mul_left _ (show 0 < ((j:ℝ)+1)*(1-p) from
        mul_pos (by positivity) (sub_pos.mpr hq))
      rw [layerMass_step (hj.trans_le hr)]
      exact mul_le_mul_of_nonneg_right (by linarith) (hn j)
    suffices le : ∀ d : ℕ, k ≤ d → d ≤ r → layerMass n p k ≤ layerMass n p d from le _ h le_rfl
    intro d hkd
    induction d,hkd using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ d _ ih =>
      intro hd
      exact (ih (by omega)).trans (hs d hd)
  · induction k,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_left _ (show 0 < ((j:ℝ)+1)*(1-p) from
        mul_pos (by positivity) (sub_pos.mpr hq))
      rw [layerMass_step (show j < n from hk)]
      have ht : (r:ℝ) ≤ j := Nat.cast_le.mpr hj
      exact mul_le_mul_of_nonneg_right (by linarith) (hn j)

end Marton
