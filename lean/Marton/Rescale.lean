import Marton.Xor
import Marton.Masks

/-!
# One step of the coupling in Theorems 4.2 and 5.1
We use likelihood ratios on finite sample spaces. A ratio on an impossible
branch is set to one. Its mass is zero before and after the change of law.
-/

noncomputable section
open Finset
namespace Marton
variable {n : ℕ}

/-- §4: index set of a history. -/
@[simp] theorem mem_initial {k : ℕ} {i : Fin n} : i ∈ initial n k ↔ i.val < k := by
  simp [initial]

/-- §4: the first history is empty. -/
@[simp] theorem initial_zero (n : ℕ) : initial n 0 = ∅ := by ext; simp

/-- §4: all coordinates are used at the last stage. -/
@[simp] theorem initial_full (n : ℕ) : initial n n = univ := by ext; simp

/-- §4: one step in coordinate order. -/
theorem initial_succ (i : Fin n) : initial n (i.val+1) = insert i (initial n i.val) := by
  ext j
  simp only [mem_initial, mem_insert, ← Fin.val_inj]
  omega

/-- §4: a bit cannot belong to its own past. -/
@[simp] theorem notMem_initial (i : Fin n) : i ∉ initial n i.val := by simp

/-- §4: an earlier history can be recovered from a later one. -/
theorem past_past {k l : ℕ} (hk : k ≤ l) (x : F2 n) : past k (past l x) = past k x := by
  apply past_eq.mpr
  intro i hi
  simp [past, mask, hi.trans_le hk]

/-- §4: a likelihood ratio, with a harmless value on impossible branches. -/
def ratio (a b : ℝ) := if a = 0 then 1 else b / a

/-- §4: do not create mass in an impossible branch. -/
def Compatible (a b : ℝ) : Prop :=
  b ∈ Set.Icc (0:ℝ) 1 ∧ (a = 0 → b = 0) ∧ (a = 1 → b = 1)

/-- §4: exact cancellation, including a = 0. -/
theorem mul_ratio {a b : ℝ} (hz : a = 0 → b = 0) : a * ratio a b = b := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, hz ha]
  · rw [ratio, if_neg ha, mul_div_cancel₀ _ ha]

/-- §4: ratio for the observed bit d. -/
def likelihood (a b : ℝ) (d : Bit) :=
  if d = 1 then ratio a b else ratio (1-a) (1-b)

/-- §4: admissible changes of the transition have nonnegative likelihoods. -/
theorem likelihood_nonneg {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : Compatible a b)
    (d : Bit) : 0 ≤ likelihood a b d := by
  unfold likelihood ratio
  split
  · split
    · exact zero_le_one
    · exact div_nonneg hb.1.1 ha.1
  · split
    · exact zero_le_one
    · exact div_nonneg (sub_nonneg.mpr hb.1.2) (sub_nonneg.mpr ha.2)

/-- §4: a rescaled bit has the prescribed two masses. -/
theorem likelihood_law {a b : ℝ} (hc : Compatible a b) :
    (1-a)*likelihood a b 0 = 1-b ∧ a*likelihood a b 1 = b := by
  simp only [likelihood, if_neg (by decide : (0:Bit) ≠ 1), if_true]
  refine ⟨mul_ratio ?_, mul_ratio hc.2.1⟩
  intro he
  rw [hc.2.2 (by linarith)]
  ring

/-- §4: averaging the likelihood over the mask preserves the original transition. -/
theorem likelihood_mix {a b c s : ℝ} (hm : (1-s)*b + s*c = a) (d : Bit) :
    (1-s)*likelihood a b d + s*likelihood a c d = 1 := by
  unfold likelihood ratio
  by_cases hd : d = 1
  · simp only [if_pos hd]
    by_cases ha : a = 0
    · simp [ha]
    · rw [if_neg ha, if_neg ha, ← mul_div_assoc, ← mul_div_assoc, ← add_div, hm, div_self ha]
  · simp only [if_neg hd]
    by_cases ha : 1-a = 0
    · rw [if_pos ha, if_pos ha]; ring
    · have h' : (1-s)*(1-b) + s*(1-c) = 1-a := by linarith
      rw [if_neg ha, if_neg ha, ← mul_div_assoc, ← mul_div_assoc, ← add_div, h', div_self ha]

namespace Law
/-- §4: probability of one evaluated at a supplied history y. -/
def atPast (p : Law (F2 n)) (i : Fin n) (y : F2 n) :=
  p.prob (fun x => x i) (past i.val) y

/-- §4: a convenient disintegration identity for an arbitrary payoff of the
current bit and the earlier history. -/
theorem bit_split (p : Law (F2 n)) (i : Fin n) (f : Bit → F2 n → ℝ) :
    p.avg (fun x => f (x i) (past i.val x)) =
    p.avg (fun x => (1-p.nextP i x)*f 0 (past i.val x) + p.nextP i x*f 1 (past i.val x)) := by
  have he := p.prob_test (fun x => x i) (past i.val) (fun y => f 1 y - f 0 y)
  calc
    _ = p.avg (fun x => f 0 (past i.val x) +
        (if x i = 1 then f 1 (past i.val x)-f 0 (past i.val x) else 0)) := by
      apply avg_congr
      intro x _
      rcases bit_cases (x i) with hx|hx <;> simp [hx]
    _ = _ := by
      rw [avg_add, ← he, ← avg_add]
      apply avg_congr
      intro x _
      unfold nextP
      ring

/-- §4: dependence only on earlier bits suffices to condition an arbitrary payoff. -/
theorem bit_split_dep (p : Law (F2 n)) (i : Fin n) (f : Bit → F2 n → ℝ)
    (hf : ∀ d x, f d (past i.val x) = f d x) :
    p.avg (fun x => f (x i) x) =
    p.avg (fun x => (1-p.nextP i x)*f 0 x + p.nextP i x*f 1 x) := by
  simpa only [hf] using p.bit_split i f

end Law

/-- §§4–5: the two alternative forward transitions at a history. -/
structure Rule (p : Law (F2 n)) (s : Fin n → ℝ) where
  t : Fin n → Bool → F2 n → ℝ
  compatible : ∀ i b y, Compatible (p.atPast i y) (t i b y)
  mixture : ∀ i y, (1-s i)*t i false y + s i*t i true y = p.atPast i y

namespace Rule
variable {p : Law (F2 n)} {s : Fin n → ℝ} (R : Rule p s)

/-- §4: one transition, evaluated on a full word. -/
def step (i : Fin n) (b : Bool) (x : F2 n) := R.t i b (past i.val x)

/-- §4: the transition only needs the past. -/
theorem step_past (i : Fin n) (b : Bool) (x : F2 n) :
    R.step i b (past i.val x) = R.step i b x := by
  simp only [step, past_past le_rfl]

/-- §4: wordwise likelihood factor at index i. -/
def factor (I : Coords n) (i : Fin n) (x : F2 n) :=
  likelihood (p.nextP i x) (R.step i (decide (i ∈ I)) x) (x i)

/-- §4: product of the factors for indices before k. -/
def density (I : Coords n) (k : ℕ) (x : F2 n) :=
  ∏ i ∈ initial n k, R.factor I i x

/-- §4: nonnegative density. -/
theorem density_nonneg (I : Coords n) (k : ℕ) (x : F2 n) : 0 ≤ R.density I k x :=
  prod_nonneg (fun i _ => likelihood_nonneg (p.nextP_mem i x) (R.compatible i _ _) _)

/-- §4: density recursion. -/
theorem density_succ (I : Coords n) (i : Fin n) (x : F2 n) :
    R.density I (i.val+1) x = R.factor I i x * R.density I i.val x := by
  rw [density, initial_succ, prod_insert (notMem_initial i)]
  rfl

/-- §4: no change before the first bit. -/
@[simp] theorem density_zero (I : Coords n) (x : F2 n) : R.density I 0 x = 1 := by
  simp [density]

/-- §4: the partial product only depends on the mask history. -/
theorem density_dep (k : ℕ) (x : F2 n) : Depends (initial n k) (fun I => R.density I k x) := by
  intro I K h
  apply prod_congr rfl
  intro j hj
  simp [factor, h j hj]

/-- §4: the partial product only depends on the word history. -/
theorem density_past (I : Coords n) {k l : ℕ} (hkl : k ≤ l) (x : F2 n) :
    R.density I k (past l x) = R.density I k x := by
  apply prod_congr rfl
  intro i hi
  have hil := (mem_initial.mp hi).trans_le hkl
  have he : past l x i = x i := by simp [past, mask, hil]
  simp only [factor, step, Law.nextP, past_past hil.le, he]

end Rule
end Marton
