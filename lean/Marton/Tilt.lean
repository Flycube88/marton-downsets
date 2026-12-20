import Marton.Rescale

/-! Theorems 4.2 and 5.1: the conditional sample law for a realized mask. -/
noncomputable section
open Finset
namespace Marton.Rule
variable {n : ℕ} {p : Law (F2 n)} {s : Fin n → ℝ} (R : Rule p s)

/-- §4: multiply the density by one further factor. Conditional expectation
of that factor is one, provided the test only uses earlier bits. -/
theorem one_step (I : Coords n) (i : Fin n) (f : F2 n → ℝ)
    (hf : ∀ x, f (past i.val x) = f x) :
    p.avg (fun x => R.density I (i.val+1) x * f x) =
    p.avg (fun x => R.density I i.val x * f x) := by
  let b := decide (i ∈ I)
  let g := fun (d : Bit) (x : F2 n) =>
    likelihood (p.nextP i x) (R.step i b x) d * R.density I i.val x * f x
  have hg (d : Bit) (x : F2 n) : g d (past i.val x) = g d x := by
    simp only [g, Law.nextP, past_past le_rfl, step_past, density_past R I le_rfl, hf]
  simp_rw [density_succ]
  change p.avg (fun x => g (x i) x) = _
  rw [p.bit_split_dep i g hg]
  apply p.avg_congr
  intro x _
  have hl := likelihood_law (R.compatible i b (past i.val x))
  change (1-p.nextP i x)*likelihood (p.nextP i x) (R.step i b x) 0 = 1-R.step i b x ∧
    p.nextP i x*likelihood (p.nextP i x) (R.step i b x) 1 = R.step i b x at hl
  unfold g
  simp only [← mul_assoc, hl.1, hl.2]
  ring

/-- §4: testing on the event that the current bit is one. -/
theorem step_one (I : Coords n) (i : Fin n) (f : F2 n → ℝ)
    (hf : ∀ x, f (past i.val x) = f x) :
    p.avg (fun x => R.density I (i.val+1) x * (if x i = 1 then f x else 0)) =
    p.avg (fun x => R.density I i.val x * (R.step i (decide (i ∈ I)) x * f x)) := by
  let b := decide (i ∈ I)
  let g := fun (d : Bit) (x : F2 n) =>
    likelihood (p.nextP i x) (R.step i b x) d * R.density I i.val x * (if d = 1 then f x else 0)
  have hg (d : Bit) (x : F2 n) : g d (past i.val x) = g d x := by
    simp only [g, Law.nextP, past_past le_rfl, step_past, density_past R I le_rfl, hf]
  simp_rw [density_succ]
  change p.avg (fun x => g (x i) x) = _
  rw [p.bit_split_dep i g hg]
  apply p.avg_congr
  intro x _
  have hl : p.nextP i x*likelihood (p.nextP i x) (R.step i b x) 1 = R.step i b x :=
    (likelihood_law (R.compatible i b (past i.val x))).2
  unfold g
  simp only [if_neg (by decide : (0:Bit) ≠ 1), if_true, mul_zero, zero_add, ← mul_assoc, hl]
  dsimp [b]
  ring

/-- §4: summing out all later bits preserves the distribution of every prefix. -/
theorem restriction (I : Coords n) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n)
    (f : F2 n → ℝ) (hf : ∀ x, f (past k x) = f x) :
    p.avg (fun x => R.density I l x * f x) = p.avg (fun x => R.density I k x * f x) := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
    let i : Fin n := ⟨l, hl⟩
    have hf' : ∀ x, f (past i.val x) = f x := by
      intro x
      rw [← hf (past i.val x), past_past (show k ≤ i.val from hkl), hf]
    exact (R.one_step I i f hf').trans (ih (by omega))

/-- §4: likelihood ratios give a normalized law for each mask, including masks
of probability zero under the Bernoulli product. -/
theorem density_total (I : Coords n) : p.avg (R.density I n) = 1 := by
  have he := R.restriction I (Nat.zero_le n) le_rfl (fun _ => 1) (fun _ => rfl)
  simpa using he

/-- §§4–5: the new sample conditional on a fixed mask. -/
def tilt (I : Coords n) : Law (F2 n) where
  w x := p.w x * R.density I n x
  nonneg x := mul_nonneg (p.nonneg x) (R.density_nonneg I n x)
  total := R.density_total I

/-- §4: the support stays inside the given set A. -/
theorem tilt_supported {A : Family n} (hp : p.SupportedOn A) (I : Coords n) :
    (R.tilt I).SupportedOn A := by
  intro x hx
  simp [tilt, hp x hx]

/-- §4: expectation of a test of the first k coordinates under the new law. -/
theorem tilt_avg (I : Coords n) {k : ℕ} (hk : k ≤ n) (f : F2 n → ℝ)
    (hf : ∀ x, f (past k x) = f x) :
    (R.tilt I).avg f = p.avg (fun x => R.density I k x * f x) := by
  rw [← R.restriction I hk le_rfl f hf]
  simp only [Law.avg, tilt, mul_assoc]

/-- §4: exact transition identity at each history y, without dividing by its mass. -/
theorem tilt_transition (I : Coords n) (i : Fin n) (y : F2 n) :
    (R.tilt I).mass (past i.val) y * R.t i (decide (i ∈ I)) y =
    (R.tilt I).ones (fun x => x i) (past i.val) y := by
  let b := decide (i ∈ I)
  let f := fun x : F2 n => if past i.val x = y then (1:ℝ) else 0
  have hf (x : F2 n) : f (past i.val x) = f x := by simp only [f, past_past le_rfl]
  have hf1 (x : F2 n) : (if past (i.val+1) x i = 1 then f (past (i.val+1) x) else 0) =
      (if x i = 1 then f x else 0) := by
    have hi : past (i.val+1) x i = x i := by simp [past, mask]
    rw [hi]
    simp only [f, past_past (Nat.le_succ i.val)]
  calc
    _ = (R.tilt I).avg (fun x => R.step i b x * f x) := by
      rw [Law.mass, sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases hx : past i.val x = y <;> simp [b, f, step, hx]
    _ = p.avg (fun x => R.density I i.val x * (R.step i b x * f x)) :=
      R.tilt_avg I i.isLt.le _ (fun x => by simp only [step_past,hf])
    _ = (R.tilt I).avg (fun x => if x i = 1 then f x else 0) := by
      rw [R.tilt_avg I (show i.val+1 ≤ n from i.isLt) _ hf1, R.step_one I i f hf]
    _ = _ := by
      unfold Law.ones Law.mass Law.avg
      apply sum_congr rfl
      intro x _
      by_cases hx : past i.val x = y <;> by_cases hi : x i = 1 <;> simp [f,hx,hi]

/-- §5, proof after (5.10): formula for e_i(m) in terms of the earlier likelihood. -/
theorem tilt_bitH (I : Coords n) (i : Fin n) :
    (R.tilt I).bitH i = p.avg (fun x =>
      R.density I i.val x * h (R.step i (decide (i ∈ I)) x)) := by
  change (R.tilt I).condH (fun x => x i) (past i.val) = _
  rw [Law.condH_of_transition _ _ _ _ (R.tilt_transition I i)]
  exact R.tilt_avg I i.isLt.le (fun x => h (R.step i (decide (i ∈ I)) x))
    (fun x => by simp only [step_past])

/-- §5: the conditional entropy at i only depends on the mask through i. -/
theorem tilt_bitH_dep (i : Fin n) :
    Depends (initial n (i.val+1)) (fun I => (R.tilt I).bitH i) := by
  intro I K he
  simp only [tilt_bitH]
  apply p.avg_congr
  intro x _
  have hd := R.density_dep i.val x I K fun j hj =>
    he j (mem_initial.mpr ((mem_initial.mp hj).trans (Nat.lt_succ_self _)))
  have hi := he i (by simp)
  dsimp only at hd
  simp only [hd, hi]

end Marton.Rule
