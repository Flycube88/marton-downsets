import Marton.Variance

/-! §5.2, Lemma 5.4: adapt the size of a reverse step to the already exposed
future, without changing its prescribed mean. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ} {s : Fin n → ℝ}

/-- Lemma 5.4: the maximum permitted amplitude as a function of g. -/
def allowance (x : ℝ) : ℝ := min (3/4) (1-|x|)

/-- Lemma 5.4: the parabola is below both pieces of the cap. -/
theorem allowance_lower (x : ℝ) : 3/4 - x^2 ≤ allowance x := by
  apply le_min
  · linarith [sq_nonneg x]
  · nlinarith [sq_nonneg (|x|-1/2), sq_abs x]

/-- Lemma 5.4: a valid state admits a nonnegative step. -/
theorem allowance_nonneg {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ allowance x :=
  le_min (by norm_num) (sub_nonneg.mpr hx)

/-- Lemma 5.4: the variance bound supplies more mean amplitude than α. -/
theorem allowance_avg {Ω : Type} [Fintype Ω] (p : Law Ω) (g : Ω → ℝ)
    (hv : p.avg (fun x => (g x)^2) ≤ 1/5) :
    alpha ≤ p.avg (fun x => allowance (g x)) := by
  have h := p.avg_mono (f := fun x => 3/4 - (g x)^2)
    (g := fun x => allowance (g x)) (fun x => allowance_lower _)
  rw [Law.avg_sub, Law.avg_const] at h
  unfold alpha
  linarith

/-- Lemma 5.4: choose the random amplitude Δ by scaling down the cap.
Its dependence on the mask is restricted to the same coordinates as g. -/
theorem choose_amplitude (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    (g : Coords n → ℝ) (J : Coords n) (hg : Depends J g)
    (hb : ∀ I, |g I| ≤ 1) (hv : (maskLaw hs).avg (fun I => (g I)^2) ≤ 1/5) :
    ∃ D : Coords n → ℝ, Depends J D ∧
      (∀ I, 0 ≤ D I ∧ D I ≤ 3/4 ∧ D I ≤ 1 - |g I|) ∧ (maskLaw hs).avg D = alpha := by
  let m := (maskLaw hs).avg (fun I => allowance (g I))
  have hm : alpha ≤ m := allowance_avg _ _ hv
  have hp : 0 < alpha := by norm_num [alpha]
  have hm0 : 0 < m := hp.trans_le hm
  let c := alpha/m
  have hc : c ≤ 1 := (div_le_one hm0).mpr hm
  refine ⟨fun I => c * allowance (g I), ?_, ?_, ?_⟩
  · intro I K he
    simp only [hg I K he]
  · intro I
    have ha := allowance_nonneg (hb I)
    have hu : c * allowance (g I) ≤ allowance (g I) :=
      (mul_le_mul_of_nonneg_right hc ha).trans_eq (one_mul _)
    exact ⟨mul_nonneg (div_nonneg hp.le hm0.le) ha, hu.trans (min_le_left _ _),
      hu.trans (min_le_right _ _)⟩
  · rw [Law.avg_mul]
    exact div_mul_cancel₀ _ hm0.ne'

/-- Lemma 5.4: upper bound for the second moment of the selected amplitude. -/
theorem amplitude_sq {Ω : Type} [Fintype Ω] (p : Law Ω) (D : Ω → ℝ)
    (hb : ∀ x, 0 ≤ D x ∧ D x ≤ 3/4) (hm : p.avg D = alpha) :
    p.avg (fun x => (D x)^2) ≤ 81/200 := by
  have h := p.avg_mono (f := fun x => (D x)^2) (g := fun x => (3/4) * D x)
    (fun x => by dsimp only; rw [sq]; exact mul_le_mul_of_nonneg_right (hb x).2 (hb x).1)
  rw [Law.avg_mul, hm] at h
  norm_num [alpha] at h ⊢
  exact h

/-- Lemma 5.4: the unperturbed allocation always lies in the unit interval. -/
theorem head_mem {x g : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hg : |g| ≤ 1) :
    x + bv x * g ∈ Set.Icc (0:ℝ) 1 := by
  have hv := bv_nonneg hx
  obtain ⟨hl,hu⟩ := abs_le.mp hg
  have h1 := mul_le_mul_of_nonneg_left hl hv
  have h2 := mul_le_mul_of_nonneg_left hu hv
  unfold bv at *
  constructor <;> nlinarith [sq_nonneg (1-x), sq_nonneg x]

/-- Lemma 5.4 (5.9): both possible values of r_i lie between zero and one. -/
theorem perturbed_mem {x g D m : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hg : |g| ≤ 1)
    (hd : 0 ≤ D) (hd' : D ≤ 1-|g|) (hm : m = 0 ∨ m = 1) :
    x + bv x*g + D*(m-x) ∈ Set.Icc (0:ℝ) 1 := by
  have hu := head_mem hx hg
  have hpos := abs_nonneg g
  have hle := le_abs_self g
  have hge := neg_le_abs g
  have h1 : - (1-D) ≤ g := by linarith
  have h2 : g ≤ 1-D := by linarith
  have hd1 : D ≤ 1 := by linarith
  have hv := bv_nonneg hx
  have h3 := mul_le_mul_of_nonneg_left h1 hv
  have h4 := mul_le_mul_of_nonneg_left h2 hv
  have h5 := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hd1)
  have h6 := mul_nonneg (sq_nonneg (1-x)) (sub_nonneg.mpr hd1)
  rcases hm with rfl|rfl
  · constructor
    · unfold bv at *; linarith
    · linarith [hu.2, mul_nonneg hd hx.1]
  · constructor
    · linarith [hu.1, mul_nonneg hd (sub_nonneg.mpr hx.2)]
    · unfold bv at *; linarith

/-- Lemma 5.4 (5.9): an admissible reverse step preserves |g| ≤ 1. -/
theorem state_step_bound {x g D m V : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ D) (hd' : D ≤ 1-|g|) (hm : m = 0 ∨ m = 1) (hV : 9/4 ≤ V) :
    |g - D*(m-x)/V| ≤ 1 := by
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have he : |m-x| ≤ 1 := by
    rw [abs_le]
    rcases hm with rfl|rfl <;> constructor <;> linarith [hx.1,hx.2]
  have hstep : |D*(m-x)/V| ≤ D := by
    rw [abs_div, abs_mul, abs_of_nonneg hd, abs_of_nonneg hV0.le, div_le_iff₀ hV0]
    exact mul_le_mul_of_nonneg_left (he.trans hV1) hd
  calc
    _ ≤ |g| + |D*(m-x)/V| := abs_sub _ _
    _ ≤ 1 := by linarith

/-- Lemma 5.4: a telescoping bound with 81/200 · 10/9 = 9/20. -/
theorem variance_step_bound {a V : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4)
    (hv : 9/4 ≤ V) :
    (81/200)*a/V^2 ≤ 9/20 * (1/V - 1/(V+a)) := by
  have hv0 : 0 < V := by linarith
  have hw0 : 0 < V+a := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (show 9*a ≤ V by linarith) ha]

end Marton
