import Marton.Allowance

/-! §5.2, Lemma 5.4. Independence at a single reverse step. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ} {s : Fin n → ℝ}

/-- §5.2: an update uses the current mask bit and an amplitude seen from the future. -/
def shock (s : Fin n → ℝ) (i : Fin n) (D : Coords n → ℝ) (I : Coords n) :=
  D I * (mark i I - s i)

/-- Lemma 5.4: the random variable with the target conditional mean. -/
def reward (s : Fin n → ℝ) (i : Fin n) (I : Coords n) :=
  s i + alpha * (mark i I - s i)

/-- Lemma 5.4: a centered mask bit is measurable at the current time. -/
theorem center_dep (s : Fin n → ℝ) (i : Fin n) :
    Depends (initial n (i.val+1)) (fun I => mark i I - s i) := by
  intro I K he
  simp [mark, he i (by simp)]

/-- Lemma 5.4: mask dependence of the state after a reverse update. -/
theorem reverse_dep {i : Fin n} {D g : Coords n → ℝ}
    (hd : Depends (initial n (i.val+1))ᶜ D) (hg : Depends (initial n (i.val+1))ᶜ g)
    (V : ℝ) :
    Depends (initial n i.val)ᶜ (fun I => g I - shock s i D I / V) := by
  intro I K he
  have htail : ∀ j ∈ (initial n (i.val+1))ᶜ, j ∈ I ↔ j ∈ K := by
    intro j hj
    apply he
    simp at hj ⊢
    omega
  have hi := he i (by simp)
  simp only [hg I K htail, shock, hd I K htail, mark, hi]

variable (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)

/-- Lemma 5.4: the reverse shock is centered. -/
theorem shock_mean {i : Fin n} {D : Coords n → ℝ} (hd : Depends (initial n (i.val+1))ᶜ D) :
    (maskLaw hs).avg (shock s i D) = 0 := by
  unfold shock
  rw [mask_independent hs hd (center_dep s i) disjoint_compl_left, avg_mark_center, mul_zero]

/-- Lemma 5.4: the old state has zero correlation with the shock. -/
theorem shock_orthogonal {i : Fin n} {D g : Coords n → ℝ}
    (hd : Depends (initial n (i.val+1))ᶜ D) (hg : Depends (initial n (i.val+1))ᶜ g) :
    (maskLaw hs).avg (fun I => g I * shock s i D I) = 0 := by
  have he : Depends (initial n (i.val+1))ᶜ (fun I => g I * D I) :=
    fun I K h => by simp only [hg I K h, hd I K h]
  have h := shock_mean hs he
  change (maskLaw hs).avg (fun I => g I * D I * (mark i I - s i)) = 0 at h
  simpa only [shock, mul_assoc] using h

/-- Lemma 5.4: factor the second moment into a variance and an amplitude moment. -/
theorem shock_sq {i : Fin n} {D : Coords n → ℝ}
    (hd : Depends (initial n (i.val+1))ᶜ D)
    (hv : (maskLaw hs).avg (fun I => (D I)^2) ≤ 81/200) :
    (maskLaw hs).avg (fun I => (shock s i D I)^2) ≤ 81/200 * bv (s i) := by
  have hD : Depends (initial n (i.val+1))ᶜ (fun I => D I ^ 2) :=
    fun I K h => by simp only [hd I K h]
  have hM : Depends (initial n (i.val+1)) (fun I => (mark i I - s i)^2) :=
    fun I K h => by simp only [center_dep s i I K h]
  simp only [shock, mul_pow]
  rw [mask_independent hs hD hM disjoint_compl_left, avg_mark_sq]
  exact mul_le_mul_of_nonneg_right hv (bv_nonneg (hs i))

/-- Lemma 5.4 (5.9): exact variance increment. -/
theorem reverse_variance {i : Fin n} {D g : Coords n → ℝ}
    (hd : Depends (initial n (i.val+1))ᶜ D) (hg : Depends (initial n (i.val+1))ᶜ g)
    (V : ℝ) :
    (maskLaw hs).avg (fun I => (g I - shock s i D I / V)^2) =
      (maskLaw hs).avg (fun I => (g I)^2) +
      (maskLaw hs).avg (fun I => (shock s i D I)^2) / V^2 := by
  have he (I : Coords n) : (g I - shock s i D I / V)^2 =
      ((g I)^2 - (2/V)*(g I*shock s i D I)) + (1/V^2)*(shock s i D I)^2 := by ring
  simp_rw [he]
  rw [Law.avg_add, Law.avg_sub, Law.avg_mul, Law.avg_mul, shock_orthogonal hs hd hg]
  ring

/-- Lemma 5.4 (5.7) tested against an arbitrary function of the mask through i.
This is stronger than just testing individual atoms. -/
theorem reverse_payoff {i : Fin n} {D g e : Coords n → ℝ}
    (hd : Depends (initial n (i.val+1))ᶜ D) (hg : Depends (initial n (i.val+1))ᶜ g)
    (he : Depends (initial n (i.val+1)) e) (h0 : (maskLaw hs).avg g = 0)
    (hm : (maskLaw hs).avg D = alpha) :
    (maskLaw hs).avg (fun I => (s i + bv (s i)*g I + shock s i D I)*e I) =
    (maskLaw hs).avg (fun I => reward s i I * e I) := by
  have hme : Depends (initial n (i.val+1)) (fun I => (mark i I - s i)*e I) :=
    fun I K h => by simp only [center_dep s i I K h, he I K h]
  simp only [reward, shock, add_mul, mul_assoc]
  rw [Law.avg_add, Law.avg_add, Law.avg_add]
  rw [Law.avg_mul _ (bv (s i)), mask_independent hs hg he disjoint_compl_left,
    mask_independent hs hd hme disjoint_compl_left, Law.avg_mul _ alpha, h0, hm]
  ring

/-- Lemma 5.4: E g_j² ≤ 9/20 times the telescoping difference of reciprocal
variances, which is at most 1/5 above the cutoff. -/
theorem variance_ceiling {V W : ℝ} (hv : 9/4 ≤ V) (hw : 0 ≤ W) :
    9/20 * (1/V - 1/W) ≤ 1/5 := by
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 9/4) hv
  linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) hw]

end Marton
