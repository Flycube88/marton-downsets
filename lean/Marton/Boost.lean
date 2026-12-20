import Marton.Slack
import Marton.Uniform

/-! §5.1: from the two scalar inequalities of Lemma 5.3 to the local
conditional entropy estimates (5.5) and (5.6). -/
noncomputable section
open scoped Classical
namespace Marton

/-- §5.1: W_s is nonnegative on the closed square. -/
theorem cost_nonneg {s a : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ halfRange) :
    0 ≤ cost s a := by
  have hl : 0 ≤ lam s := by unfold lam; linarith [hs.2]
  have hl' : 0 ≤ 1-lam s := by unfold lam; linarith [hs.1]
  exact add_nonneg (mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hs.2)) (h_nonneg ha))
    (mul_nonneg (mul_nonneg hl' hs.1) (deficit_nonneg ha))

/-- §5.1: a null shift is always admissible. -/
theorem valid_zero (s : ℝ) {a : ℝ} (ha : a ∈ halfRange) : ValidStep s a 0 := by
  exact ⟨le_rfl, by rw [mul_zero]; exact ha.1, by rw [mul_zero]; exact sub_nonneg.mpr ha.2⟩

/-- §5.1: zero gain at a null shift, endpoints included. -/
@[simp] theorem boost_zero (s a : ℝ) : boost s a 0 = 0 := by simp [boost]

/-- §5.1: the two transitions belong to the required half interval. -/
theorem valid_pair {s a z : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ halfRange)
    (hz : ValidStep s a z) : a-s*z ∈ halfRange ∧ a+(1-s)*z ∈ halfRange := by
  obtain ⟨h0,h1,h2⟩ := hz
  exact ⟨⟨sub_nonneg.mpr h1, (sub_le_self _ (mul_nonneg hs.1 h0)).trans ha.2⟩,
    ⟨add_nonneg ha.1 (mul_nonneg (sub_nonneg.mpr hs.2) h0), by linarith⟩⟩

/-- §5.1: choosing a witness is sufficient. We never need to maximize G
or assert measurability on a continuum. -/
structure StepChoice (s a z : ℝ) : Prop where
  valid : ValidStep s a z
  zero : a = 0 → z = 0
  boundary : s = 0 ∨ s = 1 → z = 0
  gain : 0 ≤ boost s a z
  covers : s ∈ Set.Ioo (0:ℝ) 1 → excess a ≤ cost s a * boost s a z

/-- §5.1: pass from the witness statement (5.4) to a nonnegative gain. -/
theorem choose_step (hb : BoostEstimate) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (a : ℝ) : ∃ z, a ∈ halfRange → StepChoice s a z := by
  by_cases ha : a ∈ halfRange
  · by_cases hi : s ∈ Set.Ioo (0:ℝ) 1
    · obtain ⟨z,hz,hcov⟩ := hb a ha s hi
      by_cases hg : 0 ≤ boost s a z
      · refine ⟨z, fun _ => ⟨hz, ?_, ?_, hg, fun _ => hcov⟩⟩
        · intro he
          have h0 := hz.2.1
          rw [he] at h0
          exact le_antisymm (le_of_mul_le_mul_left (by simpa using h0 : s*z ≤ s*0) hi.1) hz.1
        · rintro (h|h) <;> linarith [hi.1,hi.2]
      · refine ⟨0, fun _ => ⟨valid_zero _ ha, fun _ => rfl, fun _ => rfl,
          by simp, fun _ => ?_⟩⟩
        rw [boost_zero, mul_zero]
        exact hcov.trans (mul_nonpos_of_nonneg_of_nonpos (cost_nonneg hs ha) (le_of_not_ge hg))
    · exact ⟨0, fun _ => ⟨valid_zero _ ha, fun _ => rfl, fun _ => rfl,
        by simp, fun h => (hi h).elim⟩⟩
  · exact ⟨0, fun h => (ha h).elim⟩

/-- (5.6): expand the two coefficients. For s = 1 the branch chosen above is
the identity, so no nonzero-denominator assumption is made there. -/
theorem paid_identity {s a z : ℝ} (hz : StepChoice s a z) :
    paidEntropy s (a-s*z) (a+(1-s)*z) = s*h a + bv s*boost s a z := by
  by_cases h1 : s = 1
  · rw [hz.boundary (Or.inr h1), h1]
    simp [paidEntropy, unitPayment, bv]
  have hne : 1-s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  simp only [paidEntropy, unitPayment, Bool.false_eq_true, if_false, if_true, bv, boost]
  field_simp
  ring

variable {n : ℕ}

/-- §5.1: exact expectation of W_s(P) when E h(P) = s. -/
theorem avg_cost (p : Law (F2 n)) (i : Fin n) :
    p.avg (fun x => cost (p.bitH i) (p.minority i x)) = bv (p.bitH i) := by
  unfold cost
  rw [Law.avg_add, Law.avg_mul, Law.avg_mul, Law.avg_sub, Law.avg_const, Law.avg_h_minority]
  unfold bv
  ring

/-- §5.1, inequality before (5.6). The boundary case uses (5.5). -/
theorem slack_boost (p : Law (F2 n)) (i : Fin n)
    (hs : SlackBound (p.bitH i) (p.slack i)) (Z : ℝ → ℝ)
    (hz : ∀ a ∈ halfRange, StepChoice (p.bitH i) a (Z a)) :
    p.slack i ≤ bv (p.bitH i) * p.avg (fun x =>
      boost (p.bitH i) (p.minority i x) (Z (p.minority i x))) := by
  by_cases hi : p.bitH i ∈ Set.Ioo (0:ℝ) 1
  · have h := p.slack_factor i (cost (p.bitH i)) (fun a => boost (p.bitH i) a (Z a))
      (fun _ ha => cost_nonneg (p.bitH_mem i) ha)
      (fun _ ha => (hz _ ha).gain) (fun _ ha => (hz _ ha).covers hi)
    rwa [avg_cost] at h
  · have hm := p.bitH_mem i
    have hc : p.bitH i = 0 ∨ p.bitH i = 1 := by
      by_contra h
      exact hi ⟨lt_of_le_of_ne hm.1 (fun e => h (Or.inl e.symm)),
        lt_of_le_of_ne hm.2 (fun e => h (Or.inr e))⟩
    have hv : bv (p.bitH i) = 0 := by rcases hc with h|h <;> simp [bv, h]
    exact hs.1.trans (by rw [hv, mul_zero, zero_mul])

/-- Theorem 5.1: Lemma 5.3 implies the local estimates, with one rule for
all coordinates of a given vector law. -/
theorem local_of_numeric (hs : ScalarEstimate) (hb : BoostEstimate) : LocalEstimates := by
  intro n p
  have hd (i : Fin n) := p.slack_of_scalar i hs
  have hex (i : Fin n) (a : ℝ) := choose_step hb (p.bitH_mem i) a
  let Z := fun i a => (hex i a).choose
  have hz (i) (a) (ha : a ∈ halfRange) : StepChoice (p.bitH i) a (Z i a) :=
    (hex i a).choose_spec ha
  let D : Split p.bitH := {
    val := fun i b a => if b then a+(1-p.bitH i)*Z i a else a-p.bitH i*Z i a
    mem := by
      intro i b a ha
      have hh := valid_pair (p.bitH_mem i) ha (hz i a ha).valid
      cases b
      · exact hh.1
      · exact hh.2
    zero := by
      intro i b
      have he := (hz i 0 ⟨le_rfl, by norm_num⟩).zero rfl
      simp [he]
    mix := by intro i a ha; simp; ring }
  refine ⟨hd,D,?_⟩
  intro i
  have he (x : F2 n) : paidEntropy (p.bitH i) (D.val i false (p.minority i x))
      (D.val i true (p.minority i x)) = p.bitH i * h (p.minority i x) +
      bv (p.bitH i) * boost (p.bitH i) (p.minority i x) (Z i (p.minority i x)) :=
    paid_identity (hz i _ (p.minority_mem i x))
  simp_rw [he]
  rw [Law.avg_add, Law.avg_mul, Law.avg_mul, Law.avg_h_minority, sq]
  exact add_le_add le_rfl (slack_boost p i (hd i) (Z i) (hz i))

/-- Theorem 5.1 with precisely Lemma 5.3 left as an explicit premise. -/
theorem fixed_projection_of_numeric (hs : ScalarEstimate) (hb : BoostEstimate) :
    FixedProjection := fixed_projection_of_local (local_of_numeric hs hb)

/-- Corollary 5.2 in integer form, depending only on the two scalar estimates. -/
theorem sharp_upper_of_numeric (hs : ScalarEstimate) (hb : BoostEstimate) : SharpUpper :=
  upper_of_fixed_projection (fixed_projection_of_numeric hs hb)

end Marton
