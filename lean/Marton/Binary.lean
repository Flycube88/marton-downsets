import Marton.Average

/-! §§4–5: conditional bit entropy, including events of mass zero. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton

/-- §4: a sum over the binary alphabet. -/
theorem sum_bit (f : Bit → ℝ) : ∑ b, f b = f 0 + f 1 := by
  have hu : (univ : Finset Bit) = {0,1} := by
    ext b
    simp [bit_cases b]
  rw [hu, sum_pair (by decide : (0:Bit) ≠ 1)]

/-- §4: normalization in bits. -/
@[simp] theorem h_zero : h 0 = 0 := by simp [h]
/-- §4: entropy of a deterministic one. -/
@[simp] theorem h_one : h 1 = 0 := by simp [h]
/-- §4: entropy of an unbiased bit. -/
@[simp] theorem h_half : h (1/2) = 1 := by
  rw [h, one_div, Real.binEntropy_two_inv, div_self log_two_pos.ne']

/-- §4: exchange the labels of a bit. -/
@[simp] theorem h_symm (p : ℝ) : h (1-p) = h p := by simp [h]

/-- §4: the range of binary entropy. -/
theorem h_mem {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) : h p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Real.binEntropy_nonneg hp.1 hp.2) log_two_pos.le,
    (div_le_one log_two_pos).mpr Real.binEntropy_le_log_two⟩

/-- Lemma 4.1: concavity of the normalized entropy. -/
theorem h_concave : ConcaveOn ℝ (Set.Icc 0 1) h := by
  have hc := Real.strictConcave_binEntropy.concaveOn.smul (inv_nonneg.mpr log_two_pos.le)
  simpa only [h, div_eq_mul_inv, smul_eq_mul, mul_comm (Real.log 2)⁻¹] using hc

/-- Lemma 4.1: monotonicity up to one half. -/
theorem h_mono : MonotoneOn h (Set.Icc 0 (1/2)) := by
  intro x hx y hy hxy
  rw [one_div] at hx hy
  exact div_le_div_of_nonneg_right (Real.binEntropy_strictMonoOn.monotoneOn hx hy hxy)
    log_two_pos.le

/-- §4: choose the less likely label, breaking ties by the label one. -/
def small (p : ℝ) := min p (1-p)

/-- §4: relabeling does not affect the binary entropy. -/
@[simp] theorem h_small (p : ℝ) : h (small p) = h p := by
  rw [small, min_def]
  split <;> simp

/-- §4: a minority probability is between zero and one half. -/
theorem small_mem {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    small p ∈ Set.Icc (0:ℝ) (1/2) := by
  refine ⟨le_min hp.1 (sub_nonneg.mpr hp.2), ?_⟩
  rw [small, min_le_iff]
  by_cases h : p ≤ 1/2
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- §4 (4.3): sum modulo two is unchanged in entropy under either label swap. -/
theorem h_star_small (x y : ℝ) : h (star (small x) (small y)) = h (star x y) := by
  have hx : star (1-x) y = 1 - star x y := by unfold star; ring
  have hy : star x (1-y) = 1 - star x y := by unfold star; ring
  have hz : star (1-x) (1-y) = star x y := by unfold star; ring
  simp only [small, min_def]
  split <;> split <;> simp [hx,hy,hz]

/-- §4: contribution of a fiber of mass a whose bit has probability p of being one. -/
theorem entropy_split (a p : ℝ) :
    -(a*(1-p)) * lg (a*(1-p)) + -(a*p) * lg (a*p) =
      -a * lg a + a * h p := by
  have h0 (x : ℝ) : -x * lg x = Real.negMulLog x / Real.log 2 := by
    rw [lg, Real.logb, Real.negMulLog, mul_div_assoc]
  rw [h0, h0, h0, Real.negMulLog_mul, Real.negMulLog_mul, h,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

namespace Law
variable {Ω α : Type} [Fintype Ω]
variable (p : Law Ω) (X : Ω → Bit) (Y : Ω → α)

/-- §4: mass on a history where the next bit is one. -/
def ones (a : α) := p.mass (fun x => (X x,Y x)) (1,a)

/-- §4: conditional probability of the bit one. Zero on impossible histories. -/
def prob (a : α) := p.ones X Y a / p.mass Y a

/-- §4: partition the history fiber according to the value of the next bit. -/
theorem mass_split (a : α) :
    p.mass (fun x => (X x,Y x)) (0,a) + p.ones X Y a = p.mass Y a := by
  unfold ones mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases bit_cases (X x) with h|h <;> simp [h]

/-- §4: the probability of a subevent is at most the mass of the history. -/
theorem ones_le (a : α) : p.ones X Y a ≤ p.mass Y a := by
  have hm := p.mass_nonneg (fun x => (X x,Y x)) (0,a)
  exact (le_add_of_nonneg_left hm).trans_eq (p.mass_split X Y a)

/-- §4: bounds on conditional probabilities including impossible histories. -/
theorem prob_mem (a : α) : p.prob X Y a ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0 ≤ p.ones X Y a := p.mass_nonneg _ _
  have hm := p.mass_nonneg Y a
  refine ⟨div_nonneg hp hm, ?_⟩
  rcases hm.eq_or_lt with hz|hz
  · simp [prob, ← hz]
  · exact (div_le_one hz).mpr (p.ones_le X Y a)

/-- §4: the defining conditional probability identity at bit one. -/
theorem mass_mul_prob (a : α) : p.mass Y a * p.prob X Y a = p.ones X Y a := by
  rcases (p.mass_nonneg Y a).eq_or_lt with hz|hz
  · have h1 := (p.ones_le X Y a).trans_eq hz.symm
    have h2 : 0 ≤ p.ones X Y a := p.mass_nonneg _ _
    rw [← hz, zero_mul, le_antisymm h1 h2]
  · exact mul_div_cancel₀ _ hz.ne'

/-- §4: the analogous conditional probability identity at bit zero. -/
theorem mass_mul_compl (a : α) :
    p.mass Y a * (1 - p.prob X Y a) = p.mass (fun x => (X x,Y x)) (0,a) := by
  rw [mul_one_sub, mass_mul_prob]
  linarith [p.mass_split X Y a]

variable [Fintype α]

/-- §4 (4.3): conditional entropy is a mean of binary entropies. -/
theorem condH_bit_sum : p.condH X Y = ∑ a, p.mass Y a * h (p.prob X Y a) := by
  rw [condH, H, Fintype.sum_prod_type_right, H, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [sum_bit]
  change -p.mass _ (0,a) * lg (p.mass _ (0,a)) + -p.ones X Y a * lg (p.ones X Y a)
    - -p.mass Y a * lg (p.mass Y a) = _
  rw [← p.mass_mul_compl X Y a, ← p.mass_mul_prob X Y a, entropy_split]
  ring

/-- §4 (4.3): form evaluated on the original sample space. -/
theorem condH_bit : p.condH X Y = p.avg (fun x => h (p.prob X Y (Y x))) := by
  rw [condH_bit_sum]
  exact p.avg_mass Y (fun a => h (p.prob X Y a))

/-- §4: the conditional entropy of one bit lies in the unit interval. -/
theorem condH_bit_mem : p.condH X Y ∈ Set.Icc (0:ℝ) 1 := by
  rw [condH_bit]
  constructor
  · exact (p.avg_const 0).symm.le.trans (p.avg_mono fun i => (h_mem (p.prob_mem X Y _)).1)
  · exact (p.avg_mono (g := fun _ => 1) (fun i => (h_mem (p.prob_mem X Y _)).2)).trans_eq
      (p.avg_const 1)
end Law
end Marton
