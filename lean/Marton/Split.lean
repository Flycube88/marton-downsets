import Marton.Coupling

/-! §§4–5: express a conditional bit law by its minority probability. -/
noncomputable section
open Finset
namespace Marton

/-- §4: possible minority probabilities. -/
abbrev halfRange := Set.Icc (0:ℝ) (1/2)

/-- §4: undo the exchange of the two labels at a given history. -/
def relabel (a b : ℝ) := if a ≤ 1-a then b else 1-b

/-- §4: the entropy ignores the relabeling. -/
@[simp] theorem h_relabel (a b : ℝ) : h (relabel a b) = h b := by
  unfold relabel; split <;> simp

/-- §4: undoing the label choice restores the original transition. -/
@[simp] theorem relabel_small (a : ℝ) : relabel a (small a) = a := by
  unfold relabel small
  split
  next ha => rw [min_eq_left ha]
  next ha => rw [min_eq_right (le_of_not_ge ha), sub_sub_cancel]

/-- §§4–5: rules for each mask bit, acting on the less likely probability. -/
structure Split {n : ℕ} (s : Fin n → ℝ) where
  val : Fin n → Bool → ℝ → ℝ
  mem : ∀ i b a, a ∈ halfRange → val i b a ∈ halfRange
  zero : ∀ i b, val i b 0 = 0
  mix : ∀ i a, a ∈ halfRange → (1-s i)*val i false a + s i*val i true a = a

namespace Split
variable {n : ℕ} {s : Fin n → ℝ} (D : Split s) (p : Law (F2 n))

/-- §4: convert a minority rule to transition probabilities for the label one. -/
def toRule : Rule p s where
  t i b y := relabel (p.atPast i y) (D.val i b (small (p.atPast i y)))
  compatible i b y := by
    have hm := D.mem i b _ (small_mem (show p.atPast i y ∈ Set.Icc (0:ℝ) 1 from
      p.prob_mem _ _ _))
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨ha,hb⟩ := hm
      unfold relabel
      split <;> constructor <;> linarith
    · intro he
      rw [he]
      norm_num [relabel, small, D.zero]
    · intro he
      rw [he]
      norm_num [relabel, small, D.zero]
  mixture i y := by
    have hm := D.mix i _ (small_mem (show p.atPast i y ∈ Set.Icc (0:ℝ) 1 from
      p.prob_mem _ _ _))
    unfold relabel
    by_cases he : p.atPast i y ≤ 1-p.atPast i y
    · rw [if_pos he, if_pos he]
      exact hm.trans (min_eq_left he)
    · rw [if_neg he, if_neg he]
      have he' : small (p.atPast i y) = 1-p.atPast i y := min_eq_right (by linarith)
      linarith

/-- §4: the paid entropy is exactly the entropy of the chosen minority value. -/
theorem h_step (i : Fin n) (b : Bool) (x : F2 n) :
    h ((D.toRule p).step i b x) = h (D.val i b (p.minority i x)) := by
  unfold Rule.step toRule
  simp only [h_relabel]
  rfl

/-- §§4–5: a reusable identity for the expected contribution of one bit. -/
theorem payoff (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) (i : Fin n) (c : Bool → ℝ) :
    (maskLaw hs).avg (fun I => c (decide (i ∈ I)) * ((D.toRule p).tilt I).bitH i) =
    p.avg (fun x => (1-s i)*(c false*h (D.val i false (p.minority i x))) +
      s i*(c true*h (D.val i true (p.minority i x)))) := by
  rw [Rule.tilted_payoff]
  simp only [D.h_step]

end Split

/-- Theorem 4.2: transition when the bit is selected. -/
def selected (s a : ℝ) := min (a/s) (1/2)

/-- Theorem 4.2: transition when the bit is omitted. -/
def omitted (s a : ℝ) :=
  if s = 1 then a else (a - s * selected s a) / (1-s)

/-- Theorem 4.2: bounds on the selected transition. -/
theorem selected_mem {a s : ℝ} (ha : a ∈ halfRange) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    selected s a ∈ halfRange :=
  ⟨le_min (div_nonneg ha.1 hs.1) (by norm_num), min_le_right _ _⟩

/-- Theorem 4.2: bounds on the omitted transition. -/
theorem omitted_mem {a s : ℝ} (ha : a ∈ halfRange) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    omitted s a ∈ halfRange := by
  unfold omitted
  split
  · exact ha
  next hne =>
    have hp := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    rcases hs.1.eq_or_lt with hz|hz
    · simpa [← hz] using ha
    by_cases h : a/s ≤ 1/2
    · rw [selected, min_eq_left h, mul_div_cancel₀ _ hz.ne', sub_self, zero_div]
      constructor <;> norm_num
    · rw [selected, min_eq_right (le_of_not_ge h)]
      refine ⟨div_nonneg (by linarith [(lt_div_iff₀ hz).mp (lt_of_not_ge h)]) hp.le, ?_⟩
      rw [div_le_iff₀ hp]
      linarith [ha.2]

/-- Theorem 4.2: exact mixture with the stated endpoint conventions. -/
theorem selected_mix {a s : ℝ} (ha : a ∈ halfRange) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (1-s)*omitted s a + s*selected s a = a := by
  by_cases he : s = 1
  · simp only [he, selected, div_one, min_eq_left ha.2, sub_self, zero_mul, one_mul, zero_add]
  · rw [omitted, if_neg he, mul_div_cancel₀ _ (sub_pos.mpr (lt_of_le_of_ne hs.2 he)).ne']
    ring

/-- Theorem 4.2: at s = 0 the unused selected branch can be assigned zero. -/
def randomSplit {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) : Split s where
  val i b a := if b then selected (s i) a else omitted (s i) a
  mem i b a ha := by
    cases b
    · exact omitted_mem ha (hs i)
    · exact selected_mem ha (hs i)
  zero i b := by
    cases b <;> simp [omitted, selected]
  mix i a ha := selected_mix ha (hs i)

end Marton
