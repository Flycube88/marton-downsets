import Marton.Secants

/-! §5.3: a single displacement z works throughout a closed rectangle.
The actual selection frequency s is strictly between zero and one. -/
noncomputable section
namespace Marton

/-- §5.3: normalized upward increment A₀. -/
def upRate (b l z : ℝ) := (h (b+(1-l)*z)-h b)/(1-l)

/-- §5.3: normalized downward increment B₀. -/
def downRate (a r z : ℝ) := (h a-h (a-r*z))/r

/-- §5.3: lower bound on G from the opposite corners. -/
def gainLine (r u v : ℝ) := (alpha+(1-alpha)*r)*u - (1-alpha)*r*v

/-- §5.3: the analytic conditions on the rectangle that contains (p,s). -/
structure Window (a b l r p s z : ℝ) : Prop where
  hp : p ∈ halfRange
  hs : s ∈ Set.Ioo (0:ℝ) 1
  hl : 0 ≤ l
  hr : r ≤ 1
  left : a ≤ p
  right : p ≤ b
  low : l ≤ s
  high : s ≤ r
  pos : 0 < z
  negStep : r*z < a
  posStep : (1-l)*z ≤ 1/2-b

namespace Window
variable {a b l r p s z : ℝ} (w : Window a b l r p s z)
include w

/-- §5.3: the lower corner is in the entropy domain. -/
theorem lower_mem : a-r*z ∈ halfRange :=
  ⟨sub_nonneg.mpr w.negStep.le, (sub_le_self _
    (mul_nonneg (w.hs.1.le.trans w.high) w.pos.le)).trans (w.left.trans w.hp.2)⟩

/-- §5.3: the upper corner is in the entropy domain. -/
theorem upper_mem : b+(1-l)*z ∈ halfRange :=
  ⟨add_nonneg (w.hp.1.trans w.right)
    (mul_nonneg (sub_nonneg.mpr (w.low.trans w.hs.2.le)) w.pos.le), by linarith [w.posStep]⟩

/-- (5.4): the common z is admissible at every interior s. -/
theorem valid : ValidStep s p z :=
  ⟨w.pos.le, (mul_le_mul_of_nonneg_right w.high w.pos.le).trans (w.negStep.le.trans w.left),
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl w.low) w.pos.le).trans
      (w.posStep.trans (sub_le_sub le_rfl w.right))⟩

/-- §5.3: the lower bound A₀ for the normalized upper transition. -/
theorem up_le : upRate b l z ≤ upRate p s z := by
  have hh : p+(1-s)*z ≤ b+(1-l)*z := add_le_add w.right
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl w.low) w.pos.le)
  exact compare_increments w.hp w.upper_mem w.right hh (sub_pos.mpr w.hs.2)
    (sub_pos.mpr (w.low.trans_lt w.hs.2)) w.pos (by ring) (by ring)

/-- §5.3: the upper bound B₀ for the normalized lower transition. -/
theorem down_le : downRate p s z ≤ downRate a r z := by
  have hh := sub_le_sub w.left (mul_le_mul_of_nonneg_right w.high w.pos.le)
  exact compare_increments w.lower_mem w.hp hh w.left (w.hs.1.trans_le w.high)
    w.hs.1 w.pos (by ring) (by ring)

/-- §5.3: B₀ ≥ A₀ from the order of the two corner secants. -/
theorem rates_le : upRate b l z ≤ downRate a r z := by
  have h1 := w.hs.1.trans_le w.high
  have h2 := sub_pos.mpr (w.low.trans_lt w.hs.2)
  have h3 := w.left.trans w.right
  exact compare_increments w.lower_mem w.upper_mem
    ((sub_le_self a (mul_pos h1 w.pos).le).trans h3)
    (h3.trans (le_add_of_nonneg_right (mul_pos h2 w.pos).le))
    h1 h2 w.pos (by ring) (by ring)

/-- §5.3: combination of the two secant bounds as a lower bound for G.
The coefficient is evaluated at the right endpoint r. -/
theorem gain_le : gainLine r (upRate b l z) (downRate a r z) ≤ boost s p z := by
  have he : boost s p z = gainLine s (upRate p s z) (downRate p s z) := by
    rw [boost,gainLine,upRate,downRate, mul_assoc (1-alpha) s, mul_div_cancel₀ _ w.hs.1.ne']
  rw [he]
  have hv := mul_nonneg (sub_nonneg.mpr w.high) (sub_nonneg.mpr w.rates_le)
  have ha : 0 ≤ alpha+(1-alpha)*s := by unfold alpha; linarith [w.hs.1]
  have hb : 0 ≤ (1-alpha)*s := by unfold alpha; linarith [w.hs.1]
  unfold gainLine
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left w.up_le ha)
    (mul_le_mul_of_nonneg_left w.down_le hb))
  unfold alpha
  linarith

end Window
end Marton
