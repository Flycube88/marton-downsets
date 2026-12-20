import Marton.GainTests

/-! §5.3: soundness of the subdivision rule. Coverage is checked structurally,
independently of the heuristic used to select a cut or a step. -/
noncomputable section
namespace Marton.Cert

/-- §5.3: full real meaning of a covered box, both boundaries included.
The open condition on s is exactly the quantifier in (5.4). -/
def Holds (scalar : Bool) (a b l r : ℕ) : Prop :=
  ∀ p s : ℝ, point a ≤ p → p ≤ point b → point l ≤ s → s ≤ point r →
    s ∈ Set.Ioo (0:ℝ) 1 → if scalar then SmallAt p else BoostAt p s

/-- §5.3: soundness for one leaf of either kind. -/
theorem accept_sound {flag : Bool} {a b l r z : ℕ} (ht : accept flag a b l r z = true) :
    Holds flag a b l r := by
  rw [accept,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨ha,hb,hrt,hf⟩,ht⟩ := ht
  intro p s hg hd hl hr hs
  have hp : 0 < point a := div_pos (Nat.cast_pos.mpr ha) grid_real_pos
  have hh : point b ≤ 1/2 := (point_mono hb).trans_eq (by
    rw [point,half_grid]
    have := grid_real_pos
    field_simp)
  have g : Strip a b p := ⟨hp,hg,hd,hh,hf⟩
  cases flag <;> simp only [Bool.false_eq_true, if_false, if_true] at ht ⊢
  · exact g.boost_ok hs hl hr hrt (z := z) ht
  · exact g.small ht

/-- §5.3: adjacent strips cover their union, including their common endpoint. -/
theorem Holds.join_p {flag : Bool} {a b c l r : ℕ} (h1 : Holds flag a c l r)
    (h2 : Holds flag c b l r) : Holds flag a b l r := by
  intro p s ha hb hl hr hs
  rcases le_total p (point c) with he|he
  · exact h1 p s ha he hl hr hs
  · exact h2 p s he hb hl hr hs

/-- §5.3: adjacent frequency intervals cover their union. -/
theorem Holds.join_s {flag : Bool} {a b l r m : ℕ} (h1 : Holds flag a b l m)
    (h2 : Holds flag a b m r) : Holds flag a b l r := by
  intro p s ha hb hl hr hs
  rcases le_total s (point m) with he|he
  · exact h1 p s ha hb hl he hs
  · exact h2 p s ha hb he hr hs

/-- §5.3: structural induction on all checked leaves in a block. -/
theorem check_sound {flag : Bool} (t : Tree) {a b l r : ℕ}
    (ht : check flag t a b l r = true) : Holds flag a b l r := by
  induction t generalizing a b l r with
  | leaf z => exact accept_sound (z := z) ht
  | p x y ihx ihy =>
    rw [check,Bool.and_eq_true] at ht
    exact (ihx ht.1).join_p (ihy ht.2)
  | s x y ihx ihy =>
    rw [check,Bool.and_eq_true] at ht
    exact (ihx ht.1).join_s (ihy ht.2)

/-- §5.3: soundness of the assembly of certified blocks. -/
theorem Covered.sound {flag : Bool} {a b l r : ℕ} (c : Covered flag a b l r) :
    Holds flag a b l r := by
  induction c with
  | checked t ht => exact check_sound t ht
  | p _ _ ihx ihy => exact ihx.join_p ihy
  | s _ _ ihx ihy => exact ihx.join_s ihy

/-- §5.3: the integers in the assembled certificates encode exactly the
closed interval [2⁻³², 15/32] and the full selection interval. -/
theorem middle_sound {flag : Bool} (c : Covered flag (2^48) (15*T/32) 0 T)
    {p s : ℝ} (hp : 1/2^32 ≤ p) (hp' : p ≤ 15/32) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    if flag then SmallAt p else BoostAt p s := by
  have h1 : point (2^48) = 1/2^32 := by norm_num [point,T]
  have h2 : point (15*T/32) = 15/32 := by norm_num [point,T]
  have h3 : point 0 = 0 := by simp [point]
  have h4 : point T = 1 := div_self grid_real_pos.ne'
  exact c.sound p s (h1.trans_le hp) (hp'.trans_eq h2.symm) (h3.trans_le hs.1.le)
    (hs.2.le.trans_eq h4.symm) hs

end Marton.Cert
