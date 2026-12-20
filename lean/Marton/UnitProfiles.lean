import Marton.Representatives

/-! §2: monotonicity, unit changes and the exact dimension budget. -/
noncomputable section
namespace Marton
variable {n k : ℕ} {A : Family n} {b : ℕ → ℝ}

/-- §2: a nondecreasing profile whose slopes are at most one. -/
def UnitProfile (n : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n → b i ≤ b j ∧ b j - b i ≤ (j : ℝ)-i

/-- §2: unit differences suffice on a finite integer interval. -/
theorem unit_of_succ (h : ∀ i < n, b i ≤ b (i+1) ∧ b (i+1) ≤ b i+1) :
    UnitProfile n b := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    intro hj
    obtain ⟨ha,hb⟩ := ih (by omega)
    obtain ⟨hc,hd⟩ := h j hj
    refine ⟨ha.trans hc,?_⟩
    push_cast
    linarith

/-- §2: a factor of two costs at most one bit. -/
theorem lg_le_plus_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b*2) :
    lg a ≤ lg b + 1 := by
  have ht := lg_mono_nat ha h
  have he : lg (↑(2:ℕ)) = 1 := by simp [lg]
  rwa [lg_nat_mul hb (by decide),he] at ht

/-- §2: extension and subdivision for the maximal affine section. -/
theorem b_unit (ha : A.Nonempty) : UnitProfile n (bProfile A) := by
  apply unit_of_succ
  intro i hi
  constructor
  · obtain ⟨H,hh,he⟩ := b_attained A hi.le
    obtain ⟨K,hk,v,hv⟩ := extend_direction hh hi
    rw [← he]
    exact le_trans (lg_mono_nat (maxFiber_pos ha H) (maxFiber_mono A hv.le)) (le_b A hk)
  · obtain ⟨K,hk,he⟩ := b_attained A (show i+1 ≤ n from hi)
    obtain ⟨H,hh,v,hv⟩ := cut_direction hk
    rw [← he]
    exact le_trans (lg_le_plus_one (maxFiber_pos ha K) (maxFiber_pos ha H)
      (hv.section_bound A)) (add_le_add_right (le_b A hh) _)

/-- §2: the negative projection profile has the same slope constraint. -/
theorem neg_q_unit (ha : A.Nonempty) : UnitProfile n (fun k => -qProfile A k) := by
  apply unit_of_succ
  intro i hi
  constructor
  · obtain ⟨H,hh,he⟩ := q_attained A hi.le
    obtain ⟨K,hk,v,hv⟩ := extend_direction hh hi
    exact neg_le_neg ((q_le A hk).trans
      ((lg_mono_nat (projCount_pos ha K) (projCount_anti A hv.le)).trans_eq he))
  · obtain ⟨K,hk,he⟩ := q_attained A (show i+1 ≤ n from hi)
    obtain ⟨H,hh,v,hv⟩ := cut_direction hk
    have ht := (q_le A hh).trans (lg_le_plus_one (projCount_pos ha H) (projCount_pos ha K)
      (hv.projection A))
    linarith

/-- §2: the optimal covering number always occurs at the largest feasible dimension. -/
theorem cover_profile (ha : A.Nonempty) : lg (coverNumber A) = qProfile A (Nat.log 2 A.card) := by
  obtain ⟨hl,_,hn⟩ := budget ha
  apply le_antisymm
  · obtain ⟨H,hh,he⟩ := q_attained A hn
    exact (lg_mono_nat (coverNumber_pos ha) (coverNumber_le (hh.le.trans hl))).trans_eq he
  · obtain ⟨H,hh,he⟩ := coverNumber_attained ha
    have hi : dim H ≤ Nat.log 2 A.card := Nat.log_mono_right hh
    rw [← he]
    exact (neg_le_neg_iff.mp (neg_q_unit ha _ _ hi hn).1).trans (q_le A (order_dim H))

end Marton
