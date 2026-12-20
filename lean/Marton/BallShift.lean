import Marton.Layers

/-! §3: the two-ball union is shift-minimal in the ambient coordinate order. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n m s r : ℕ} {x : F2 n} {i j : Fin n}

/-- (3.4): clearing a bit erases the corresponding element of the support. -/
theorem supp_clear (x : F2 n) (i : Fin n) : supp (clearBit x i) = (supp x).erase i := by
  ext k
  by_cases he : k = i
  · subst k; simp [clearBit]
  · simp [clearBit,he]

/-- (3.4): a left shift replaces the index in the support. -/
theorem supp_shift (x : F2 n) (i j : Fin n) :
    supp (shiftBit x i j) = insert i ((supp x).erase j) := by
  rw [← supp_clear]
  ext k
  by_cases he : k = i
  · subst k; simp [shiftBit]
  · simp [shiftBit, he]

/-- §3: deleting a bit cannot increase weight. -/
theorem weight_clear_le (x : F2 n) (i : Fin n) : weight (clearBit x i) ≤ weight x := by
  rw [← card_supp, supp_clear, ← card_supp x]
  exact card_erase_le

/-- §3: a legal shift preserves weight exactly. -/
theorem weight_shift (hi : x i = 0) (hj : x j = 1) : weight (shiftBit x i j) = weight x := by
  have h1 : j ∈ supp x := mem_supp.mpr (by simp [hj])
  have h2 : i ∉ (supp x).erase j := by simp [hi]
  rw [← card_supp, supp_shift, card_insert_of_notMem h2, card_erase_of_mem h1, ← card_supp x]
  have := card_pos.mpr (show (supp x).Nonempty from ⟨j,h1⟩)
  omega

/-- §3: a single Hamming ball is a shift-minimal downset. -/
theorem ball_smd (n r : ℕ) : IsShiftMinimalDownset (ball n r) := by
  constructor
  · intro x hx i _
    exact mem_ball.mpr ((weight_clear_le x i).trans (mem_ball.mp hx))
  · intro x hx i j _ hi hj
    exact mem_ball.mpr ((weight_shift hi hj).trans_le (mem_ball.mp hx))

/-- (3.4): the same property holds for a ball in an initial coordinate subspace. -/
theorem initial_ball_smd (n k r : ℕ) :
    IsShiftMinimalDownset (sectionOn (ball n r) (initial n k)) := by
  unfold sectionOn
  constructor
  · intro x hx i h1
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨(ball_smd n r).1 x hx i h1, mem_E_iff_supp.mpr ?_⟩
    rw [supp_clear]
    exact fun a ha => mem_E_iff_supp.mp he (erase_subset _ _ ha)
  · intro x hx i j hij hi hj
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨(ball_smd n r).2 x hx i j hij hi hj,mem_E_iff_supp.mpr ?_⟩
    have hh := mem_E_iff_supp.mp he
    have hj' := mem_initial.mp (hh (mem_supp.mpr (by simp [hj]) : j ∈ supp x))
    rw [supp_shift,insert_subset_iff]
    exact ⟨mem_initial.mpr (lt_trans hij hj'),fun a ha => hh (erase_subset _ _ ha)⟩

/-- (3.4): closure of the class of shift-minimal downsets under unions. -/
theorem IsShiftMinimalDownset.union {A B : Family n} (ha : IsShiftMinimalDownset A)
    (hb : IsShiftMinimalDownset B) : IsShiftMinimalDownset (A ∪ B) := by
  constructor
  · intro x hx i hi
    rcases mem_union.mp hx with h|h
    · exact mem_union_left _ (ha.1 x h i hi)
    · exact mem_union_right _ (hb.1 x h i hi)
  · intro x hx i j hij hi hj
    rcases mem_union.mp hx with h|h
    · exact mem_union_left _ (ha.2 x h i j hij hi hj)
    · exact mem_union_right _ (hb.2 x h i j hij hi hj)

/-- (3.4): shift-minimality for all choices of the parameters. -/
theorem twoBalls_smd (n m s r : ℕ) : IsShiftMinimalDownset (twoBalls n m s r) :=
  (initial_ball_smd (n+m) n s).union (ball_smd (n+m) r)

/-- (3.4): explicit inclusion of the full small ball. -/
theorem ball_subset_twoBalls (n m s r : ℕ) : ball (n+m) r ⊆ twoBalls n m s r :=
  fun _ hx => mem_union_right _ hx

/-- (3.4): nonemptiness, uniform in all parameters. -/
theorem twoBalls_nonempty (n m s r : ℕ) : (twoBalls n m s r).Nonempty :=
  (ball_nonempty _ _).mono (ball_subset_twoBalls n m s r)

/-- (3.4) and Example 3.3: exact count by subtracting the intersection,
written without truncated subtraction. -/
theorem twoBalls_card (n m : ℕ) (hrs : r ≤ s) :
    (twoBalls n m s r).card + volume n r = volume n s + volume (n+m) r := by
  let J := initial (n+m) n
  have hc : J.card = n := card_initial (by omega)
  have he : sectionOn (ball (n+m) s) J ∩ ball (n+m) r = sectionOn (ball (n+m) r) J := by
    ext y
    simp only [mem_inter,sectionOn,mem_filter,mem_ball]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hrs,h.2⟩,h.1⟩⟩
  have h := card_union_add_card_inter (sectionOn (ball (n+m) s) J) (ball (n+m) r)
  rw [he, card_section_ball, card_section_ball, hc, card_ball] at h
  exact h

end Marton
