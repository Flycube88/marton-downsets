import Marton.TraceBudget
import Marton.BallShift

/-! Remark after Theorem 4.4: left shifts compare coordinate sections. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n k : ℕ} {A : Family n} {I J : Coords n} {i j : Fin n}

/-- Theorem 4.4, SMD remark: on E_J the transposition realizes precisely
a legal left shift or the identity. -/
theorem IsShiftMinimalDownset.swap_mem (hd : IsShiftMinimalDownset A)
    (hij : i < j) {x : F2 n} (hx : x ∈ A) (hi : x i = 0) :
    (fun a => x (Equiv.swap i j a)) ∈ A := by
  rcases bit_cases (x j) with hj|hj
  · have he : (fun a => x (Equiv.swap i j a)) = x := by
      funext a
      by_cases ha : a = i
      · simp [ha,hi,hj]
      by_cases hb : a = j
      · simp [hb,hi,hj]
      simp [Equiv.swap_apply_of_ne_of_ne ha hb]
    rwa [he]
  · have he : (fun a => x (Equiv.swap i j a)) = shiftBit x i j := by
      funext a
      by_cases ha : a = i
      · subst a; simp [hj,shiftBit]
      by_cases hb : a = j
      · subst a; simp [hi,shiftBit,clearBit,hij.ne']
      simp [Equiv.swap_apply_of_ne_of_ne ha hb,shiftBit,clearBit,ha,hb]
    rw [he]
    exact hd.2 x hx i j hij hi hj

/-- Theorem 4.4, SMD remark: the change of one coordinate is injective
on the entire original section. -/
theorem IsShiftMinimalDownset.swap_section (hd : IsShiftMinimalDownset A)
    (hij : i < j) (hi : i ∉ J) :
    (sectionOn A J).card ≤ (sectionOn A (insert i (J.erase j))).card := by
  refine card_le_card_of_injOn (fun x a => x (Equiv.swap i j a)) ?_ ?_
  · intro x hx
    obtain ⟨ha,he⟩ := mem_filter.mp hx
    have hz := (mem_E.mp he) _ hi
    refine mem_filter.mpr ⟨hd.swap_mem hij ha hz,?_⟩
    intro a h
    change x (Equiv.swap i j a) = 0
    by_cases h1 : a = j
    · simp [h1,hz]
    have h2 : a ≠ i := fun heq => h (heq ▸ mem_insert_self _ _)
    rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
    exact (mem_E.mp he) _ (fun hh => h (mem_insert_of_mem (mem_erase.mpr ⟨h1,hh⟩)))
  · intro x _ y _ he
    funext a
    simpa using congrFun he (Equiv.swap i j a)

/-- Theorem 4.4, SMD remark: replace all unmatched coordinates by earlier ones. -/
theorem IsShiftMinimalDownset.compare_sections (hd : IsShiftMinimalDownset A)
    (hc : I.card = J.card)
    (ho : ∀ i ∈ I, i ∉ J → ∀ j ∈ J, j ∉ I → i < j) :
    (sectionOn A J).card ≤ (sectionOn A I).card := by
  suffices main : ∀ d : ℕ, ∀ T : Coords n, (T \ I).card ≤ d → I.card = T.card →
      (∀ i ∈ I, i ∉ T → ∀ j ∈ T, j ∉ I → i < j) →
      (sectionOn A T).card ≤ (sectionOn A I).card from main _ J le_rfl hc ho
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro T ht he hs
    by_cases heq : I = T
    · rw [heq]
    obtain ⟨a,ha,hat⟩ := not_subset.mp (show ¬I ⊆ T from fun h =>
      heq (eq_of_subset_of_card_le h he.ge))
    obtain ⟨b,hb,hbi⟩ := not_subset.mp (show ¬T ⊆ I from fun h =>
      heq (eq_of_subset_of_card_le h he.le).symm)
    let S := insert a (T.erase b)
    have hm : (S \ I) ⊂ (T \ I) := by
      unfold S
      rw [insert_sdiff_of_mem _ ha]
      apply (ssubset_iff_of_subset (show T.erase b \ I ⊆ T \ I from fun x hx =>
        mem_sdiff.mpr ⟨erase_subset _ _ (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)).mpr
      exact ⟨b,mem_sdiff.mpr ⟨hb,hbi⟩,by simp⟩
    have hsc : I.card = S.card := by
      unfold S
      rw [card_insert_of_notMem (fun h => hat (erase_subset _ _ h)),card_erase_add_one hb,he]
    refine (hd.swap_section (hs a ha hat b hb hbi) hat).trans
      (ih _ ((card_lt_card hm).trans_le ht) S le_rfl hsc ?_)
    intro x hx hxs y hy hyi
    have hxt : x ∉ T := by
      intro h
      have hne : x ≠ b := fun e => hbi (e ▸ hx)
      exact hxs (mem_insert_of_mem (mem_erase.mpr ⟨hne,h⟩))
    rcases mem_insert.mp hy with heq'|hy
    · exact (hyi (heq' ▸ ha)).elim
    · exact hs x hx hxt y (erase_subset _ _ hy) hyi

/-- Theorem 4.4: the first k coordinates maximize the section. -/
theorem IsShiftMinimalDownset.initial_max (hd : IsShiftMinimalDownset A)
    (hc : J.card = k) : (sectionOn A J).card ≤ (sectionOn A (initial n k)).card := by
  have hk : k ≤ n := by simpa [hc] using J.card_le_univ
  apply hd.compare_sections ((card_initial hk).trans hc.symm)
  intro a ha _ b _ hb
  change a.val < b.val
  exact lt_of_lt_of_le (mem_initial.mp ha) (le_of_not_gt (fun h => hb (mem_initial.mpr h)))

/-- Theorem 4.4: the last n−k coordinates minimize the section. -/
theorem IsShiftMinimalDownset.final_min (hd : IsShiftMinimalDownset A) (hk : k ≤ n)
    (hc : J.card = n-k) :
    (sectionOn A (initial n k)ᶜ).card ≤ (sectionOn A J).card := by
  apply hd.compare_sections (by rw [card_compl,Fintype.card_fin,card_initial hk,hc])
  intro i _ hi j hj _
  have hh : i ∈ initial n k := by simpa using hi
  change i.val < j.val
  exact lt_of_lt_of_le (mem_initial.mp hh)
    (le_of_not_gt (fun h => (mem_compl.mp hj) (mem_initial.mpr h)))

end Marton
