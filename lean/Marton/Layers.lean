import Marton.Support

/-! §3: exact layer and ball counts on arbitrary coordinate blocks. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n : ℕ} {x : F2 n} {J : Coords n} {r : ℕ}

/-- §3: all words supported in J, as a finite set of ambient words. -/
def cubeOn (J : Coords n) : Family n := univ.filter (· ∈ E J)

/-- §3: the finite set and subgroup have the same membership predicate. -/
@[simp] theorem mem_cubeOn : x ∈ cubeOn J ↔ x ∈ E J := by simp [cubeOn]

/-- §3: the supported cube has size 2^|J|. -/
theorem card_cubeOn (J : Coords n) : (cubeOn J).card = 2^J.card := by
  rw [← card_E, Nat.card_eq_fintype_card, ← card_univ]
  refine card_bij (fun x hx => (⟨x, mem_cubeOn.mp hx⟩ : E J)) (by simp) ?_ ?_
  · intro x hx y hy he
    exact congrArg Subtype.val he
  · rintro ⟨x,hx⟩ _
    exact ⟨x,mem_cubeOn.mpr hx,rfl⟩

/-- §3: membership in the closed Hamming ball. -/
@[simp] theorem mem_ball : x ∈ ball n r ↔ weight x ≤ r := by simp [ball]

/-- §3: the ball always contains the origin, also in dimension zero. -/
theorem ball_nonempty (n r : ℕ) : (ball n r).Nonempty := ⟨0,by simp⟩

/-- §3: layer count on a prescribed block, by a bijection with powersetCard. -/
theorem card_layer (J : Coords n) (j : ℕ) :
    ((cubeOn J).filter (fun x => weight x = j)).card = J.card.choose j := by
  rw [← card_powersetCard]
  apply card_bij (fun x _ => supp x)
  · intro x hx
    rw [mem_filter,mem_cubeOn,mem_E_iff_supp] at hx
    exact mem_powersetCard.mpr hx
  · intro x _ y _ he
    exact (suppEquiv n).injective he
  · intro S hS
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    exact ⟨word S,mem_filter.mpr ⟨mem_cubeOn.mpr
      (mem_E_iff_supp.mpr (by simpa only [supp_word] using hs)),by rw [weight_word,hc]⟩,
      supp_word _⟩

/-- (3.4)–(3.5): sum by weight on a coordinate block. -/
theorem sum_by_weight (J : Coords n) (f : ℕ → ℕ) :
    ∑ x ∈ cubeOn J, f (weight x) = ∑ j ∈ range (J.card+1), J.card.choose j * f j := by
  have hm : ∀ x ∈ cubeOn J, weight x ∈ range (J.card+1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_iff.mpr (weight_le_of_mem_E (mem_cubeOn.mp hx)))
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ _x ∈ (cubeOn J).filter (fun x => weight x = j), f j := by
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := by rw [sum_const,card_layer]; simp

/-- §3: count a ball cut out in a coordinate block, with no radius restriction. -/
theorem card_section_ball (J : Coords n) (r : ℕ) :
    (sectionOn (ball n r) J).card = volume J.card r := by
  have he : sectionOn (ball n r) J =
      (cubeOn J).filter (fun x => weight x ∈ range (r+1)) := by
    ext x
    simp [sectionOn, Nat.lt_succ_iff, and_comm]
  rw [he, ← sum_card_fiberwise_eq_card_filter, volume]
  exact sum_congr rfl (fun j _ => card_layer J j)

/-- §3: the full volume is the cardinality of the actual Hamming ball. -/
theorem card_ball (n r : ℕ) : (ball n r).card = volume n r := by
  have he : sectionOn (ball n r) univ = ball n r := by
    ext x
    simp [sectionOn]
  simpa only [he, card_univ, Fintype.card_fin] using
    (card_section_ball (n := n) univ r)

/-- §3: monotonicity of volume in the radius. -/
theorem volume_mono (n : ℕ) : Monotone (volume n) := by
  intro r s hrs
  rw [← card_ball, ← card_ball]
  exact card_le_card fun _ hx => mem_ball.mpr ((mem_ball.mp hx).trans hrs)

/-- §3: every volume is positive. -/
theorem volume_pos (n r : ℕ) : 0 < volume n r := by
  rw [← card_ball]
  exact (ball_nonempty n r).card_pos

/-- §3: all volumes are bounded by the ambient size. -/
theorem volume_le (n r : ℕ) : volume n r ≤ 2^n := by
  rw [← card_ball, ← card_F2 n]
  exact card_le_univ _

/-- §3: a full-radius ball is the entire cube. -/
@[simp] theorem volume_self (n : ℕ) : volume n n = 2^n := Nat.sum_range_choose n

/-- §3: passage to the next radius. -/
theorem volume_succ (n r : ℕ) : volume n (r+1) = volume n r + n.choose (r+1) :=
  sum_range_succ _ _

end Marton
