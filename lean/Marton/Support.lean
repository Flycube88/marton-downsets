import Marton.Rescale
import Marton.Counting

/-! §3: identify binary words with sets of positions. Coordinates remain
in the original ambient space, so sections and quotient maps are unchanged. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ} {x y : F2 n} {J S : Coords n}

/-- §3: support of a binary word in the paper's order. -/
def supp (x : F2 n) : Coords n := univ.filter (fun i => x i ≠ 0)

/-- §3: characteristic word of a set of positions. -/
def word (S : Coords n) : F2 n := fun i => if i ∈ S then 1 else 0

/-- §3: support membership records nonzero bits. -/
@[simp] theorem mem_supp {i : Fin n} : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

/-- §3: the support of a characteristic word is the original set. -/
@[simp] theorem supp_word (S : Coords n) : supp (word S) = S := by
  ext i
  simp [word]

/-- §3: a binary word is determined by its support. -/
@[simp] theorem word_supp (x : F2 n) : word (supp x) = x := by
  funext i
  rcases bit_cases (x i) with h|h <;> simp [word,h]

/-- §3: the two models of the binary cube are equivalent. -/
def suppEquiv (n : ℕ) : F2 n ≃ Coords n where
  toFun := supp
  invFun := word
  left_inv := word_supp
  right_inv := supp_word

/-- §3: the weight of a characteristic word. -/
@[simp] theorem weight_word (S : Coords n) : weight (word S) = S.card := by
  change (supp (word S)).card = _
  rw [supp_word]

/-- §3: weight is the cardinality of the support. -/
@[simp] theorem card_supp (x : F2 n) : (supp x).card = weight x := rfl

/-- §3: the zero word has empty support. -/
@[simp] theorem supp_zero : supp (0 : F2 n) = ∅ := by ext; simp

/-- §3: no positions are occupied by the zero word. -/
@[simp] theorem weight_zero : weight (0 : F2 n) = 0 := by rw [← card_supp, supp_zero,card_empty]

/-- §3: the zero layer consists only of the origin. -/
@[simp] theorem weight_eq_zero : weight x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have he : supp x = supp 0 := by rw [supp_zero, ← card_eq_zero,card_supp,hx]
    exact (suppEquiv n).injective he
  · rintro rfl; exact weight_zero

/-- §3: section membership is containment of supports. -/
theorem mem_E_iff_supp : x ∈ E J ↔ supp x ⊆ J := by
  rw [mem_E]
  constructor
  · intro h i hi
    exact by_contra fun hn => mem_supp.mp hi (h i hn)
  · intro h i hi
    by_contra hn
    exact hi (h (mem_supp.mpr hn))

/-- §3: the support of a padded projection is an intersection. -/
@[simp] theorem supp_mask (J : Coords n) (x : F2 n) : supp (mask J x) = supp x ∩ J := by
  ext i
  by_cases hi : i ∈ J <;> simp [mask,hi]

/-- §§3–4: support size is bounded by the size of the available coordinates. -/
theorem weight_le_of_mem_E (hx : x ∈ E J) : weight x ≤ J.card :=
  card_le_card (mem_E_iff_supp.mp hx)

/-- §3: weight in the whole cube. -/
theorem weight_le_dim (x : F2 n) : weight x ≤ n := by
  simpa using (card_le_univ (supp x))

/-- §3: weights add for a partition into two complementary blocks. -/
theorem weight_partition (x : F2 n) (J : Coords n) :
    weight (mask J x) + weight (mask Jᶜ x) = weight x := by
  simpa only [sdiff_eq_inter_compl, ← supp_mask, card_supp] using
    card_inter_add_card_sdiff (supp x) J

/-- §3: the two padded projections sum to the word. -/
theorem mask_sum (x : F2 n) (J : Coords n) : mask J x + mask Jᶜ x = x := by
  funext i
  by_cases hi : i ∈ J <;> simp [mask,hi]

/-- §3: the projection is additive. -/
theorem mask_add (J : Coords n) (x y : F2 n) : mask J (x+y) = mask J x + mask J y := by
  funext i
  by_cases hi : i ∈ J <;> simp [mask,hi]

/-- §3: projection onto the complementary coordinates vanishes. -/
theorem mask_other (hx : x ∈ E J) : mask Jᶜ x = 0 := by
  funext i
  by_cases hi : i ∈ J
  · simp [mask,hi]
  · simp [mask,hi,(mem_E.mp hx) i hi]

/-- §3: the tail label is zero exactly on the head subspace. -/
theorem mask_other_iff : mask Jᶜ x = 0 ↔ x ∈ E J := by
  refine ⟨fun h => ?_,mask_other⟩
  have he := mask_sum x J
  rw [h,add_zero] at he
  exact he ▸ mask_mem_E J x

/-- §3: padded projections recover words in disjoint coordinate blocks. -/
theorem mask_pair (hx : x ∈ E J) (hy : y ∈ E Jᶜ) :
    mask J (x+y) = x ∧ mask Jᶜ (x+y) = y := by
  have h0 := mask_other hy
  rw [compl_compl] at h0
  rw [mask_add,mask_add,mask_eq_self hx,mask_eq_self hy,h0,mask_other hx,add_zero,zero_add]
  exact ⟨rfl,rfl⟩

/-- §3: weights are additive across disjoint coordinate blocks. -/
theorem weight_pair (hx : x ∈ E J) (hy : y ∈ E Jᶜ) : weight (x+y) = weight x + weight y := by
  rw [← weight_partition (x+y) J, (mask_pair hx hy).1, (mask_pair hx hy).2]

/-- §3: support of a sum is contained in the union. -/
theorem weight_add_le (x y : F2 n) : weight (x+y) ≤ weight x + weight y := by
  refine le_trans (b := (supp x ∪ supp y).card) (card_le_card ?_) (card_union_le _ _)
  intro i hi
  by_contra hn
  simp only [mem_union,mem_supp,not_or,not_not] at hn
  exact mem_supp.mp hi (by simp [hn.1,hn.2])

/-- §3: size of an initial block. -/
theorem card_initial {k : ℕ} (hk : k ≤ n) : (initial n k).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    change (initial n (i.val+1)).card = i.val+1
    rw [initial_succ i,card_insert_of_notMem (notMem_initial i),ih (by omega)]

end Marton
