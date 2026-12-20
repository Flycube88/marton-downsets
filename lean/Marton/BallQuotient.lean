import Marton.CoordinateBasis

/-! §2 and Lemma 3.1: subgroup orders, exact low-rank images and the
finite covering threshold, without logarithms over the reals. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n r k : ℕ} {A B : Family n} {H : AddSubgroup (F2 n)}

/-- §2: every additive subgroup of the binary cube has order 2^k. -/
theorem order_power (H : AddSubgroup (F2 n)) :
    ∃ k ≤ n, Nat.card H = 2^k := by
  apply (Nat.dvd_prime_pow Nat.prime_two).mp
  rw [← quotient_card H]
  exact Nat.dvd_mul_left _ _

/-- §2: a useful dimension for additive subgroups, characterized by their exact order. -/
def dim (H : AddSubgroup (F2 n)) : ℕ := Nat.log 2 (Nat.card H)

/-- §2: dimension is bounded by the ambient dimension. -/
theorem dim_le (H : AddSubgroup (F2 n)) : dim H ≤ n := by
  obtain ⟨k,hk,he⟩ := order_power H
  rwa [dim, he, Nat.log_pow (by decide : 1 < 2)]

/-- §2: the exact order formula for the dimension. -/
theorem order_dim (H : AddSubgroup (F2 n)) : Nat.card H = 2^dim H := by
  obtain ⟨k,_,he⟩ := order_power H
  rw [dim,he,Nat.log_pow (by decide : 1 < 2)]

/-- §2: quotient of a subgroup of order 2^k. -/
theorem quotient_order (hH : Nat.card H = 2^k) : Nat.card (F2 n ⧸ H) = 2^(n-k) := by
  have he := quotient_card H
  have hk : k ≤ n := by
    have hi := dim_le H
    rwa [dim,hH,Nat.log_pow (by decide : 1 < 2)] at hi
  rw [hH] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := k) (by decide : 0 < 2))
  rw [he,← Nat.pow_add, Nat.sub_add_cancel hk]

/-- §2: inclusion increases the number of occupied classes in a fixed quotient. -/
theorem projCount_mono (hab : A ⊆ B) (H : AddSubgroup (F2 n)) :
    projCount A H ≤ projCount B H :=
  card_le_card (image_subset_image hab)

/-- §3: if a ball contains a coordinate block, every word in that block is allowed. -/
theorem cubeOn_subset_ball {J : Coords n} (hJ : J.card ≤ r) : cubeOn J ⊆ ball n r :=
  fun _ hx => mem_ball.mpr ((weight_le_of_mem_E (mem_cubeOn.mp hx)).trans hJ)

/-- Lemma 3.1: rank at most r implies surjectivity of the image of the ball. -/
theorem full_of_quotient_le (ha : ball n r ⊆ A)
    (hH : Nat.card (F2 n ⧸ H) ≤ 2^r) : FullImage A H := by
  obtain ⟨J,_,hf,hJ⟩ := coordinate_basis H
  rw [hJ, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hH
  exact hf.mono (fun _ hx => ha (cubeOn_subset_ball hH hx))

/-- Lemma 3.1, (3.1): the low-rank equality for each eligible subgroup. -/
theorem full_ball_count (ha : ball n r ⊆ A) (hH : Nat.card H = 2^k)
    (hr : n-k ≤ r) : projCount A H = 2^(n-k) := by
  have hu := quotient_order hH
  exact (full_iff_count.mp (full_of_quotient_le ha
    (hu.le.trans (Nat.pow_le_pow_right (by decide) hr)))).trans hu

/-- Lemma 3.1: a rank at least d gives at least 2^d images as long as d ≤ r.
Take d coordinates of a basis in the quotient. -/
theorem ball_images_lower {d : ℕ} (ha : ball n r ⊆ A) (hr : d ≤ r)
    (hH : 2^d ≤ Nat.card (F2 n ⧸ H)) : 2^d ≤ projCount A H := by
  obtain ⟨J,hi,_,he⟩ := coordinate_basis H
  rw [he, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hH
  obtain ⟨I,hI,hc⟩ := exists_subset_card_eq hH
  have hb : cubeOn I ⊆ A := fun _ hx => ha (cubeOn_subset_ball (hc.trans_le hr) hx)
  have hm : ∀ x ∈ cubeOn I, x ∈ E J :=
    fun _ hx => mem_E_iff_supp.mpr fun _ h => hI (mem_E_iff_supp.mp (mem_cubeOn.mp hx) h)
  have hh := projCount_mono hb H
  rwa [hi.count hm,card_cubeOn,hc] at hh

/-- Lemma 3.1: the exact finite covering threshold. An explicit k is useful for
the 65,552-dimensional example, without evaluating any real logarithms. -/
theorem cover_ball_budget (ha : ball n r ⊆ A) (hk : k ≤ n) (hr : n-k ≤ r)
    (hl : 2^k ≤ A.card) (hu : A.card < 2^(k+1)) :
    coverNumber A = 2^(n-k) := by
  let H := E (initial n k)
  have he : Nat.card H = 2^k := by unfold H; rw [card_E, card_initial hk]
  apply le_antisymm
  · exact (coverNumber_le (he.le.trans hl)).trans_eq (full_ball_count ha he hr)
  · obtain ⟨V,hV,hc⟩ := coverNumber_attained ((ball_nonempty n r).mono ha)
    obtain ⟨j,hj,hv⟩ := order_power V
    rw [← hc]
    have hj' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (hv.symm.le.trans_lt (hV.trans_lt hu))
    apply ball_images_lower ha hr
    rw [quotient_order hv]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Lemma 3.1: integer logarithm formulation using Nat.log base two. -/
theorem cover_ball_nat (ha : ball n r ⊆ A) (hr : n - Nat.log 2 A.card ≤ r) :
    coverNumber A = 2^(n - Nat.log 2 A.card) := by
  obtain ⟨hl,hu,hk⟩ := budget ((ball_nonempty n r).mono ha)
  exact cover_ball_budget ha hk hr hl hu

end Marton
