import Marton.LogCounts

/-! §2: finite extrema over all directions of a prescribed dimension.
The witnesses will be used in the product and envelope arguments. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {n k : ℕ} {A : Family n} {H : AddSubgroup (F2 n)}

/-- §2: the maximal affine section size m_A(H). -/
def maxFiber (A : Family n) (H : AddSubgroup (F2 n)) : ℕ :=
  univ.sup (fun x => (fiber A H x).card)

/-- §2: the defining condition on an affine fiber. -/
@[simp] theorem mem_fiber {x z : F2 n} : x ∈ fiber A H z ↔ x ∈ A ∧ x-z ∈ H := by
  simp [fiber]

/-- §2: every affine section is bounded by the maximum in its direction. -/
theorem fiber_le_max (A : Family n) (H : AddSubgroup (F2 n)) (z : F2 n) :
    (fiber A H z).card ≤ maxFiber A H :=
  le_sup (f := fun x => (fiber A H x).card) (mem_univ z)

/-- §2: the maximizing translate exists, including for the zero-dimensional cube. -/
theorem maxFiber_attained (A : Family n) (H : AddSubgroup (F2 n)) :
    ∃ z, maxFiber A H = (fiber A H z).card := by
  obtain ⟨z,_,he⟩ := exists_mem_eq_sup univ univ_nonempty (fun x => (fiber A H x).card)
  exact ⟨z,he⟩

/-- §2: m_A(H) is positive when A is nonempty. -/
theorem maxFiber_pos (ha : A.Nonempty) (H : AddSubgroup (F2 n)) : 0 < maxFiber A H := by
  obtain ⟨x,hx⟩ := ha
  exact lt_of_lt_of_le (card_pos.mpr ⟨x,mem_fiber.mpr ⟨hx,by simp⟩⟩) (fiber_le_max A H x)

/-- §2: logarithmic presentation of the largest fiber. -/
theorem maxSectionLog_eq (A : Family n) (H : AddSubgroup (F2 n)) :
    maxSectionLog A H = lg (maxFiber A H) := rfl

/-- §2: sections are bounded by the original family. -/
theorem maxFiber_le (A : Family n) (H : AddSubgroup (F2 n)) : maxFiber A H ≤ A.card := by
  obtain ⟨z,hz⟩ := maxFiber_attained A H
  rw [hz]
  exact card_le_card (filter_subset _ _)

/-- (2.1): point counting using the actual largest affine section. -/
theorem card_le_proj_mul_max (A : Family n) (H : AddSubgroup (F2 n)) :
    A.card ≤ projCount A H * maxFiber A H := by
  let q := QuotientAddGroup.mk' H
  let S := A.image q
  have hm : Set.MapsTo q (A : Set (F2 n)) (S : Set (F2 n ⧸ H)) :=
    fun _ hx => mem_image_of_mem _ hx
  rw [card_eq_sum_card_fiberwise hm]
  refine le_trans (b := ∑ _ ∈ S, maxFiber A H) ?_ (by rw [sum_const,smul_eq_mul]; rfl)
  apply sum_le_sum
  intro c hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  have he : A.filter (fun y => q y = q x) = fiber A H x := by
    ext y
    exact mem_filter.trans ((and_congr_right fun _ => quotient_eq).trans mem_fiber.symm)
  rw [he]
  exact fiber_le_max A H x

/-- (2.1): translations of a maximizing fiber into the sumset are disjoint. -/
theorem proj_mul_max_le_sum (A : Family n) (H : AddSubgroup (F2 n)) :
    projCount A H * maxFiber A H ≤ (sumset A).card := by
  obtain ⟨z,hz⟩ := maxFiber_attained A H
  rw [hz]
  exact translates_bound (filter_subset _ _) H z (fun _ hx => (mem_fiber.mp hx).2)

/-- §2: minimize a real function over the full collection of subgroups of order 2^k. -/
theorem min_direction (hk : k ≤ n) (f : AddSubgroup (F2 n) → ℝ) :
    ∃ H : AddSubgroup (F2 n), Nat.card H = 2^k ∧
      ∀ V : AddSubgroup (F2 n), Nat.card V = 2^k → f H ≤ f V := by
  letI : Finite (AddSubgroup (F2 n)) :=
    Finite.of_injective (fun H : AddSubgroup (F2 n) => (H : Set (F2 n))) SetLike.coe_injective
  letI := Fintype.ofFinite (AddSubgroup (F2 n))
  let S := (univ : Finset (AddSubgroup (F2 n))).filter (fun H : AddSubgroup (F2 n) => Nat.card H = 2^k)
  have hn : S.Nonempty := ⟨E (initial n k),mem_filter.mpr
    ⟨mem_univ _,by rw [card_E,card_initial hk]⟩⟩
  obtain ⟨H,hH,hm⟩ := exists_min_image S f hn
  exact ⟨H,(mem_filter.mp hH).2,fun V hV => hm V (mem_filter.mpr ⟨mem_univ _,hV⟩)⟩

/-- §2: the infimum in q_A(k) is a minimum over all subgroups of that size. -/
theorem qProfile_spec (A : Family n) (hk : k ≤ n) :
    IsLeast {v | ∃ H : AddSubgroup (F2 n), Nat.card H = 2^k ∧ lg (projCount A H) = v}
      (qProfile A k) := by
  obtain ⟨H,hH,hm⟩ := min_direction hk (fun H => lg (projCount A H))
  have he : IsLeast {v | ∃ V : AddSubgroup (F2 n),
      Nat.card V = 2^k ∧ lg (projCount A V) = v} (lg (projCount A H)) := by
    refine ⟨⟨H,hH,rfl⟩,?_⟩
    rintro _ ⟨V,hV,rfl⟩
    exact hm V hV
  rw [qProfile,he.csInf_eq]
  exact he

/-- §2: the supremum in b_A(k) is attained. -/
theorem bProfile_spec (A : Family n) (hk : k ≤ n) :
    IsGreatest {v | ∃ H : AddSubgroup (F2 n), Nat.card H = 2^k ∧ maxSectionLog A H = v}
      (bProfile A k) := by
  obtain ⟨H,hH,hm⟩ := min_direction hk (fun H => -maxSectionLog A H)
  have he : IsGreatest {v | ∃ V : AddSubgroup (F2 n),
      Nat.card V = 2^k ∧ maxSectionLog A V = v} (maxSectionLog A H) := by
    refine ⟨⟨H,hH,rfl⟩,?_⟩
    rintro _ ⟨V,hV,rfl⟩
    exact neg_le_neg_iff.mp (hm V hV)
  rw [bProfile,he.csSup_eq]
  exact he

/-- §2: a witness for the optimal projection count. -/
theorem q_attained (A : Family n) (hk : k ≤ n) :
    ∃ H : AddSubgroup (F2 n), Nat.card H = 2^k ∧ lg (projCount A H) = qProfile A k :=
  (qProfile_spec A hk).1

/-- §2: a witness for the optimal section. -/
theorem b_attained (A : Family n) (hk : k ≤ n) :
    ∃ H : AddSubgroup (F2 n), Nat.card H = 2^k ∧ maxSectionLog A H = bProfile A k :=
  (bProfile_spec A hk).1

/-- §2: dimension from an exact order. -/
theorem dim_of_order (hh : Nat.card H = 2^k) : dim H = k := by
  rw [dim,hh,Nat.log_pow (by decide : 1 < 2)]

/-- §2: evaluate the lower profile against any available direction. -/
theorem q_le (A : Family n) (hh : Nat.card H = 2^k) : qProfile A k ≤ lg (projCount A H) := by
  have hk := (dim_of_order hh).symm.trans_le (dim_le H)
  exact (qProfile_spec A hk).2 ⟨H,hh,rfl⟩

/-- §2: evaluate the upper profile against any available direction. -/
theorem le_b (A : Family n) (hh : Nat.card H = 2^k) : maxSectionLog A H ≤ bProfile A k := by
  have hk := (dim_of_order hh).symm.trans_le (dim_le H)
  exact (bProfile_spec A hk).2 ⟨H,hh,rfl⟩

end Marton
