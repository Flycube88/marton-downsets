import Marton.ProductBounds

/-! Theorem 2.1, equations (2.5) and (2.6). The minimum convolution
is written as the maximum convolution of the negatives. -/
noncomputable section
namespace Marton
variable {N n m : ℕ} {A : Family n} {B : Family m} {C : Family N}
variable {e : F2 N ≃+ F2 n × F2 m}

/-- §2: every split gives a lower bound and an optimal split exists. -/
structure MaxConvolution (N n m : ℕ) (c a b : ℕ → ℝ) : Prop where
  join : ∀ i j : ℕ, i ≤ n → j ≤ m → a i + b j ≤ c (i+j)
  split : ∀ k : ℕ, k ≤ N → ∃ i j : ℕ, i ≤ n ∧ j ≤ m ∧ i+j=k ∧ c k ≤ a i + b j

/-- §2: the inequalities indeed state an exact maximum. -/
theorem MaxConvolution.exact_value {c a b : ℕ → ℝ} (h : MaxConvolution N n m c a b)
    (k : ℕ) (hk : k ≤ N) :
    IsGreatest {v | ∃ i j : ℕ, i ≤ n ∧ j ≤ m ∧ i+j=k ∧ v=a i+b j} (c k) := by
  obtain ⟨i,j,hi,hj,rfl,he⟩ := h.split k hk
  refine ⟨⟨i,j,hi,hj,rfl,le_antisymm he (h.join i j hi hj)⟩,?_⟩
  rintro _ ⟨p,q,hp,hq,hk',rfl⟩
  exact hk' ▸ h.join p q hp hq

variable (hc : IsProduct e C A B) (ha : A.Nonempty) (hb : B.Nonempty)
include hc ha hb

/-- (2.5): the section profile of a product is the maximum convolution. -/
theorem section_convolution :
    MaxConvolution N n m (bProfile C) (bProfile A) (bProfile B) := by
  have hn := product_nonempty e hc ha hb
  constructor
  · intro i j hi hj
    obtain ⟨V,hv,he⟩ := b_attained A hi
    obtain ⟨W,hw,hf⟩ := b_attained B hj
    have hp : Nat.card (productDir e V W) = 2^(i+j) := by
      rw [productDir_order,hv,hw,pow_add]
    rw [← he,← hf,maxSectionLog_eq,maxSectionLog_eq,
      ← lg_nat_mul (maxFiber_pos ha V) (maxFiber_pos hb W)]
    exact le_trans (lg_mono_nat (Nat.mul_pos (maxFiber_pos ha V) (maxFiber_pos hb W))
      (product_section hc V W)) (le_b C hp)
  · intro k hk
    obtain ⟨H,hh,he⟩ := b_attained C hk
    refine ⟨_,_,dim_le (imageDir e H),dim_le (verticalDir e H),
      (split_dim e H).trans (dim_of_order hh),?_⟩
    have hl := lg_mono_nat (maxFiber_pos hn H) (split_maxFiber hc H)
    rw [lg_nat_mul (maxFiber_pos ha _) (maxFiber_pos hb _)] at hl
    rw [← he]
    exact hl.trans (add_le_add (le_b A (order_dim _)) (le_b B (order_dim _)))

/-- (2.6): the negative of the projection profile obeys the same recurrence. -/
theorem projection_convolution :
    MaxConvolution N n m (fun k => -qProfile C k) (fun k => -qProfile A k)
      (fun k => -qProfile B k) := by
  have hn := product_nonempty e hc ha hb
  constructor
  · intro i j hi hj
    obtain ⟨V,hv,he⟩ := q_attained A hi
    obtain ⟨W,hw,hf⟩ := q_attained B hj
    have hp : Nat.card (productDir e V W) = 2^(i+j) := by
      rw [productDir_order,hv,hw,pow_add]
    have hl := (q_le C hp).trans (lg_mono_nat (projCount_pos hn _) (product_projection hc V W))
    rw [lg_nat_mul (projCount_pos ha V) (projCount_pos hb W),he,hf] at hl
    linarith
  · intro k hk
    obtain ⟨H,hh,he⟩ := q_attained C hk
    refine ⟨_,_,dim_le (imageDir e H),dim_le (verticalDir e H),
      (split_dim e H).trans (dim_of_order hh),?_⟩
    have hl := lg_mono_nat (Nat.mul_pos (projCount_pos ha _) (projCount_pos hb _))
      (split_projection hc H)
    rw [lg_nat_mul (projCount_pos ha _) (projCount_pos hb _),he] at hl
    linarith [q_le A (order_dim (imageDir e H)), q_le B (order_dim (verticalDir e H))]

/-- (2.6): explicit minimum formulation without a sign convention. -/
theorem projection_minimum (k : ℕ) (hk : k ≤ N) :
    IsLeast {v | ∃ i j : ℕ, i ≤ n ∧ j ≤ m ∧ i+j=k ∧ v=qProfile A i+qProfile B j}
      (qProfile C k) := by
  have h := projection_convolution hc ha hb
  obtain ⟨i,j,hi,hj,rfl,he⟩ := h.split k hk
  refine ⟨⟨i,j,hi,hj,rfl,by linarith [h.join i j hi hj]⟩,?_⟩
  rintro _ ⟨p,q,hp,hq,hk',rfl⟩
  rw [← hk']
  linarith [h.join p q hp hq]

end Marton
