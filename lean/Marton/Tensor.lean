import Marton.Convolution

/-! Theorem 2.1: identify the explicit flattened tensor with an iterated
product, including the empty product. -/
noncomputable section
open Finset
namespace Marton
variable {n j : ℕ} {A : Family n}

/-- §2: access one block of the original tensor indexing. -/
def blockWord (x : F2 (j*n)) (i : Fin j) : F2 n :=
  fun b => x (finProdFinEquiv (i,b))

/-- §2: the first block and the remaining blocks form an additive splitting. -/
def tensorSplit (n j : ℕ) : F2 ((j+1)*n) ≃+ F2 n × F2 (j*n) where
  toFun x := (blockWord x 0,fun k =>
    let t : Fin j × Fin n := finProdFinEquiv.symm k
    blockWord x t.1.succ t.2)
  invFun p k :=
    let t : Fin (j+1) × Fin n := finProdFinEquiv.symm k
    Fin.cases (motive := fun _ => F2 n) p.1 (blockWord p.2) t.1 t.2
  left_inv x := by
    funext k
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective k
    cases a using Fin.cases <;>
      simp only [blockWord,Equiv.symm_apply_apply,Fin.cases_zero,Fin.cases_succ]
  right_inv p := by
    apply Prod.ext
    · funext b
      simp [blockWord]
    · funext k
      obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective k
      simp [blockWord]
  map_add' _ _ := rfl

/-- §2: membership means membership of every block. -/
theorem mem_tensor {x : F2 (j*n)} : x ∈ tensor A j ↔ ∀ i : Fin j, blockWord x i ∈ A := by
  simp only [tensor,mem_filter,mem_univ,true_and]
  rfl

/-- §2: tensoring by one further factor. -/
theorem tensor_product (A : Family n) (j : ℕ) :
    IsProduct (tensorSplit n j) (tensor A (j+1)) A (tensor A j) := by
  intro x
  rw [mem_tensor,mem_tensor]
  have he (i : Fin j) :
      blockWord ((tensorSplit n j) x).2 i = blockWord x i.succ := by
    funext b
    change blockWord x (finProdFinEquiv.symm (finProdFinEquiv (i,b))).1.succ
      (finProdFinEquiv.symm (finProdFinEquiv (i,b))).2 = _
    rw [Equiv.symm_apply_apply]
  constructor
  · intro h
    exact ⟨h 0,fun i => (he i).symm ▸ h i.succ⟩
  · rintro ⟨hh,ht⟩ i
    cases i using Fin.cases with
    | zero => exact hh
    | succ i => rw [← he]; exact ht i

/-- §2: exact cardinality, including j=0. -/
theorem tensor_card (A : Family n) (j : ℕ) : (tensor A j).card = A.card^j := by
  induction j with
  | zero =>
    have he : tensor A 0 = univ := by ext; simp [mem_tensor]
    rw [he,card_univ,card_F2,Nat.zero_mul,pow_zero,pow_zero]
  | succ j ih =>
    rw [product_card _ (tensor_product A j),ih,pow_succ,mul_comm]

/-- §2: no tensor power of a nonempty family is empty. -/
theorem tensor_nonempty (ha : A.Nonempty) (j : ℕ) : (tensor A j).Nonempty := by
  rw [← card_pos,tensor_card]
  exact Nat.pow_pos ha.card_pos

/-- §2: the exact real budget is j times the original one. -/
theorem tensor_log (A : Family n) (j : ℕ) : lg (tensor A j).card = (j:ℝ)*lg A.card := by
  rw [tensor_card,Nat.cast_pow,lg,Real.logb_pow]

/-- §2: the integer budget is its floor. -/
theorem tensor_budget (A : Family n) (j : ℕ) :
    Nat.log 2 (tensor A j).card = ⌊(j:ℝ)*lg A.card⌋₊ := by
  rw [← tensor_log,floor_lg_card]

end Marton
