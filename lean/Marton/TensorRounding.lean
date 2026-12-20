import Marton.Tensor

/-! Theorem 2.1: round the contact multiplicities one copy at a time.
At every step take the larger contact if affordable and the smaller otherwise.
The total deficit is at most one ambient dimension, independently of j. -/
noncomputable section
namespace Marton
variable {n : ℕ} {A : Family n} {b : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {t u a : ℝ}

/-- (2.5)–(2.6): common recurrence for sections and negative projection counts. -/
structure PowerProfile (n : ℕ) (b : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : Prop where
  start : P 0 0 = 0
  step : ∀ j : ℕ, MaxConvolution ((j+1)*n) n (j*n) (P (j+1)) b (P j)

/-- (2.5): the recurrence for all section profiles. -/
theorem b_powers (ha : A.Nonempty) :
    PowerProfile n (bProfile A) (fun j => bProfile (tensor A j)) := by
  constructor
  · have h := b_bounds (tensor_nonempty ha 0) (Nat.zero_le _)
    rw [tensor_log,Nat.cast_zero,zero_mul (lg A.card)] at h
    exact le_antisymm h.2 h.1
  · intro j
    exact section_convolution (tensor_product A j) ha (tensor_nonempty ha j)

/-- (2.6): the recurrence for all negative projection profiles. -/
theorem q_powers (ha : A.Nonempty) :
    PowerProfile n (fun k => -qProfile A k) (fun j k => -qProfile (tensor A j) k) := by
  constructor
  · obtain ⟨hl,hu,_⟩ := q_bounds (tensor_nonempty ha 0) (Nat.zero_le _)
    rw [show (↑(0*n:ℕ):ℝ) = 0 by simp,Nat.cast_zero,sub_zero] at hu
    exact neg_eq_zero.mpr (le_antisymm hu hl)
  · intro j
    exact projection_convolution (tensor_product A j) ha (tensor_nonempty ha j)

/-- (2.2)–(2.3): propagate a supporting line through an arbitrary number of factors. -/
theorem PowerProfile.major (h : PowerProfile n b P) (hc : Contact n b t u a)
    (j k : ℕ) (hk : k ≤ j*n) : P j k ≤ j*u + a*k := by
  induction j generalizing k with
  | zero =>
    have he : k = 0 := by simpa using hk
    simp [he,h.start]
  | succ j ih =>
    obtain ⟨i,d,hi,hd,rfl,he⟩ := (h.step j).split k hk
    refine he.trans ?_
    push_cast
    linarith [ih d hd,hc.major i hi]

/-- (2.2)–(2.3): integral dimensions below budget are available within n
of the budget, with the supporting value attained at the chosen dimension. -/
theorem PowerProfile.round (h : PowerProfile n b P) (hc : Contact n b t u a) (j : ℕ) :
    ∃ k : ℕ, k ≤ j*n ∧ (k:ℝ) ≤ j*t ∧ (j:ℝ)*t-k ≤ n ∧ j*u+a*k ≤ P j k := by
  obtain ⟨l,r,hl,hr,hlt,htr,hel,her⟩ := hc.ends
  induction j with
  | zero => exact ⟨0,by simp [h.start]⟩
  | succ j ih =>
    obtain ⟨k,hk,hlk,huk,hpk⟩ := ih
    have hadd (i : ℕ) (hi : i ≤ n) (he : b i = u+a*i) :
        i+k ≤ (j+1)*n ∧ ((j+1:ℕ):ℝ)*u+a*(↑(i+k:ℕ):ℝ) ≤ P (j+1) (i+k) := by
      constructor
      · rw [Nat.succ_mul]; omega
      · push_cast
        linarith [(h.step j).join i k hi hk]
    rcases le_total ((r:ℝ)+k) (((j:ℝ)+1)*t) with he|he
    · obtain ⟨hd,hp⟩ := hadd r hr her
      refine ⟨r+k,hd,?_,?_,hp⟩ <;> push_cast <;> linarith
    · obtain ⟨hd,hp⟩ := hadd l hl hel
      refine ⟨l+k,hd,?_,?_,hp⟩ <;> push_cast
      · linarith
      · linarith [Nat.cast_nonneg (α := ℝ) l,(Nat.cast_le.mpr hr : (r:ℝ) ≤ n)]

end Marton
