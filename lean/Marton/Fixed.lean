import Marton.Expected

/-! §5. From the one-coordinate estimates (5.5)–(5.6) to Theorem 5.1. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ}

/-- Coefficient in (5.7) for a given fresh bit. -/
def unitPayment (s : ℝ) (b : Bool) := s + alpha * ((if b then 1 else 0) - s)

/-- Lemma 5.4: evaluating the payment at the current mask bit. -/
theorem reward_eq (s : Fin n → ℝ) (I : Coords n) (i : Fin n) :
    reward s i I = unitPayment (s i) (decide (i ∈ I)) := by
  simp [reward, mark, unitPayment]

/-- (5.6). Expected entropy paid to a selected coordinate before the cutoff
is imposed. -/
def paidEntropy (s : ℝ) (w u : ℝ) :=
  (1-s)*(unitPayment s false*h w) + s*(unitPayment s true*h u)

/-- The two local assertions needed from §5.1, separated from the global argument. -/
def LocalEstimates : Prop :=
  ∀ {n : ℕ} (p : Law (F2 n)),
    (∀ i, SlackBound (p.bitH i) (p.slack i)) ∧
    ∃ D : Split p.bitH, ∀ i, p.bitH i ^ 2 + p.slack i ≤
      p.avg (fun x => paidEntropy (p.bitH i) (D.val i false (p.minority i x))
        (D.val i true (p.minority i x)))

/-- Theorem 5.1: on the prefix ignore the mask, on the suffix use the local rule. -/
def Split.keepPrefix {s : Fin n → ℝ} (D : Split s) (k : ℕ) : Split s where
  val i b x := if i.val < k then x else D.val i b x
  mem i b x hx := by
    split
    · exact hx
    · exact D.mem i b x hx
  zero i b := by simp [D.zero]
  mix i x hx := by
    by_cases hi : i.val < k
    · simp only [if_pos hi]; ring
    · simp only [if_neg hi]; exact D.mix i x hx

/-- Theorem 5.1: deterministic conditional entropies on the prefix. -/
theorem keepPrefix_head (p : Law (F2 n)) (D : Split p.bitH) (b : ℕ)
    (I : Coords n) (i : Fin n) (hi : i.val < b) :
    (((D.keepPrefix b).toRule p).tilt I).bitH i = p.bitH i := by
  apply Rule.head_bitH
  intro j hj u y
  simp [Split.toRule, Split.keepPrefix, hj.trans_lt hi]

/-- Theorem 5.1: combine (5.7) with the forward conditional rule on the suffix. -/
theorem keepPrefix_tail (p : Law (F2 n)) (D : Split p.bitH) (b : ℕ)
    (A : Allocation p.bitH_mem b) (i : Fin n) (hi : b ≤ i.val) :
    (maskLaw p.bitH_mem).avg (fun I =>
      A.r I i * (((D.keepPrefix b).toRule p).tilt I).bitH i) =
    p.avg (fun x => paidEntropy (p.bitH i) (D.val i false (p.minority i x))
      (D.val i true (p.minority i x))) := by
  let R := (D.keepPrefix b).toRule p
  rw [A.tail i hi _ (R.tilt_bitH_dep i)]
  simp_rw [fun I => reward_eq p.bitH I i]
  rw [Split.payoff]
  simp only [Split.keepPrefix, if_neg (not_lt.mpr hi), paidEntropy]

/-- Theorem 5.1. Everything after the local inequalities in §5.1, including the
rounding loss and the endpoint cases of the dimension budget. -/
theorem fixed_projection_of_local (hl : LocalEstimates) : FixedProjection := by
  intro n A ha p hp
  obtain ⟨hslack,D,hpay⟩ := hl p
  obtain ⟨b,hb,hV,_,hB⟩ := exists_cut (s := p.bitH)
  obtain ⟨alloc⟩ := Allocation.exists_at p.bitH_mem b hb hV
  let R := (D.keepPrefix b).toRule p
  let e := fun I => (R.tilt I).bitH
  let k := ⌊p.ent⌋₊
  let t := p.ent - k
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (p.H_nonneg id)), by
      unfold t k; linarith [Nat.lt_floor_add_one p.ent]⟩
  have heq : ∑ i, p.bitH i = (k:ℝ)+t := by rw [p.sum_bitH]; unfold t; ring
  obtain ⟨J,hj,hmax⟩ := best_trace A p.budget_le
  refine ⟨J,hj,?_⟩
  have he (I : Coords n) (i : Fin n) : e I i ∈ Set.Icc (0:ℝ) 1 := (R.tilt I).bitH_mem i
  have htail (i : Fin n) (hi : b ≤ i.val) : p.bitH i ^ 2 + p.slack i ≤
      (maskLaw p.bitH_mem).avg (fun I => alloc.r I i * e I i) :=
    (hpay i).trans_eq (keepPrefix_tail p D b alloc i hi).symm
  have hC (I K : Coords n) (hK : K.card = k) : ∑ i ∈ K, e I i ≤ lg (traceOn A J).card :=
    ((R.tilt I).bitH_le_trace ha (R.tilt_supported hp I) K).trans (hmax K hK)
  have h := expected_rounding alloc hV hB ht p.budget_le heq p.slack hslack e he
    (keepPrefix_head p D b) htail hC
  linarith [p.entropy_need]

end Marton
