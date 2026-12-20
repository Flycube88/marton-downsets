import Marton.Conditioning

/-! Theorem 4.2 and Theorem 5.1: finite chain rule and the deterministic projection bound. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ}

/-- §4: zero-extended history of length k. -/
def past (k : ℕ) := mask (initial n k)

/-- §4: the history is exactly the bits before index k (indices start at zero). -/
theorem past_eq {x y : F2 n} {k : ℕ} :
    past k x = past k y ↔ ∀ j : Fin n, j.val < k → x j = y j := by
  constructor
  · intro he i hi
    simpa [past, mask, initial, hi] using congrFun he i
  · intro he
    funext i
    by_cases hi : i.val < k
    · simp [past, mask, initial, hi, he i hi]
    · simp [past, mask, initial, hi]

/-- §4: adjoining one coordinate refines the partition by exactly that bit. -/
theorem past_succ {x y : F2 n} (i : Fin n) :
    past (i.val+1) x = past (i.val+1) y ↔ x i = y i ∧ past i.val x = past i.val y := by
  rw [past_eq, past_eq]
  constructor
  · exact fun h => ⟨h i (Nat.lt_succ_self _), fun j hj => h j (by omega)⟩
  · rintro ⟨h,h'⟩ j hj
    by_cases he : j = i
    · rwa [he]
    · exact h' j (by omega)

/-- §4: the empty history is constant. -/
@[simp] theorem past_zero (x : F2 n) : past 0 x = 0 := by
  funext i
  simp [past, mask, initial]

/-- §4: the full history is the word. -/
@[simp] theorem past_full (x : F2 n) : past n x = x := by
  funext i
  simp [past, mask, initial]

/-- §4 (4.3): addition and truncation commute. -/
theorem past_add (x y : F2 n) (k : ℕ) : past k (x+y) = past k x + past k y := by
  funext i
  simp only [past, mask, Pi.add_apply]
  split <;> simp

/-- §4: the history of a selected word is the selection of its history. -/
theorem past_mask (x : F2 n) (J : Coords n) (k : ℕ) :
    past k (mask J x) = mask J (past k x) := by
  funext i
  unfold past mask
  by_cases hj : i ∈ J <;> simp [hj]

namespace Law
variable {Ω α : Type} [Fintype Ω] [Fintype α]
variable (p : Law Ω)

/-- §4: a constant carries no information. -/
@[simp] theorem H_const (a : α) : p.H (fun _ => a) = 0 := by
  rw [H_eq_avg]
  simp [mass, p.total, lg]

/-- §4: one increment in the entropy chain. -/
theorem H_succ (X : Ω → F2 n) (i : Fin n) :
    p.H (fun x => past (i.val+1) (X x)) - p.H (fun x => past i.val (X x)) =
    p.condH (fun x => X x i) (fun x => past i.val (X x)) := by
  rw [condH]
  congr 1
  apply p.H_congr
  intro x y
  simpa only [Prod.mk.injEq] using (past_succ (x := X x) (y := X y) i)

/-- §4 (4.3): entropy chain rule from a telescoping sum. -/
theorem chain_rule (X : Ω → F2 n) :
    p.H X = ∑ i : Fin n, p.condH (fun x => X x i) (fun x => past i.val (X x)) := by
  let f (k : ℕ) := p.H (fun x => past k (X x))
  have ht := Fin.sum_univ_eq_sum_range (fun k => f (k+1)-f k) n
  rw [sum_range_sub] at ht
  simp only [f, past_full, past_zero, H_const, sub_zero] at ht
  simpa only [p.H_succ] using ht.symm

/-- §4, fixed coordinate order and original law. -/
theorem sum_bitH (q : Law (F2 n)) : ∑ i, q.bitH i = q.ent :=
  (q.chain_rule id).symm

/-- §4: coordinate entropy is an admissible Bernoulli parameter. -/
theorem bitH_mem (q : Law (F2 n)) (i : Fin n) : q.bitH i ∈ Set.Icc (0:ℝ) 1 :=
  q.condH_bit_mem (fun x => x i) (past i.val)

/-- §4: a deterministic bit has zero conditional entropy. -/
@[simp] theorem condH_const (b : Bit) (Y : Ω → α) :
    p.condH (fun _ => b) Y = 0 := by
  rw [condH, sub_eq_zero]
  exact p.H_congr (fun x y => by simp)

/-- §4 proof of (4.2), §5 after (5.10): projecting can only discard the
conditional contributions of the coordinates outside J. -/
theorem bitH_le_trace_entropy (q : Law (F2 n)) (J : Coords n) :
    ∑ i ∈ J, q.bitH i ≤ q.H (mask J) := by
  rw [q.chain_rule]
  have hu : ∑ i ∈ J, q.bitH i = ∑ i, if i ∈ J then q.bitH i else 0 := by
    rw [sum_ite_mem, univ_inter]
  rw [hu]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ J
  · rw [if_pos hi]
    have he : (fun x : F2 n => mask J x i) = fun x => x i := by
      funext x; simp [mask, hi]
    rw [he]
    exact q.condH_mono (fun x => x i) (fun x => past i.val (mask J x))
      (past i.val) (mask J) (fun x => past_mask x J i.val)
  · have he : (fun x : F2 n => mask J x i) = fun _ => 0 := by
      funext x; simp [mask, hi]
    rw [if_neg hi, he, condH_const]

/-- §4 and §5: any supported law gives a lower bound on the size of each trace. -/
theorem bitH_le_trace {A : Family n} (q : Law (F2 n)) (ha : A.Nonempty)
    (hs : q.SupportedOn A) (J : Coords n) :
    ∑ i ∈ J, q.bitH i ≤ lg (traceOn A J).card := by
  refine (q.bitH_le_trace_entropy J).trans (q.H_le_card _ _ (ha.image _) ?_)
  intro y hy
  apply sum_eq_zero
  intro x _
  split
  next he => exact hs x (fun hx => hy (mem_image.mpr ⟨x,hx,he⟩))
  next => rfl
end Law
end Marton
