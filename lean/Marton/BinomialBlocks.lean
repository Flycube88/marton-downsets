import Marton.ExampleCheck
import Marton.TwoCounts

/-! §3: correctness proof for the executable integer computation in Example 3.3.
All products keep denominators, so the proof uses exact recurrence identities. -/
open Finset
namespace Marton.Bin

/-- Example 3.3: invariant of a block taking layer i to layer j. -/
structure Runs (n i j : ℕ) (u : Block) : Prop where
  pos : 0 < u.b
  ratio : n.choose j * u.b = n.choose i * u.a
  total : volume n j * u.b = volume n i * u.b + n.choose i * u.c

/-- Example 3.3: empty segment. -/
theorem runs_empty (n i : ℕ) : Runs n i i empty := by
  constructor <;> simp [empty]

/-- Example 3.3: a single transition, using the exact binomial recurrence. -/
theorem runs_one (n i : ℕ) : Runs n i (i+1) (one n i) := by
  refine ⟨Nat.succ_pos _,Nat.choose_succ_right_eq n i,?_⟩
  simp only [one, volume_succ, add_mul, Nat.choose_succ_right_eq]

/-- Example 3.3: concatenate consecutive blocks without intermediate division. -/
theorem Runs.join {n i j k : ℕ} {u v : Block} (hu : Runs n i j u) (hv : Runs n j k v) :
    Runs n i k (Bin.join u v) := by
  refine ⟨Nat.mul_pos hu.pos hv.pos,?_,?_⟩
  · change n.choose k * (u.b*v.b) = n.choose i * (u.a*v.a)
    calc
      _ = n.choose k * v.b * u.b := by ring
      _ = n.choose j * v.a * u.b := by rw [hv.ratio]
      _ = n.choose j * u.b * v.a := by ring
      _ = _ := by rw [hu.ratio]; ring
  · change volume n k * (u.b*v.b) =
      volume n i * (u.b*v.b) + n.choose i * (u.c*v.b+u.a*v.c)
    calc
      _ = volume n k * v.b * u.b := by ring
      _ = (volume n j * v.b + n.choose j * v.c)*u.b := by rw [hv.total]
      _ = volume n j * u.b * v.b + n.choose j * u.b * v.c := by ring
      _ = _ := by rw [hu.total, hu.ratio]; ring

/-- Example 3.3: the complete binary tree has exactly 2^t layers. -/
theorem full_correct (n t i : ℕ) : Runs n i (i+2^t) (full n t i) := by
  induction t generalizing i with
  | zero => simpa [full] using runs_one n i
  | succ t ih =>
    rw [full,show i+2^(t+1) = i+2^t+2^t by rw [pow_succ]; omega]
    exact (ih i).join (ih _)

/-- Example 3.3: stop at any admissible target radius. -/
theorem until_correct (n r t i : ℕ) (hl : i ≤ r) (hu : r ≤ i+2^t) :
    Runs n i r (untilLayer n r t i) := by
  induction t generalizing i with
  | zero =>
    rw [untilLayer]
    split
    · have he : r = i+1 := by norm_num at hu; omega
      rw [he]; exact runs_one n i
    · have he : r = i := by omega
      rw [he]; exact runs_empty n i
  | succ t ih =>
    rw [untilLayer]
    rw [pow_succ] at hu
    split
    · exact (full_correct n t i).join (ih _ (by omega) (by omega))
    · exact ih _ hl (by omega)

/-- Example 3.3: the quotient computed by vol is the exact volume. -/
theorem vol_eq (n r : ℕ) (hr : r ≤ 65536) : vol n r = volume n r := by
  have hc := until_correct n r 16 0 (Nat.zero_le _) (by norm_num; exact hr)
  have he := hc.total
  have h0 : volume n 0 = 1 := by simp [volume]
  rw [h0,Nat.choose_zero_right,one_mul,one_mul] at he
  exact Nat.div_eq_of_eq_mul_left hc.pos he.symm

/-- Example 3.3: the quotient computed by layer is the exact binomial coefficient. -/
theorem layer_eq (n r : ℕ) (hr : r ≤ 65536) : layer n r = n.choose r := by
  have hc := until_correct n r 16 0 (Nat.zero_le _) (by norm_num; exact hr)
  have he := hc.ratio
  rw [Nat.choose_zero_right,one_mul] at he
  exact Nat.div_eq_of_eq_mul_left hc.pos he.symm

/-- Example 3.3: identify the iterative tail sum with (3.5). -/
theorem tails_eq (n m s r k : ℕ) (hm : k ≤ 65536) (hr : s+r ≤ 65536) :
    tails n m s r k = ∑ j ∈ Icc 1 k, m.choose j * volume n (s+r-j) := by
  have h (k : ℕ) (hk : k ≤ 65536) :
      tails n m s r k = ∑ j ∈ range k, m.choose (j+1) * volume n (s+r-(j+1)) := by
    induction k with
    | zero => simp [tails]
    | succ k ih =>
      rw [tails, sum_range_succ, ih (by omega), layer_eq _ _ hk, vol_eq _ _ (by omega)]
  let f := fun j => m.choose j * volume n (s+r-j)
  have he := sum_range_succ' f k
  rw [sum_range_eq_add_Ico f (Nat.succ_pos _),
    show Ico 1 (k+1) = Icc 1 k from Ico_succ_right_eq_Icc _ _,add_comm (f 0)] at he
  exact (h k hm).trans (Nat.add_right_cancel he).symm

end Marton.Bin
