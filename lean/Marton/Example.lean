import Marton.BallQuotient
import Marton.BinomialBlocks

/-! Example 3.3: the actual finite family in dimension 65,552. -/
noncomputable section
open Finset
namespace Marton

/-- §3: symmetry of binomial volume, including both boundary layers. -/
theorem volume_complement {n r s : ℕ} (he : r+s+1=n) : volume n r + volume n s = 2^n := by
  have h := sum_range_add (Nat.choose n) (r+1) (s+1)
  rw [show r+1+(s+1)=n+1 by omega, Nat.sum_range_choose] at h
  rw [h,volume,volume]
  congr 1
  rw [← sum_range_reflect (Nat.choose n) (s+1)]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [show r+1+j=n-(s+1-1-j) by omega, Nat.choose_symm (by omega)]

/-- Example 3.3: connect the accelerated recurrence to (3.4) before
instantiating the high dimension. -/
theorem fast_two_card (n m s r : ℕ) (hrs : r ≤ s) (hs : s ≤ 65536) :
    (twoBalls n m s r).card = Bin.vol n s + Bin.vol (n+m) r - Bin.vol n r := by
  rw [Bin.vol_eq n s hs, Bin.vol_eq (n+m) r (hrs.trans hs), Bin.vol_eq n r (hrs.trans hs)]
  exact Nat.eq_sub_of_add_eq (twoBalls_card n m hrs)

/-- Example 3.3: similarly for the complementary volume and (3.5). -/
theorem fast_two_sum (n m s r c : ℕ) (hm : m ≤ r) (hrs : r ≤ s)
    (hk : s+r ≤ 65536) (hc : c ≤ 65536) (he : 2*s+c+1=n) :
    (sumset (twoBalls n m s r)).card = (2^n - Bin.vol n c) + Bin.tails n m s r m := by
  rw [Bin.vol_eq n c hc, Bin.tails_eq n m s r m (by omega) hk,
    ← Nat.eq_sub_of_add_eq (volume_complement he)]
  exact twoBalls_sum_card n m hm hrs

/-- Example 3.3: clear the two rational exponents on the level of integers. -/
theorem example_power {a f d : ℕ} (hd : d = 2^33) (hf : f^9 < 2^160 * a^9) :
    2^5*f^9 < d^5*a^9 := by
  rw [hd,← Nat.pow_mul]
  have hh := Nat.mul_lt_mul_of_pos_left hf (by decide : 0 < 2^5)
  rw [← Nat.mul_assoc,← Nat.pow_add] at hh
  exact hh

/-- Example 3.3: substitute both count equalities at once. -/
theorem compare_from_counts {n a f : ℕ} {A : Family n} (ha : A.card = a)
    (hf : (sumset A).card = f) (hc : coverNumber A = 2^33)
    (h : f^9 < 2^160*a^9) :
    2^5*(sumset A).card^9 < (coverNumber A)^5*A.card^9 := by
  rw [ha,hf]
  exact example_power hc h

set_option exponentiation.threshold 70000

/-- Example 3.3: the integer checker's size really is the size of the family. -/
theorem exact_card : (twoBalls 65536 16 32233 33).card = Bin.sizeA :=
  fast_two_card 65536 16 32233 33 (by decide) (by decide)

/-- Example 3.3: the integer checker's F is the actual sumset size. -/
theorem exact_sum_card : (sumset (twoBalls 65536 16 32233 33)).card = Bin.sizeF :=
  fast_two_sum 65536 16 32233 33 1069 (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Example 3.3: no subgroup of the allowed size saves any quotient class. -/
theorem exact_cover : coverNumber (twoBalls 65536 16 32233 33) = 2^33 :=
  cover_ball_budget (ball_subset_twoBalls 65536 16 32233 33)
    (by decide : 65519 ≤ 65536+16) (by decide)
    (Bin.check_example.1.le.trans_eq exact_card.symm) (exact_card.trans_lt Bin.check_example.2.1)

/-- Example 3.3: clear the rational exponent 9/5 by taking fifth powers. -/
theorem exact_comparison : 2^5 * (sumset (twoBalls 65536 16 32233 33)).card^9 <
    (coverNumber (twoBalls 65536 16 32233 33))^5 * (twoBalls 65536 16 32233 33).card^9 :=
  compare_from_counts exact_card exact_sum_card exact_cover Bin.check_example.2.2.2

/-- Example 3.3: exact finite counterexample to a uniform exponent of 9/5. -/
theorem example33 : Example33 := by
  unfold Example33
  dsimp only
  exact ⟨twoBalls_smd 65536 16 32233 33, twoBalls_nonempty 65536 16 32233 33,
    exact_cover, exact_comparison⟩

end Marton
