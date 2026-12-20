import Marton.ReverseStep

/-! Lemma 5.4: pathwise dimension accounting for a reverse step. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ} {s : Fin n → ℝ}

/-- (5.9). Give z units to coordinate i and take them from the preceding
coordinates proportionally to their variances. -/
def redistribute (s : Fin n → ℝ) (i : Fin n) (r : Fin n → ℝ) (z : ℝ) (j : Fin n) :=
  r j + (if j = i then z else 0) -
    (if j ∈ initial n i.val then bv (s j) * (z / cumVar s i.val) else 0)

/-- (5.8): value of an earlier coordinate after the update. -/
theorem redistribute_before {i j : Fin n} (hj : j.val < i.val) (r : Fin n → ℝ) (z : ℝ) :
    redistribute s i r z j = r j - bv (s j)*(z / cumVar s i.val) := by
  have hn : j ≠ i := by intro he; subst j; omega
  simp [redistribute, hn, hj]

/-- (5.9): value of the coordinate being assigned. -/
theorem redistribute_here (s : Fin n → ℝ) (i : Fin n) (r : Fin n → ℝ) (z : ℝ) :
    redistribute s i r z i = r i + z := by
  simp [redistribute]

/-- (5.9): later coordinates keep their allocations. -/
theorem redistribute_after {i j : Fin n} (hj : i.val < j.val) (r : Fin n → ℝ) (z : ℝ) :
    redistribute s i r z j = r j := by
  have hn : j ≠ i := by intro he; subst j; omega
  simp [redistribute, hn, not_lt.mpr hj.le]

/-- (5.9): the dimension is exactly preserved on each path, without expectations. -/
theorem redistribute_total (i : Fin n) (r : Fin n → ℝ) (z : ℝ)
    (hv : 0 < cumVar s i.val) : ∑ j, redistribute s i r z j = ∑ j, r j := by
  simp only [redistribute, sum_sub_distrib, sum_add_distrib, Fintype.sum_ite_eq',
    sum_ite_mem, univ_inter, ← sum_mul]
  change (∑ j, r j) + z - cumVar s i.val * (z / cumVar s i.val) = _
  rw [mul_div_cancel₀ _ hv.ne', add_sub_cancel_right]

/-- §5.2: simultaneous invariant at reverse time k. The first k coordinates
remain a reserve of the form (5.8), the suffix satisfies the tested form of
(5.7), and the state is determined only by that suffix. -/
structure Allocation (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) (k : ℕ) where
  r : Coords n → Fin n → ℝ
  g : Coords n → ℝ
  dep : Depends (initial n k)ᶜ g
  bounded : ∀ I, |g I| ≤ 1
  centered : (maskLaw hs).avg g = 0
  second : (maskLaw hs).avg (fun I => g I ^ 2) ≤ 9/20 * (1 / cumVar s k - 1 / cumVar s n)
  mem : ∀ I i, r I i ∈ Set.Icc (0:ℝ) 1
  total : ∀ I, ∑ i, r I i = ∑ i, s i
  head : ∀ I i, i.val < k → r I i = s i + bv (s i) * g I
  tail : ∀ i : Fin n, k ≤ i.val → ∀ e : Coords n → ℝ, Depends (initial n (i.val+1)) e →
    (maskLaw hs).avg (fun I => r I i*e I) = (maskLaw hs).avg (fun I => reward s i I*e I)

namespace Allocation
variable {hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1}

/-- Lemma 5.4: start the reverse recursion with g_n = 0. -/
def start (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) : Allocation hs n where
  r _ := s
  g _ := 0
  dep _ _ _ := rfl
  bounded _ := by simp
  centered := Law.avg_const _ _
  second := by simp
  mem _ := hs
  total _ := rfl
  head _ i _ := by simp
  tail i hi := by omega

/-- Lemma 5.4: the moment condition available at each eligible stage. -/
theorem second_le {k : ℕ} (A : Allocation hs k) (hk : k = n ∨ 9/4 ≤ cumVar s k) :
    (maskLaw hs).avg (fun I => (A.g I)^2) ≤ 1/5 := by
  refine A.second.trans ?_
  rcases hk with rfl|hv
  · norm_num
  · have hw : 0 ≤ cumVar s n := by
      rw [← cumVar_zero s]; exact cumVar_mono hs (Nat.zero_le _)
    exact variance_ceiling hv hw

end Allocation
end Marton
