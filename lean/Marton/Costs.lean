import Marton.Contact
import Marton.BallRate

/-! Theorem 2.1: supporting-line duality and the finite-dimensional identities. -/
noncomputable section
open Finset
namespace Marton
variable {n k : ℕ} {A : Family n} {u a : ℝ}

/-- §2: a cost indexed by the possible dimensions has a minimizer. -/
theorem cost_minimum (n : ℕ) (f : ℕ → ℝ) :
    IsLeast {v | ∃ k : ℕ, k ≤ n ∧ v = f k} (sInf {v | ∃ k : ℕ, k ≤ n ∧ v = f k}) := by
  obtain ⟨j,hj,hb⟩ := exists_min_image (range (n+1)) f
    ⟨n,mem_range.mpr (by omega)⟩
  have he : IsLeast {v | ∃ k : ℕ, k ≤ n ∧ v = f k} (f j) := by
    refine ⟨⟨j,Nat.le_of_lt_succ (mem_range.mp hj),rfl⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact hb k (mem_range.mpr (by omega))
  rw [he.csInf_eq]
  exact he

/-- (2.2): the minimum defining P. -/
theorem peak_minimum (A : Family n) :
    IsLeast {v | ∃ k : ℕ, k ≤ n ∧ v = max (lg A.card) (k : ℝ) - bProfile A k} (peakCost A) :=
  cost_minimum n _

/-- (2.2): the minimum defining F. -/
theorem slope_minimum (A : Family n) (a : ℝ) :
    IsLeast {v | ∃ k : ℕ, k ≤ n ∧ v = (1-a)*lg A.card + a*k - bProfile A k}
      (slopeCost A a) := cost_minimum n _

/-- §2: every feasible dimension gives an upper bound on P. -/
theorem peak_le (A : Family n) (hk : k ≤ n) :
    peakCost A ≤ max (lg A.card) (k : ℝ) - bProfile A k :=
  (peak_minimum A).2 ⟨k,hk,rfl⟩

/-- §2: every feasible dimension gives an upper bound on F. -/
theorem slope_le (A : Family n) (a : ℝ) (hk : k ≤ n) :
    slopeCost A a ≤ (1-a)*lg A.card + a*k - bProfile A k :=
  (slope_minimum A a).2 ⟨k,hk,rfl⟩

/-- (2.2): all slopes give an upper bound and a supporting slope attains it. -/
theorem Contact.dense (h : Contact n (bProfile A) (lg A.card) u a) :
    denseCost A = lg A.card - (u+a*lg A.card) := by
  have hu (c : ℝ) : slopeCost A c ≤ lg A.card - (u+a*lg A.card) := by
    have he := h.compare (w := (1-c)*lg A.card - slopeCost A c) (c := c)
      (fun k hk => by linarith [slope_le A c hk])
    linarith
  have hs : slopeCost A a = lg A.card - (u+a*lg A.card) := by
    obtain ⟨j,hj,he⟩ := (slope_minimum A a).1
    exact le_antisymm (hu a) (by linarith [h.major j hj])
  apply IsGreatest.csSup_eq
  refine ⟨⟨a,h.slope,hs⟩,?_⟩
  rintro _ ⟨c,_,rfl⟩
  exact hu c

/-- (2.2): D=t−g(t) with an actual maximizing slope. -/
theorem dense_eq (ha : A.Nonempty) :
    denseCost A = lg A.card - concMajorant n (bProfile A) (lg A.card) := by
  obtain ⟨u,a,h⟩ := (b_unit ha).contact (lg_card_mem ha)
  rw [h.conc,h.dense]

/-- (2.3): evaluation of the convex envelope by its supporting line. -/
theorem Contact.rate (h : Contact n (fun k => -qProfile A k) (lg A.card) u a) :
    tensorRate A = -(u+a*lg A.card) := h.conv

/-- (2.3): transfer both inequalities of (2.1) to the two envelopes. -/
theorem dense_rate_bounds (ha : A.Nonempty) :
    denseCost A ≤ tensorRate A ∧ tensorRate A ≤ lg (doubling A) + denseCost A := by
  obtain ⟨u,a,h⟩ := (b_unit ha).contact (lg_card_mem ha)
  obtain ⟨v,c,hq⟩ := (neg_q_unit ha).contact (lg_card_mem ha)
  rw [h.dense]
  constructor
  · have hm (k : ℕ) (hk : k ≤ n) : (lg A.card-u)+ -a*k ≤ qProfile A k := by
      linarith [(profile_sandwich ha hk).1,h.major k hk]
    linarith [le_rate ha hm]
  · rw [hq.rate]
    have hm (k : ℕ) (hk : k ≤ n) :
        bProfile A k ≤ (lg (doubling A)+lg A.card+v)+c*k := by
      have he : -qProfile A k ≤ v+c*k := hq.major k hk
      linarith [(profile_sandwich ha hk).2]
    linarith [h.compare hm]

/-- (2.4): exact accounting for the single-copy slack. -/
theorem cover_slack (ha : A.Nonempty) :
    let t := lg A.card
    let L := lg (doubling A)
    let k := Nat.log 2 A.card
    lg (coverNumber A) = L + denseCost A + concMajorant n (bProfile A) t -
      bProfile A k - (t+L-bProfile A k-qProfile A k) := by
  dsimp only
  rw [cover_profile ha,dense_eq ha]
  ring

end Marton
