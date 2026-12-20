import Marton.CoreVolume
import Marton.TwoCounts
import Marton.BallRate

/-! Theorem 3.2: cardinality bounds and the exact finite covering number
for every sufficiently large member of the specified sequence. -/
noncomputable section
open Finset
open scoped Classical
namespace Marton
variable {m : ℕ}

/-- Theorem 3.2, (3.4): the head section is exactly the large ball. -/
theorem LargeScale.head_section (h : LargeScale m) :
    (sectionOn (exampleFamily m) (initial (headSize m+m) (headSize m))).card = coreVolume m := by
  let n := headSize m
  let J := initial (n+m) n
  have hr := h.radii.2.trans h.location.2.1
  have he : sectionOn (exampleFamily m) J = sectionOn (ball (n+m) (largeRadius m)) J := by
    ext x
    constructor
    · intro hx
      obtain ⟨ha,hj⟩ := mem_filter.mp hx
      rcases mem_union.mp ha with hx|hx
      · exact hx
      · exact mem_filter.mpr ⟨mem_ball.mpr ((mem_ball.mp hx).trans hr),hj⟩
    · intro hx
      exact mem_filter.mpr ⟨mem_union_left _ hx,(mem_filter.mp hx).2⟩
  change (sectionOn (exampleFamily m) J).card = _
  rw [he,card_section_ball,show J.card=n from card_initial (by omega)]
  rfl

/-- Theorem 3.2: the small ball contribution is strictly below the
reserved margin of 1/m of the target. -/
theorem LargeScale.small (h : LargeScale m) :
    m * volume (headSize m+m) (smallRadius m) < baseVolume m := by
  obtain ⟨hm,hr,hw,hn,_⟩ := h.sizes
  let n := headSize m
  have hnm : 1024*window m ≤ n := hn
  have he := small_volume (n := n+m) (r := smallRadius m) (b := 3*m)
    (by omega) (by omega) (by omega)
  calc
    _ ≤ m * 2^(n+m-3*m) := Nat.mul_le_mul_left _ he
    _ < 2^m * 2^(n+m-3*m) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = baseVolume m := by rw [← pow_add,show m+(n+m-3*m)=n-m by omega]; rfl

/-- Theorem 3.2: the complete family lies in the correct dyadic interval
with an explicit relative error at most 3/m. -/
theorem LargeScale.size (h : LargeScale m) :
    m*baseVolume m ≤ m*(exampleFamily m).card + 3*baseVolume m ∧
    (exampleFamily m).card < baseVolume m := by
  constructor
  · have hl : coreVolume m ≤ (exampleFamily m).card := by
      rw [← h.head_section]
      exact card_le_card (filter_subset _ _)
    exact h.core.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)
  · have he := twoBalls_card (headSize m) m (h.radii.2.trans h.location.2.1)
    change (exampleFamily m).card + _ = coreVolume m + _ at he
    have hle : (exampleFamily m).card ≤ coreVolume m + volume (headSize m+m) (smallRadius m) :=
      by omega
    have hu := Nat.mul_le_mul_left m hle
    rw [mul_add] at hu
    have hh : m*coreVolume m ≤ (m-1)*baseVolume m := h.threshold.lower
    have hm := h.1
    have hb : (m-1)*baseVolume m + baseVolume m = m*baseVolume m := by
      rw [← Nat.succ_mul,show (m-1).succ=m by omega]
    have hs := h.small
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    omega

/-- Theorem 3.2: exact integer budget before taking a logarithm. -/
theorem LargeScale.dyadic (h : LargeScale m) :
    2^(headSize m-m-1) < (exampleFamily m).card ∧
    (exampleFamily m).card < 2^(headSize m-m) := by
  refine ⟨?_,h.size.2⟩
  obtain ⟨hm,hr,hw,hn,_⟩ := h.sizes
  have he := reduce_multiplier h.logs.1 h.size.1
  have hb : baseVolume m = 2^(headSize m-m-1)*2 := by
    rw [baseVolume,← pow_succ,show headSize m-m-1+1=headSize m-m by omega]
  have hp : 0 < baseVolume m := by unfold baseVolume; positivity
  omega

/-- Theorem 3.2: the finite covering formula holds eventually with the
exact exponent 2m+1, including the unit from the floor. -/
theorem LargeScale.cover (h : LargeScale m) : coverNumber (exampleFamily m) = 2^(2*m+1) := by
  obtain ⟨hm,hr,hw,hn,_⟩ := h.sizes
  let k := headSize m-m-1
  have h1 : k+1 = headSize m-m := by unfold k; omega
  have h2 : headSize m+m-k = 2*m+1 := by unfold k; omega
  obtain ⟨hl,hu⟩ := h.dyadic
  have hs : ball (headSize m+m) (smallRadius m) ⊆ exampleFamily m := ball_subset_twoBalls _ _ _ _
  exact (cover_ball_budget (k := k) hs (by unfold k; omega) (h2.le.trans h.radii.1)
    hl.le (by rwa [h1])).trans (congrArg (fun a : ℕ => 2^a) h2)

end Marton
