import Marton.MiddleRadius
import Marton.SmallRadius
import Marton.BallSum

/-! Proposition 3.4. A uniform eventual bound of 1.929, hence a
strict upper limit below 1.93 for every sequence of single balls. -/
noncomputable section
open Filter
namespace Marton
variable {n r : ℕ}

/-- Proposition 3.4: formula for the logarithmic doubling constant of a ball. -/
theorem ball_log_doubling (n r : ℕ) :
    lg (doubling (ball n r)) = lg (volume n (2*r))-lg (volume n r) := by
  rw [lg_doubling (ball_nonempty _ _),sumset_ball,card_ball,card_ball]

/-- Proposition 3.4: split by radius. No limiting density or regularity of
the radii is assumed, and the upper quarter includes the middle layer. -/
theorem single_ball_finite (hn : 0 < n) (ho : 5120000*lg ((n:ℝ)+1) ≤ n)
    (hl : 4 ≤ lg (doubling (ball n r))) :
    lg (coverNumber (ball n r))/lg (doubling (ball n r)) ≤ 1929/1000 := by
  apply (div_le_iff₀ (by linarith : 0 < lg (doubling (ball n r)))).mpr
  rw [ball_log_doubling] at hl ⊢
  obtain ⟨ha,hb⟩ := cover_elementary (ball_nonempty n r)
  rw [card_ball] at ha hb
  rcases le_total n (4*r) with h|h
  · have hh := (log_volume_half (n := n) (r := 2*r) (by omega)).1
    linarith
  rcases le_total n (1024*r) with hs|hs
  · exact middle_ball_gain hn hs h ho
  by_cases hz : r = 0
  · subst r
    rw [mul_zero,sub_self] at hl
    norm_num at hl
  exact ha.trans (rare_ball_gain (by omega) hs)

/-- Proposition 3.4: the threshold is uniform over dimensions and radii. -/
theorem single_ball_uniform :
    ∃ M : ℝ, 1 < M ∧ ∀ n r : ℕ, M ≤ doubling (ball n r) →
      lg (coverNumber (ball n r))/lg (doubling (ball n r)) ≤ 1929/1000 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventual_overhead
  let d := N+4
  have hd : (4:ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by unfold d; omega)
  refine ⟨(2:ℝ)^(d:ℝ),Real.one_lt_rpow (by norm_num) (by linarith),?_⟩
  intro n r hk
  have hh : (d:ℝ) ≤ lg (doubling (ball n r)) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (doubling_pos (ball_nonempty n r))).mpr hk
  have he : lg (doubling (ball n r)) ≤ n := by
    rw [lg_doubling (ball_nonempty n r)]
    linarith [(lg_card_mem (sumset_nonempty (ball_nonempty n r))).2,
      (lg_card_mem (ball_nonempty n r)).1]
  have hn : N+4 ≤ n := Nat.cast_le.mp (hh.trans he)
  exact single_ball_finite (by omega) (hN _ (by omega)) (hd.trans hh)

/-- Proposition 3.4: the actual upper limit along any sequence of balls
with doubling tending to infinity is strictly less than 1.93. -/
theorem single_ball_limsup (dims radii : ℕ → ℕ)
    (hk : Tendsto (fun j => doubling (ball (dims j) (radii j))) atTop atTop) :
    limsup (fun j => lg (coverNumber (ball (dims j) (radii j))) /
      lg (doubling (ball (dims j) (radii j)))) atTop < 193/100 := by
  obtain ⟨M,_,hm⟩ := single_ball_uniform
  refine lt_of_le_of_lt (b := (1929:ℝ)/1000) ?_ (by norm_num)
  refine limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
    (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall ?_))) ?_
  · intro j
    exact div_nonneg (lg_nat_nonneg (coverNumber_pos (ball_nonempty _ _)))
      (Real.logb_nonneg (by norm_num) (one_le_doubling (ball_nonempty _ _)))
  · exact (hk.eventually_ge_atTop M).mono fun _ h => hm _ _ h

end Marton
