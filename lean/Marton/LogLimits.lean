import Marton.RelativeLimits

/-! Theorem 3.2: quantitative logarithmic deficits and slopes in m. -/
noncomputable section
open Filter
open scoped Topology
namespace Marton

/-- Theorem 3.2: codimension relative to the logarithmic size, D₀. -/
def exampleGap (m : ℕ) : ℝ := ((headSize m+m:ℕ):ℝ)-lg (exampleFamily m).card

/-- Theorem 3.2: nonemptiness for the whole sequence. -/
theorem example_nonempty (m : ℕ) : (exampleFamily m).Nonempty := twoBalls_nonempty _ _ _ _

/-- Theorem 3.2: shift minimality for the whole sequence. -/
theorem example_smd (m : ℕ) : IsShiftMinimalDownset (exampleFamily m) := twoBalls_smd _ _ _ _

/-- Theorem 3.2: D₀−2m tends to zero. -/
theorem gap_limit : Tendsto (fun m : ℕ => exampleGap m - 2*m) atTop (𝓝 0) := by
  have ht := (size_limit.logb (b := 2) one_ne_zero).neg
  rw [Real.logb_one,neg_zero] at ht
  refine ht.congr' (eventually_scale.mono ?_)
  intro m h
  obtain ⟨_,hr,hw,hn,_⟩ := h.sizes
  have ha : (0:ℝ) < (exampleFamily m).card := Nat.cast_pos.mpr (example_nonempty m).card_pos
  have hb : (0:ℝ) < baseVolume m := Nat.cast_pos.mpr (by unfold baseVolume; positivity)
  change -lg (((exampleFamily m).card:ℝ)/baseVolume m) = exampleGap m - 2*m
  have he : lg (baseVolume m) = (headSize m:ℝ)-m := by
    rw [baseVolume,lg_two_pow,Nat.cast_sub (by omega : m ≤ headSize m)]
  rw [exampleGap,Nat.cast_add,lg,Real.logb_div ha.ne' hb.ne']
  unfold lg at *
  linarith

/-- (3.3): the logarithmic doubling constant is m+1+o(1). -/
theorem log_doubling_limit :
    Tendsto (fun m : ℕ => lg (doubling (exampleFamily m)) - m) atTop (𝓝 1) := by
  have ht := doubling_limit.logb (b := 2) (by norm_num)
  rw [Real.logb_self_eq_one (by norm_num)] at ht
  refine ht.congr ?_
  intro m
  change lg (doubling (exampleFamily m) / 2^m) = lg (doubling (exampleFamily m)) - m
  rw [lg,Real.logb_div (doubling_pos (example_nonempty m)).ne' (by positivity),
    Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]

/-- §3: a convergent additive correction gives the stated normalized limit. -/
theorem normalized_slope {f : ℕ → ℝ} {a c : ℝ}
    (h : Tendsto (fun m : ℕ => f m-a*m) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => f m/m) atTop (𝓝 a) := by
  have he := (h.div_atTop tendsto_natCast_atTop_atTop).add_const a
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  change (f m-a*m)/m+a=f m/m
  field_simp
  ring

/-- (3.3): D₀/m tends to two. -/
theorem gap_slope : Tendsto (fun m : ℕ => exampleGap m / m) atTop (𝓝 2) :=
  normalized_slope gap_limit

/-- (3.3): L/m tends to one. -/
theorem log_doubling_slope :
    Tendsto (fun m : ℕ => lg (doubling (exampleFamily m)) / m) atTop (𝓝 1) :=
  normalized_slope (c := 1) (by simpa using log_doubling_limit)

/-- (3.3): the doubling constants tend to infinity. -/
theorem doubling_top : Tendsto (fun m : ℕ => doubling (exampleFamily m)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  filter_upwards [doubling_limit.eventually_const_lt (by norm_num : (1:ℝ)<2)] with m hm
  simpa using ((lt_div_iff₀ (by positivity : 0 < (2:ℝ)^m)).mp hm).le

end Marton
