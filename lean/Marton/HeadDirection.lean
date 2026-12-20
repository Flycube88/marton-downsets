import Marton.DirectionCosts
import Marton.TwoBallRates

/-! Paragraph following Example 3.3: the two losses of the head direction. -/
noncomputable section
open Filter
open scoped Topology
namespace Marton

/-- §3: the distinguished direction in the sequence. -/
def headDirection (m : ℕ) := E (initial (headSize m+m) (headSize m))

/-- §3: exact dimension of the head direction. -/
theorem dim_headDirection (m : ℕ) : dim (headDirection m) = headSize m := by
  apply dim_of_order
  rw [headDirection,card_E,card_initial (by omega : headSize m ≤ headSize m+m)]

/-- §3: exact maximal section on the head block. -/
theorem LargeScale.head_log {m : ℕ} (h : LargeScale m) :
    maxSectionLog (exampleFamily m) (headDirection m) = lg (coreVolume m) := by
  rw [maxSectionLog_eq,headDirection,(example_smd m).1.maxFiber_eq,h.head_section]

/-- §3: log of the head volume is n−m+o(1). -/
theorem log_core_limit : Tendsto (fun m : ℕ =>
    lg (coreVolume m) - ((headSize m:ℝ)-m)) atTop (𝓝 0) := by
  have ht := core_limit.logb (b := 2) one_ne_zero
  rw [Real.logb_one] at ht
  refine ht.congr' (eventually_scale.mono ?_)
  intro m h
  obtain ⟨_,hr,hw,hn,_⟩ := h.sizes
  have hc : (0:ℝ) < coreVolume m := Nat.cast_pos.mpr (volume_pos _ _)
  have hb : (0:ℝ) < baseVolume m := Nat.cast_pos.mpr (by unfold baseVolume; positivity)
  change lg ((coreVolume m:ℝ)/baseVolume m) = lg (coreVolume m) - ((headSize m:ℝ)-m)
  rw [lg,Real.logb_div hc.ne' hb.ne']
  have he : lg (baseVolume m) = (headSize m:ℝ)-m := by
    rw [baseVolume,lg_two_pow,Nat.cast_sub (by omega : m ≤ headSize m)]
  exact congrArg (fun x => lg (coreVolume m)-x) he

/-- §3: r₋ for the head block tends to zero. -/
theorem head_minus_limit : Tendsto (fun m : ℕ => rMinus (exampleFamily m) (headDirection m))
    atTop (𝓝 0) := by
  have ht := gap_limit.neg.sub log_core_limit
  rw [neg_zero,sub_zero] at ht
  refine ht.congr' (eventually_scale.mono ?_)
  intro m h
  change -(exampleGap m-2*m) - (lg (coreVolume m) - ((headSize m:ℝ)-m)) =
    rMinus (exampleFamily m) (headDirection m)
  rw [rMinus,h.head_log,exampleGap,Nat.cast_add]
  ring

/-- §3: r₊ for the head block differs from m by a vanishing amount. -/
theorem head_plus_limit : Tendsto (fun m : ℕ =>
    rPlus (exampleFamily m) (headDirection m) - m) atTop (𝓝 0) := by
  have ht := log_core_limit.neg
  rw [neg_zero] at ht
  refine ht.congr' (eventually_scale.mono ?_)
  intro m h
  change -(lg (coreVolume m) - ((headSize m:ℝ)-m)) =
    rPlus (exampleFamily m) (headDirection m) - m
  rw [rPlus,h.head_log,dim_headDirection]
  ring

/-- §3: r₊ is the larger cost at this direction. -/
theorem LargeScale.peak {m : ℕ} (h : LargeScale m) :
    peakCost (exampleFamily m) ≤ rPlus (exampleFamily m) (headDirection m) := by
  have hl := lg_mono_nat (example_nonempty m).card_pos h.dyadic.2.le
  rw [lg_two_pow] at hl
  have hb : ((headSize m-m:ℕ):ℝ) ≤ headSize m := Nat.cast_le.mpr (Nat.sub_le _ _)
  have he : rMinus (exampleFamily m) (headDirection m) ≤ rPlus (exampleFamily m) (headDirection m) :=
    sub_le_sub_right ((hl.trans hb).trans_eq (congrArg Nat.cast (dim_headDirection m)).symm) _
  exact (peak_direction_min _).2 ⟨headDirection m,(max_eq_right he).symm⟩

end Marton
