import Marton.ExampleSum

/-! Theorem 3.2: convert the integer error estimates to limits over
the natural numbers at infinity. -/
noncomputable section
open Filter
open scoped Topology
namespace Marton

/-- Theorem 3.2: a division-free two-sided relative error criterion. -/
theorem relative_limit {f b d : ℕ → ℕ} (c e : ℕ) (hd : Tendsto d atTop atTop)
    (h : ∀ᶠ m : ℕ in atTop, 0 < b m ∧
      d m*(c*b m) ≤ d m*f m + e*b m ∧ d m*f m ≤ d m*(c*b m)+e*b m) :
    Tendsto (fun m : ℕ => (f m:ℝ) / b m) atTop (𝓝 (c:ℝ)) := by
  have he : Tendsto (fun m : ℕ => (e:ℝ)/d m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
  have hl : Tendsto (fun m : ℕ => (c:ℝ)-e/d m) atTop (𝓝 (c:ℝ)) :=
    by simpa using (tendsto_const_nhds (x := (c:ℝ))).sub he
  have hu : Tendsto (fun m : ℕ => (c:ℝ)+e/d m) atTop (𝓝 (c:ℝ)) :=
    by simpa using (tendsto_const_nhds (x := (c:ℝ))).add he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [h,hd.eventually (eventually_gt_atTop 0)] with m hm hm'
    have hb : (0:ℝ) < b m := Nat.cast_pos.mpr hm.1
    have hp : (0:ℝ) < d m := Nat.cast_pos.mpr hm'
    have hh : (d m:ℝ)*((c:ℝ)*b m) ≤ (d m:ℝ)*f m + (e:ℝ)*b m := by exact_mod_cast hm.2.1
    field_simp
    linarith
  · filter_upwards [h,hd.eventually (eventually_gt_atTop 0)] with m hm hm'
    have hb : (0:ℝ) < b m := Nat.cast_pos.mpr hm.1
    have hp : (0:ℝ) < d m := Nat.cast_pos.mpr hm'
    have hh : (d m:ℝ)*f m ≤ (d m:ℝ)*((c:ℝ)*b m)+(e:ℝ)*b m := by exact_mod_cast hm.2.2
    field_simp
    linarith

/-- (3.4): the normalized head volume tends to one. -/
theorem core_limit :
    Tendsto (fun m : ℕ => (coreVolume m:ℝ) / baseVolume m) atTop (𝓝 1) := by
  have ht := relative_limit (f := coreVolume) (b := baseVolume) 1 3 tendsto_id
    (eventually_scale.mono (fun m h => by
      simp only [one_mul,id]
      exact ⟨by unfold baseVolume; positivity,h.core.1,
        (Nat.mul_le_mul_left m h.core.2.le).trans (Nat.le_add_right _ _)⟩))
  simpa using ht

/-- (3.4): the normalized size of the complete family tends to one. -/
theorem size_limit :
    Tendsto (fun m : ℕ => ((exampleFamily m).card:ℝ) / baseVolume m) atTop (𝓝 1) := by
  have ht := relative_limit (f := fun m => (exampleFamily m).card) (b := baseVolume) 1 3 tendsto_id
    (eventually_scale.mono (fun m h => by
      simp only [one_mul,id]
      exact ⟨by unfold baseVolume; positivity,h.size.1,
        (Nat.mul_le_mul_left m h.size.2.le).trans (Nat.le_add_right _ _)⟩))
  simpa using ht

/-- (3.5): the sumset size divided by 2^n tends to two. -/
theorem sum_size_limit :
    Tendsto (fun m : ℕ => ((sumset (exampleFamily m)).card:ℝ) / 2^(headSize m)) atTop (𝓝 2) := by
  have ht := relative_limit (f := fun m => (sumset (exampleFamily m)).card)
    (b := fun m => 2^headSize m) 2 5 clog_top
    (eventually_scale.mono fun m h => ⟨by positivity,h.sum_size⟩)
  simpa using ht

/-- Theorem 3.2: K = (2+o(1))2^m. -/
theorem doubling_limit :
    Tendsto (fun m : ℕ => doubling (exampleFamily m) / 2^m) atTop (𝓝 2) := by
  have ht := sum_size_limit.div size_limit one_ne_zero
  rw [div_one] at ht
  refine ht.congr' (eventually_scale.mono ?_)
  intro m h
  have hb : (baseVolume m:ℝ)*2^m = 2^(headSize m) := by exact_mod_cast h.base
  change (((sumset (exampleFamily m)).card:ℝ)/2^(headSize m)) /
    (((exampleFamily m).card:ℝ)/(baseVolume m:ℝ)) = doubling (exampleFamily m) / 2^m
  rw [← hb,doubling]
  have hp : (0:ℝ) < baseVolume m := Nat.cast_pos.mpr (by unfold baseVolume; positivity)
  have ha : (0:ℝ) < (exampleFamily m).card := Nat.cast_pos.mpr (twoBalls_nonempty _ _ _ _).card_pos
  field_simp

end Marton
