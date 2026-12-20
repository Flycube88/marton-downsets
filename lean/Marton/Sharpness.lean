import Marton.OptimalRates
import Marton.Sharp

/-! Equation (1.1): combine the uniform inequality with matching lower
bounds. This is the only one of the three exponent identities that requires
the fixed-prefactor upper theorem. -/
noncomputable section
open Filter
open scoped Topology
namespace Marton
variable {C : ClassOfFamilies}

/-- (1.1): a universal single-copy exponent must be at least two. -/
theorem BetweenClasses.exponent_lower (h : BetweenClasses C) (c : ℝ)
    (hc : ∀ (n : ℕ) (A : Family n), A.Nonempty → C n A →
      (coverNumber A:ℝ) ≤ 2* doubling A ^ c) : 2 ≤ c := by
  have hl := normalized_slope (f := fun m => lg (coverNumber (exampleFamily m))) log_cover_limit
  have hu := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add (log_doubling_slope.const_mul c)
  rw [zero_add,mul_one] at hu
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have ha := example_nonempty m
  have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr (coverNumber_pos ha)) (hc _ _ ha (h.smd (example_smd m)))
  have hk := doubling_pos ha
  rw [Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos hk c).ne',
    Real.logb_self_eq_one (by norm_num),Real.logb_rpow_eq_mul_logb_of_pos hk] at he
  have hv := div_le_div_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) m)
  rw [add_div,mul_div_assoc] at hv
  exact hv

/-- (1.1): the infimum is a minimum at two, with the fixed prefactor 2. -/
theorem BetweenClasses.exponent_min (h : BetweenClasses C) :
    IsLeast {c : ℝ | ∀ (n : ℕ) (A : Family n), A.Nonempty → C n A →
      (coverNumber A : ℝ) ≤ 2 * doubling A ^ c} 2 := by
  refine ⟨?_,fun c hc => h.exponent_lower c hc⟩
  intro n A ha hc
  rw [Real.rpow_two]
  exact downset_sharp_real n A ha (h.down hc)

/-- (1.1): all three exponent identities hold throughout the interval of classes. -/
theorem BetweenClasses.optimal (h : BetweenClasses C) : OptimalExponents C := by
  refine ⟨h.exponent_min.csInf_eq,?_,h.lower_witness,h.rate_sup⟩
  intro ε he
  obtain ⟨M,hm,hu⟩ := downset_upper_threshold ε he
  exact ⟨M,hm,fun n A ha hc => hu n A ha (h.down hc)⟩

/-- (1.1): single-copy minimum exponent, both quantified sides of the
large-doubling limsup and tensor supremum, for downsets and SMDs. -/
theorem sharpness : Sharpness := ⟨downset_class.optimal,smd_class.optimal⟩

/-- (1.1) and (4.8): the two corresponding literal filter limsups. -/
theorem sharp_limsup :
    limsup (fun x : FamilyPoint (fun _ => IsDownset) =>
      lg (coverNumber x.A) / lg (doubling x.A)) (largeDoubling _) = 2 ∧
    limsup (fun x : FamilyPoint (fun _ => IsShiftMinimalDownset) =>
      lg (coverNumber x.A) / lg (doubling x.A)) (largeDoubling _) = 2 :=
  ⟨downset_class.limsup_eq_two,smd_class.limsup_eq_two⟩

end Marton
