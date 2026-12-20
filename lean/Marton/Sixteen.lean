import Marton.RareSmall

/-! §5.3, final dyadic split at zero. The sixteen tests are propositions
about natural numbers. Reduction takes place inside Lean's kernel. -/
noncomputable section
namespace Marton

/-- §5.3: locate s/p in a dyadic interval by induction on the upper exponent. -/
theorem locate_ratio {p s : ℝ} (h0 : 2*p ≤ s) (n : ℕ) (hn : 1 ≤ n)
    (h1 : s ≤ 2^(n+1)*p) : ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ 2^j*p ≤ s ∧ s ≤ 2^(j+1)*p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_total (2^(n+1)*p) s with he|he
    · exact ⟨n+1,hn,le_rfl,he,h1⟩
    · by_cases h : n = 0
      · subst n
        exact ⟨1,le_rfl,le_rfl,by simpa using h0,h1⟩
      obtain ⟨j,hj,hk,hl,hr⟩ := ih (by omega) he
      exact ⟨j,hj,by omega,hl,hr⟩

/-- §5.3: exactly the integer tests at the end of anc/verify_rounding.py. -/
theorem sixteen_integer :
    ∀ i : Fin 16, let j := i.val+1; let b := 2^(j+1);
      2001*100*100*5*100*b < 1000*99*54*(5*j+4)*(54*b+44*32) := by
  decide +kernel

/-- §5.3: the cleared real inequality furnished by the integer tests. -/
theorem sixteen_real (j : ℕ) (hl : 1 ≤ j) (hu : j ≤ 16) :
    let b := (2:ℝ)^(j+1)
    2001/1000*b ≤ 99/100 * alpha * (j+4/5) * (54/100*b+44/100*32) := by
  have ht := sixteen_integer ⟨j-1,by omega⟩
  dsimp only at ht ⊢
  rw [show j-1+1=j by omega] at ht
  have hr : 2001*100*100*5*100*(2:ℝ)^(j+1) <
      1000*99*54*(5*(j:ℝ)+4)*(54*2^(j+1)+44*32) := by exact_mod_cast ht
  unfold alpha
  linarith

namespace RareBit
variable {p s : ℝ}

/-- §5.3: the normalized entropy of z is at least j+0.86 on the j-th bin. -/
theorem dyadic_entropy (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    {j : ℕ} (hl : 2^j*p ≤ s) :
    (j+86/100:ℝ)*rareStep p s ≤ h (rareStep p s) := by
  let z := rareStep p s
  have h0 : 0 < z := lt_min (by norm_num) (div_pos (mul_pos (by norm_num) hp.pos) hs.1)
  have hz : z ≤ 2/5 := min_le_left _ _
  have hj : z ≤ 1/2^j := by
    refine (min_le_right _ _).trans ((div_le_div_iff₀ hs.1 (by positivity)).mpr ?_)
    linarith [hs.1]
  have ha : 86/100 ≤ (1-z)/Real.log 2 := by
    rw [le_div_iff₀ log_two_pos]
    linarith [ln2_upper]
  exact (mul_le_mul_of_nonneg_right (add_le_add (le_rarity h0 hj) ha) h0.le).trans
    (h_lower ⟨h0.le, by linarith⟩)

/-- §5.3: the uncapped case, after locating the bin. -/
theorem dyadic_paid (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : s ≤ 2^17*p) (hc : rareStep p s = 99/100*p/s)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 16) (hl : 2^j*p ≤ s) (hr : s ≤ 2^(j+1)*p) :
    excess p ≤ cost s p * boost s p (rareStep p s) := by
  let z := rareStep p s
  let b := (2:ℝ)^(j+1)
  let c := alpha * (j+4/5)
  have hb : 0 < b := by unfold b; positivity
  have hcp : 0 ≤ c := by unfold c alpha; positivity
  have hz : 0 ≤ z := (hp.valid hs).1
  have hsz : s*z = 99/100*p := by unfold z; rw [hc, mul_div_cancel₀ _ hs.1.ne']
  have hg : c*z ≤ boost s p z := by
    refine le_trans ?_ (hp.small_gain hs ht)
    have hh : (j+86/100:ℝ)*z ≤ h z := hp.dyadic_entropy hs hl
    change alpha * (j+4/5) * z ≤ alpha * (h z - 1/100*z)
    unfold alpha
    linarith
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hw : (54/100*b+44/100*32) * (99/100*p) ≤ b * (cost s p*z) := by
    have he : s ≤ b*p := hr
    rw [← hsz]
    have hy := mul_le_mul_of_nonneg_right (hp.cost_lower hs') hz
    linarith [mul_le_mul_of_nonneg_left hy hb.le,mul_le_mul_of_nonneg_right he hz]
  have hm : 2001/1000*b ≤ 99/100*c*(54/100*b+44/100*32) := by
    unfold c b
    simpa only [mul_assoc] using sixteen_real j h1 h2
  refine hp.excess_le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hg (cost_nonneg hs' hp.mem)))
  apply le_of_mul_le_mul_left _ hb
  linarith [mul_le_mul_of_nonneg_right hm hp.pos.le,mul_le_mul_of_nonneg_left hw hcp]

/-- (5.4): all s smaller than the frequency cutoff, including its boundary. -/
theorem boost_small (hp : RareBit p) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : s ≤ 2^17*p) : BoostAt p s := by
  rcases le_total (2/5) (99/100*p/s) with hc|hc
  · exact hp.boost_capped hs ht (min_eq_left hc)
  · have h0 : 2*p ≤ s := by linarith [(div_le_iff₀ hs.1).mp hc,hp.pos]
    obtain ⟨j,h1,h2,hl,hr⟩ := locate_ratio h0 16 (by decide) ht
    exact ⟨_, hp.valid hs,hp.dyadic_paid hs ht (min_eq_right hc) j h1 h2 hl hr⟩

end RareBit

/-- Lemma 5.3: both bounds on the closed interval 0 ≤ p ≤ 2⁻³². -/
theorem near_zero {p : ℝ} (hp : p ∈ halfRange) (ht : p ≤ 1/2^32) :
    SmallAt p ∧ ∀ s ∈ Set.Ioo (0:ℝ) 1, BoostAt p s := by
  rcases hp.1.eq_or_lt with he|he
  · subst p
    refine ⟨by simp [SmallAt, excess, star], fun s _ => ⟨0,valid_zero s hp,?_⟩⟩
    simp [excess,star]
  · have hr : RareBit p := ⟨he, ht⟩
    refine ⟨hr.small, fun s hs => ?_⟩
    rcases le_total s (2^17*p) with h|h
    · exact hr.boost_small hs h
    · exact hr.boost_large hs h

end Marton
