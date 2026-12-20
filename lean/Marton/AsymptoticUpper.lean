import Marton.DownsetProjection

/-! Theorem 4.4, (4.8): asymptotic upper estimates derived just from
the random projection, with no use of Lemma 5.3 or Theorem 5.1. -/
noncomputable section
namespace Marton
variable {n : ℕ} {A : Family n}

/-- (4.8): the rate is bounded by twice the logarithmic doubling constant. -/
theorem downset_rate_two (ha : A.Nonempty) (hd : IsDownset A) :
    tensorRate A ≤ 2*lg (doubling A) := by
  linarith [downset_rate_le ha hd,Law.uniform_dist_le ha]

/-- (4.8): compare the square-root loss in (4.7) to εL for large L. -/
theorem mask_loss_small {ε L d θ ρ : ℝ} (he : 0 < ε) (hl : 1+3/ε^2 ≤ L)
    (hd : d ≤ L) (ht : θ ∈ Set.Icc (0:ℝ) 1)
    (hr : ρ ≤ (θ+Real.sqrt (θ^2+2*d))/2) : ρ ≤ ε*L := by
  have hl' : 1 ≤ L := by linarith [show 0 ≤ 3/ε^2 by positivity]
  have h1 : 3 ≤ L*ε^2 := (div_le_iff₀ (by positivity)).mp (by linarith)
  have h2 : 3*L ≤ (ε*L)^2 := by
    linarith only [mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hl')]
  have hp : 0 ≤ ε*L := mul_nonneg he.le (zero_le_one.trans hl')
  have hu : 1 ≤ ε*L := by nlinarith
  have hs : Real.sqrt (θ^2+2*d) ≤ ε*L := Real.sqrt_le_iff.mpr
    ⟨hp,by nlinarith [ht.1,ht.2]⟩
  linarith [ht.2]

/-- (4.8): an explicit sufficiently large threshold valid in all dimensions. -/
theorem downset_ratio_upper (ha : A.Nonempty) (hd : IsDownset A)
    {ε : ℝ} (he : 0 < ε) (hk : (2:ℝ)^(1+3/ε^2) ≤ doubling A) :
    lg (coverNumber A)/lg (doubling A) ≤ 2+ε := by
  have hl : 1+3/ε^2 ≤ lg (doubling A) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (doubling_pos ha)).mpr hk
  have hp : 0 < lg (doubling A) := lt_of_lt_of_le (by positivity) hl
  obtain ⟨⟨J,hj,_,hj'⟩,hr,_,_⟩ := downset_projection A ha hd
  have hb : Nat.card (E J) ≤ A.card := by rw [card_E,hj]; exact (budget ha).1
  have hn := (lg_mono_nat (coverNumber_pos ha) (coverNumber_le hb)).trans hj'
  have ht : lg A.card - (Nat.log 2 A.card:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    have ht1 := Nat.floor_le (lg_card_mem ha).1
    have ht2 := Nat.lt_floor_add_one (lg A.card)
    rw [floor_lg_card] at ht1 ht2
    exact ⟨by linarith,by linarith⟩
  have hu := mask_loss_small he hl (Law.uniform_dist_le ha) ht hr
  exact (div_le_iff₀ hp).mpr (by linarith [Law.uniform_dist_le ha])

/-- (4.8): uniform asymptotic bound in the quantifiers of the statement. -/
theorem downset_upper_threshold (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, 1 < M ∧ ∀ (n : ℕ) (A : Family n), A.Nonempty → IsDownset A →
      M ≤ doubling A → lg (coverNumber A)/lg (doubling A) ≤ 2+ε :=
  ⟨(2:ℝ)^(1+3/ε^2),Real.one_lt_rpow (by norm_num) (by positivity),
    fun _ _ ha hd hk => downset_ratio_upper ha hd he hk⟩

end Marton
