import Marton.Sandwich

/-! Lemma 3.1: place a single affine line below the entire q profile.
The identification of this envelope with the tensor limit is in §2. -/
noncomputable section
namespace Marton
variable {n r : ℕ} {A : Family n}

/-- §2: affine comparison at integer endpoints extends to the real segment. -/
theorem affine_compare {u a v b t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) n)
    (h : ∀ k : ℕ, k ≤ n → u+a*k ≤ v+b*k) : u+a*t ≤ v+b*t := by
  rcases le_total a b with he|he
  · have h0 := h 0 (Nat.zero_le _)
    rw [Nat.cast_zero,mul_zero,mul_zero] at h0
    linarith [mul_le_mul_of_nonneg_right he ht.1]
  · linarith [h n le_rfl, mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr he)]

/-- §2: apply affine comparison with the elementary bound q(k) ≤ n-k. -/
theorem minorant_le_gap (ha : A.Nonempty) {u a : ℝ}
    (h : ∀ k : ℕ, k ≤ n → u+a*k ≤ qProfile A k) :
    u+a*lg A.card ≤ (n:ℝ)-lg A.card := by
  have he := affine_compare (lg_card_mem ha) (u := u) (a := a) (v := n) (b := -1)
    (fun k hk => (h k hk).trans ((q_bounds ha hk).2.1.trans_eq (by ring)))
  linarith

/-- §§2–3: any affine minorant bounds R from below. -/
theorem le_rate (ha : A.Nonempty) {u a : ℝ}
    (h : ∀ k : ℕ, k ≤ n → u+a*k ≤ qProfile A k) :
    u+a*lg A.card ≤ tensorRate A := by
  apply le_csSup _ (show u+a*lg A.card ∈ {v | ∃ w b : ℝ, v=w+b*lg A.card ∧
    ∀ k : ℕ, k ≤ n → w+b*k ≤ qProfile A k} from ⟨u,a,rfl,h⟩)
  refine ⟨(n:ℝ)-lg A.card, ?_⟩
  rintro _ ⟨w,b,rfl,hw⟩
  exact minorant_le_gap ha hw

/-- §§2–3: every such line is bounded by the complementary dimension. -/
theorem rate_le_gap (ha : A.Nonempty) : tensorRate A ≤ (n:ℝ)-lg A.card := by
  unfold tensorRate convMinorant
  apply csSup_le
  · exact ⟨0+0*lg A.card,0,0,rfl,fun k hk => by simpa using (q_bounds ha hk).1⟩
  · rintro _ ⟨w,b,rfl,hw⟩
    exact minorant_le_gap ha hw

/-- Lemma 3.1, (3.2): a single minorant works on both sides of rank r. -/
theorem ball_minorant (hr : 1 ≤ r) (hA : ball n r ⊆ A) (k : ℕ) (hk : k ≤ n) :
    (1-((n:ℝ)-lg A.card)/r)*((n:ℝ)-k) ≤ qProfile A k := by
  have ha := (ball_nonempty n r).mono hA
  have h0 : 0 ≤ (n:ℝ)-lg A.card := sub_nonneg.mpr (lg_card_mem ha).2
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have ht : 0 ≤ ((n:ℝ)-lg A.card)/r := div_nonneg h0 hr'.le
  rcases le_total (n-k) r with hl|hl
  · rw [q_ball hA hk hl]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (Nat.cast_le.mpr hk)) (sub_le_self _ ht)
  · have hh : (r:ℝ) ≤ (n:ℝ)-k := by
      rw [← Nat.cast_sub hk]; exact Nat.cast_le.mpr hl
    have he := mul_le_mul_of_nonneg_left hh ht
    rw [div_mul_cancel₀ _ hr'.ne'] at he
    linarith [(q_bounds ha hk).2.2]

/-- Lemma 3.1, (3.2): evaluation of the affine minorant at t. -/
theorem ball_rate_lower (hr : 1 ≤ r) (hA : ball n r ⊆ A) :
    (1-((n:ℝ)-lg A.card)/r)*((n:ℝ)-lg A.card) ≤ tensorRate A := by
  have ha := (ball_nonempty n r).mono hA
  let c := 1-((n:ℝ)-lg A.card)/r
  have h (k : ℕ) (hk : k ≤ n) : c*n + -c*k ≤ qProfile A k := by
    exact le_trans (by unfold c; apply le_of_eq; ring) (ball_minorant hr hA k hk)
  exact le_trans (by unfold c; apply le_of_eq; ring) (le_rate ha h)

/-- Lemma 3.1: low-rank formula, two bounds on the rate, exact covering
and saturation of every sufficiently small image. -/
theorem ball_surjectivity : BallSurjectivity := by
  intro n r A hr _ hA
  have ha := (ball_nonempty n r).mono hA
  refine ⟨fun _ hk ht => q_ball hA hk ht,ball_rate_lower hr hA,rate_le_gap ha,?_,
    fun H h => ball_full_of_log hA H h⟩
  dsimp only
  rw [ceil_gap ha]
  exact cover_ball_nat hA

end Marton
