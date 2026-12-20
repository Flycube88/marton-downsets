import Marton.LogPartial

/-! §5.3: outward logarithm enclosures for the compact interval check. -/
noncomputable section
namespace Marton.Cert

/-- §5.3: range and inversion of the atanh change of variable. -/
theorem change_ratio {n d : ℝ} (hd : 0 < d) (hl : d ≤ n) (hu : n ≤ 2*d) :
    let y := (n-d)/(n+d)
    y ∈ Set.Icc (0:ℝ) (1/3) ∧
    Real.log (1+y) - Real.log (1-y) = Real.log (n/d) := by
  let y := (n-d)/(n+d)
  have hp : 0 < n+d := by linarith
  have hy : y ∈ Set.Icc (0:ℝ) (1/3) :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩
  refine ⟨hy, ?_⟩
  change Real.log (1+y) - Real.log (1-y) = Real.log (n/d)
  rw [← Real.log_div (by linarith [hy.1]) (by linarith [hy.2])]
  have h1 : 0 < 1-y := by linarith [hy.2]
  congr 1
  rw [div_eq_iff h1.ne']
  unfold y
  field_simp
  ring

/-- §5.3: the original ln_lower algorithm is within 256 units.
The bounds proved above actually give 201 units. -/
theorem lnLower_spec {n d : ℕ} (hd : 0 < d) (hl : d ≤ n) (hu : n ≤ 2*d) :
    Rounded (Real.log ((n:ℝ)/d)) (lnLower n d) 256 := by
  let y := ((n:ℝ)-d)/(n+d)
  let a := R*(n-d)/(n+d)
  have h0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have he := change_ratio h0 (Nat.cast_le.mpr hl) (by exact_mod_cast hu)
  have hx : y ∈ Set.Icc (0:ℝ) (1/3) := he.1
  have h1 : Rounded y a 1 := by
    have ha := rounded_ratio (n-d) (b := n+d) (by omega)
    rw [Nat.cast_sub hl, Nat.cast_add] at ha
    exact ha
  have h2 : Rounded y a 2 := ⟨h1.1,by linarith [h1.2]⟩
  have hh := rounded_steps hx (rounded_square h1 hx) 50 (j := 1) (by decide) hx.2 h2
  have hb := tail_units hx
  have he' : Real.log (1+y) - Real.log (1-y) = Real.log ((n:ℝ)/d) := he.2
  rw [← he', Rounded]
  change (↑(2*steps (a*a/R) 50 1 a):ℝ) ≤ _ ∧ _ ≤ (↑(2*steps (a*a/R) 50 1 a):ℝ)+256
  rw [Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · linarith [hh.1, mul_nonneg scale_real_pos.le hb.1]
  · have hu' := hh.2
    rw [show ((50:ℕ):ℝ) = 50 by norm_num] at hu'
    linarith [hb.2]

/-- §5.3: the same calculation at 2 supplies the change of base. -/
theorem lnTwo_spec : Rounded (Real.log 2) lnTwo 256 := by
  simpa only [lnTwo, Nat.cast_ofNat, Nat.cast_one, div_one] using
    lnLower_spec (n := 2) (d := 1) (by decide) (by decide) (by decide)

/-- §5.3: denominator and decimal checks of the ancillary program. -/
theorem lnTwo_checks :
    0 < lnTwo ∧ 1000*(lnTwo+256) < 694*R ∧ 693*R < 1000*lnTwo := by
  decide +kernel

/-- §5.3: outward division by the two enclosing values of R ln 2. -/
theorem outward_log {x : ℝ} {w : ℕ} (hw : Rounded x w 256) :
    (↑(R*w/(lnTwo+256)):ℝ) ≤ R*(x/Real.log 2) ∧
      (R:ℝ)*(x/Real.log 2) ≤ ↑(R*(w+256)/lnTwo+1) := by
  have hr := scale_real_pos
  have ht := lnTwo_spec
  have hx : 0 ≤ (R:ℝ)*x := (Nat.cast_nonneg _).trans hw.1
  have hl := mul_pos hr log_two_pos
  have hd : (0:ℝ) < lnTwo := Nat.cast_pos.mpr lnTwo_checks.1
  rw [← mul_div_mul_left x (Real.log 2) hr.ne']
  constructor
  · refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_mul, mul_div_assoc, Nat.cast_add, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ hx hw.1 hl ht.2) hr.le
  · rw [Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (division_upper (R*(w+256)) lnTwo_checks.1)
    rw [Nat.cast_mul, mul_div_assoc _ _ (lnTwo:ℝ), Nat.cast_add, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hw.2 hd ht.1) hr.le

/-- §5.3: range reduction via Lean's binary logarithm on natural numbers. -/
theorem argument_bin {n : ℕ} (hn : 0 < n) (hD : n ≤ D) :
    2^n.log2 ≤ n ∧ n ≤ 2*2^n.log2 ∧ n.log2 ≤ 160 := by
  have hu : n < 2^(n.log2+1) := Nat.lt_log2_self
  rw [pow_succ'] at hu
  have hl : n.log2 < 161 := (Nat.log2_lt hn.ne').mpr
    (hD.trans_lt (by decide +kernel))
  exact ⟨Nat.log2_self_le hn.ne',hu.le,by omega⟩

/-- §5.3: undo the extracted power of two in base 2. -/
theorem rarity_formula {n e : ℕ} (hn : 0 < n) (he : e ≤ 160) :
    (R:ℝ)*rarity ((n:ℝ)/D) = ↑(R*(160-e)) -
      R*(Real.log ((n:ℝ)/↑(2^e:ℕ))/Real.log 2) := by
  have hD : (D:ℝ) = 2^160 := by norm_num [D,T]
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hc : Real.log ((n:ℝ)/↑(2^e:ℕ))/Real.log 2 = lg n - e := by
    change lg ((n:ℝ)/↑(2^e:ℕ)) = _
    unfold lg
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_div hp.ne' (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  rw [hc, Nat.cast_mul, Nat.cast_sub he, Nat.cast_ofNat, hD, rarity, lg,
    Real.logb_div hp.ne' (by norm_num), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  unfold lg
  norm_num
  ring

/-- §5.3: the two integer bounds enclose the scaled rarity. -/
theorem logBounds_spec {n : ℕ} (hn : 0 < n) (hD : n ≤ D) :
    (↑(logBounds n).1:ℝ) ≤ R*rarity ((n:ℝ)/D) ∧
    (R:ℝ)*rarity ((n:ℝ)/D) ≤ ↑(logBounds n).2 := by
  obtain ⟨hl,hu,he⟩ := argument_bin hn hD
  have hw := outward_log (lnLower_spec (by positivity) hl hu)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ rarity ((n:ℝ)/D) := neg_nonneg.mpr
    (Real.logb_nonpos (by norm_num) (div_nonneg hn'.le arg_real_pos.le)
      ((div_le_iff₀ arg_real_pos).mpr (by rw [one_mul]; exact Nat.cast_le.mpr hD)))
  unfold logBounds
  dsimp only
  constructor
  · apply sub_cast_lower (mul_nonneg scale_real_pos.le h0)
    rw [rarity_formula hn he]
    exact sub_le_sub le_rfl hw.2
  · rw [rarity_formula hn he]
    exact (sub_le_sub le_rfl hw.1).trans (sub_cast_upper _ _)

end Marton.Cert
