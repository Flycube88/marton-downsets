import Marton.SingleConcavity
import Marton.LogCounts

/-! Proposition 3.4: exact integer checks at the stated junction. -/
noncomputable section
namespace Marton

/-- Proposition 3.4: clear the denominators in the binary entropy formula. -/
theorem h_integer_log {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a+b=n) (w k : ℕ) :
    (k:ℝ)-w*n*h ((a:ℝ)/n) =
    lg (↑(2^k*(a^a*b^b)^w:ℕ)) - lg (↑((n^n)^w:ℕ)) := by
  have ha' : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hh : (a:ℝ)+b=n := by exact_mod_cast hn
  have hc : 1-(a:ℝ)/n = b/n := by field_simp; linarith
  rw [h_expansion,hc,lg_nat_mul (by positivity) (by positivity),lg_two_pow]
  unfold rarity lg
  simp only [Nat.cast_pow,Nat.cast_mul,Real.logb_pow,Real.logb_div ha'.ne' hn'.ne',
    Real.logb_div hb'.ne' hn'.ne',Real.logb_mul (pow_pos ha' a).ne' (pow_pos hb' b).ne']
  field_simp
  rw [← hh]
  ring

/-- Proposition 3.4: compare the entropy to an exact rational by raising
the integer products to powers. -/
theorem h_integer_lower {a b n w k : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a+b=n)
    (hi : 2^k*(a^a*b^b)^w < (n^n)^w) : (k:ℝ) < w*n*h ((a:ℝ)/n) := by
  rw [← sub_neg,h_integer_log ha hb hn]
  exact sub_neg.mpr (Real.logb_lt_logb (by norm_num) (Nat.cast_pos.mpr (by positivity))
    (Nat.cast_lt.mpr hi))

/-- Proposition 3.4: the corresponding strict upper test. -/
theorem h_integer_upper {a b n w k : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a+b=n)
    (hi : (n^n)^w < 2^k*(a^a*b^b)^w) : (w:ℝ)*n*h ((a:ℝ)/n) < k := by
  have hp : 0 < n := by omega
  rw [← sub_pos,h_integer_log ha hb hn]
  exact sub_pos.mpr (Real.logb_lt_logb (by norm_num) (Nat.cast_pos.mpr (by positivity))
    (Nat.cast_lt.mpr hi))

/-- Proposition 3.4: the three numerical estimates in the paper. -/
theorem junction_check :
    4999/10000 < h (11/100) ∧ h (11/100) < 1/2 ∧ 76/100 < h (22/100) := by
  have h1 := h_integer_lower (a := 11) (b := 89) (n := 100) (w := 100) (k := 4999)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := h_integer_upper (a := 11) (b := 89) (n := 100) (w := 100) (k := 5000)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 := h_integer_lower (a := 22) (b := 78) (n := 100) (w := 100) (k := 7600)
    (by decide) (by decide) (by decide) (by decide +kernel)
  push_cast at h1 h2 h3
  exact ⟨by linarith,by linarith,by linarith⟩

end Marton
