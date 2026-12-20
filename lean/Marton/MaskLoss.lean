import Marton.Fluctuation

/-! Theorem 4.4, (4.7): a one-sided deviation bound for the size of the mask. -/
noncomputable section
namespace Marton
namespace Law
variable {Ω : Type} [Fintype Ω] (p : Law Ω) (f : Ω → ℝ)

/-- (4.7): the mean absolute value is bounded by the root mean square. -/
theorem avg_abs_sq_le :
    (p.avg (fun i => |f i|))^2 ≤ p.avg (fun i => (f i)^2) := by
  let m := p.avg (fun i => |f i|)
  have he (i : Ω) : 2*m*|f i| - m^2 ≤ (f i)^2 := by
    nlinarith [sq_nonneg (|f i|-m),sq_abs (f i)]
  have hm := p.avg_mono (f := fun i => 2*m*|f i|-m^2) (g := fun i => (f i)^2) he
  rw [avg_sub,avg_mul,avg_const] at hm
  unfold m at hm
  linarith

/-- (4.7): shift the center of the second moment. -/
theorem avg_shift_sq {t : ℝ} (ht : p.avg f = t) (k : ℝ) :
    p.avg (fun i => (f i-k)^2) = p.avg (fun i => (f i-t)^2) + (t-k)^2 := by
  have he : p.avg (fun i => (f i-k)^2) =
      p.avg (fun i => (f i-t)^2 + (2*(t-k))*f i + (k^2-t^2)) :=
    p.avg_congr (fun _ _ => by ring)
  rw [he,avg_add,avg_add,avg_mul,avg_const,ht]
  ring

/-- (4.7): twice the positive part has mean t−k plus the mean absolute deviation. -/
theorem avg_positive_part {t : ℝ} (ht : p.avg f = t) (k : ℝ) :
    2 * p.avg (fun i => max (f i-k) 0) = t-k + p.avg (fun i => |f i-k|) := by
  rw [← avg_mul]
  have he (i : Ω) : 2*max (f i-k) 0 = f i-k + |f i-k| := by
    rcases le_total (f i-k) 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h]; ring
    · rw [max_eq_left h,abs_of_nonneg h]; ring
  simp_rw [he]
  rw [avg_add,avg_sub,avg_const,ht]

/-- (4.7): the exact mask law and every real target dimension k. -/
theorem mask_loss {n : ℕ} (q : Law (F2 n)) (k : ℝ) :
    maskAvg q.bitH (fun I => max ((I.card:ℝ)-k) 0) ≤
      (q.ent-k + Real.sqrt ((q.ent-k)^2+2*q.dist))/2 := by
  let μ := maskLaw q.bitH_mem
  let X := fun I : Coords n => (I.card:ℝ)
  obtain ⟨ht,hv,hd⟩ := fluctuation q
  change μ.avg X = q.ent at ht
  change μ.avg (fun I => (X I-q.ent)^2) = _ at hv
  have hh := μ.avg_abs_sq_le (fun i => X i-k)
  rw [μ.avg_shift_sq X ht k,hv] at hh
  have he : μ.avg (fun i => |X i-k|) ≤ Real.sqrt ((q.ent-k)^2+2*q.dist) :=
    Real.le_sqrt_of_sq_le (by linarith)
  change μ.avg (fun i => max (X i-k) 0) ≤ _
  linarith [μ.avg_positive_part X ht k]

end Law
end Marton
