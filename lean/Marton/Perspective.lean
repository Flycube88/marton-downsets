import Marton.Split

/-! Lemma 4.1. Perspective concavity and a regrouping identity for three atoms.
This proof uses concavity throughout, including at the boundary. -/
noncomputable section
namespace Marton

/-- Lemma 4.1: binary concavity with real, normalized weights. -/
theorem h_jensen_two {x y a b : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*h x + b*h y ≤ h (a*x+b*y) := by
  simpa only [smul_eq_mul] using h_concave.2 hx hy ha hb hab

/-- Lemma 4.1: unnormalized weights, with total mass zero allowed. -/
theorem h_perspective {x y u v : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u*h x + v*h y ≤ (u+v)*h ((u*x+v*y)/(u+v)) := by
  rcases (add_nonneg hu hv).eq_or_lt with hz | hp
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0,hv0]
  · have hc := h_jensen_two hx hy (div_nonneg hu hp.le) (div_nonneg hv hp.le)
      (by rw [← add_div, div_self hp.ne'])
    simp only [div_mul_eq_mul_div, ← add_div] at hc
    rw [div_le_iff₀ hp, mul_comm _ (u+v)] at hc
    exact hc

/-- §4: the cap defining ψ never assigns more than p mass to the selected branch. -/
theorem selected_mass {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    s * selected s a ≤ a := by
  rcases hs.eq_or_lt with hz|hp
  · rwa [← hz, zero_mul]
  · exact (mul_le_mul_of_nonneg_left (min_le_left (a/s) (1/2)) hs).trans_eq
      (mul_div_cancel₀ _ hp.ne')

/-- §4: selected lies in the lower half, even for a scale above one. -/
theorem selected_half {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    selected s a ∈ halfRange :=
  ⟨le_min (div_nonneg ha hs) (by norm_num), min_le_right _ _⟩

/-- §4: convenient inclusion of the two probability intervals. -/
theorem half_unit {x : ℝ} (hx : x ∈ halfRange) : x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hx.1, hx.2.trans (by norm_num)⟩

/-- Lemma 4.1: perspective of the capped entropy is concave in the scale. -/
theorem psi_concave {p : ℝ} (hp : 0 ≤ p) :
    ConcaveOn ℝ (Set.Ici 0) (fun s => psi s p) := by
  refine ⟨convex_Ici _, ?_⟩
  intro s hs t ht a b ha hb hab
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  simp only [smul_eq_mul]
  let u := a*s
  let v := b*t
  let x := selected s p
  let y := selected t p
  have hu : 0 ≤ u := mul_nonneg ha hs
  have hv : 0 ≤ v := mul_nonneg hb ht
  have hx : x ∈ halfRange := selected_half hs hp
  have hy : y ∈ halfRange := selected_half ht hp
  change a*(s*h x) + b*(t*h y) ≤ (u+v)*h (selected (u+v) p)
  rw [← mul_assoc, ← mul_assoc b]
  refine (h_perspective (half_unit hx) (half_unit hy) hu hv).trans ?_
  rcases (add_nonneg hu hv).eq_or_lt with hz|hpos
  · rw [← hz]; simp
  have hp' : u*x+v*y ≤ p := by
    calc
      _ = a*(s*x)+b*(t*y) := by unfold u v; ring
      _ ≤ a*p+b*p := add_le_add (mul_le_mul_of_nonneg_left (selected_mass hs hp) ha)
        (mul_le_mul_of_nonneg_left (selected_mass ht hp) hb)
      _ = p := by rw [← add_mul, hab, one_mul]
  have hcap : (u*x+v*y)/(u+v) ≤ 1/2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hu, mul_le_mul_of_nonneg_left hy.2 hv]
  have hmin : (u*x+v*y)/(u+v) ≤ selected (u+v) p :=
    le_min (div_le_div_of_nonneg_right hp' hpos.le) hcap
  exact mul_le_mul_of_nonneg_left
    (h_mono ⟨div_nonneg (add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1)) hpos.le,
      hcap⟩ (selected_half hpos.le hp) hmin) hpos.le

/-- Lemma 4.1: group the masses p, s-p, 1-s in the two possible orders.
This identity replaces the derivative calculation for h(p)-s h(p/s). -/
theorem h_regroup {s p : ℝ} (hs : 0 < s) (hp : p < 1) :
    h p - s*h (p/s) = h s - (1-p)*h ((1-s)/(1-p)) := by
  have h1 := entropy_split s (p/s)
  have h2 := entropy_split (1-p) ((1-s)/(1-p))
  have e1 : s*(1-p/s) = s-p := by rw [mul_one_sub, mul_div_cancel₀ _ hs.ne']
  have e2 : (1-p)*(1-(1-s)/(1-p)) = s-p := by
    rw [mul_one_sub, mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
    ring
  rw [e1, mul_div_cancel₀ _ hs.ne'] at h1
  rw [e2, mul_div_cancel₀ _ (sub_pos.mpr hp).ne'] at h2
  have h3 (x : ℝ) : -(1-x)*lg (1-x) + -x*lg x = h x := by
    simpa [lg] using entropy_split 1 x
  linarith [h3 p, h3 s]

/-- Lemma 4.1: binary convolution stays on the increasing half of h. -/
theorem star_mem {p q : ℝ} (hp : p ∈ halfRange) (hq : q ∈ halfRange) :
    star p q ∈ halfRange := by
  obtain ⟨ha,hb⟩ := hp
  obtain ⟨hc,hd⟩ := hq
  unfold star
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]

/-- Lemma 4.1: entropy cannot drop after convolution with another bit. -/
theorem h_le_star {p q : ℝ} (hp : p ∈ halfRange) (hq : q ∈ halfRange) :
    h p ≤ h (star p q) := by
  apply h_mono hp (star_mem hp hq)
  unfold star
  nlinarith [hp.2, hq.1]

end Marton
