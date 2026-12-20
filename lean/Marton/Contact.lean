import Marton.UnitProfiles

/-! Theorem 2.1: construct a supporting segment by taking the largest
remaining secant slope. This also treats endpoints and an ambient cube of rank zero. -/
noncomputable section
open Finset
namespace Marton
variable {n i : ℕ} {b : ℕ → ℝ} {t u a : ℝ}

/-- Theorem 2.1: a supporting line through two (possibly identical)
contact indices bracketing t. -/
structure Contact (n : ℕ) (b : ℕ → ℝ) (t u a : ℝ) : Prop where
  slope : a ∈ Set.Icc (0:ℝ) 1
  major : ∀ k : ℕ, k ≤ n → b k ≤ u+a*k
  ends : ∃ l r : ℕ, l ≤ n ∧ r ≤ n ∧ (l:ℝ) ≤ t ∧ t ≤ r ∧
    b l = u+a*l ∧ b r = u+a*r

/-- Theorem 2.1: from a supporting line at i move to an upper edge on its right. -/
theorem next_edge (hb : UnitProfile n b) (hi : i < n) (ha : a ≤ 1)
    (hm : ∀ k : ℕ, k ≤ n → b k ≤ u+a*k) (he : b i = u+a*i) :
    ∃ (j : ℕ) (w c : ℝ), i < j ∧ j ≤ n ∧ c ∈ Set.Icc (0:ℝ) 1 ∧
      (∀ k : ℕ, k ≤ n → b k ≤ w+c*k) ∧ b i = w+c*i ∧ b j = w+c*j := by
  let s := fun j : ℕ => (b j - b i) / ((j:ℝ)-i)
  obtain ⟨j,hj,hbest⟩ := exists_max_image (Icc (i+1) n) s
    ⟨n,mem_Icc.mpr ⟨hi,le_rfl⟩⟩
  obtain ⟨(hij : i < j),hjn⟩ := mem_Icc.mp hj
  have hd : 0 < (j:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr hij)
  have hs : 0 ≤ s j := div_nonneg (sub_nonneg.mpr (hb i j hij.le hjn).1) hd.le
  have hu : s j ≤ a := by
    apply (div_le_iff₀ hd).mpr
    linarith [hm j hjn]
  refine ⟨j,b i - s j*i,s j,hij,hjn,⟨hs,hu.trans ha⟩,?_,by ring,?_⟩
  · intro k hk
    rcases le_or_gt k i with hki|hki
    · have hh := mul_le_mul_of_nonpos_right hu
        (sub_nonpos.mpr (Nat.cast_le.mpr hki : (k:ℝ) ≤ i))
      linarith [hm k hk]
    · have hh := hbest k (mem_Icc.mpr ⟨hki,hk⟩)
      have hd' : 0 < (k:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr hki)
      have hh' := (div_le_iff₀ hd').mp hh
      linarith
  · have hh : s j * ((j:ℝ)-i) = b j-b i := div_mul_cancel₀ _ hd.ne'
    linarith

/-- Theorem 2.1: the walk stops as soon as its next contact reaches t. -/
theorem find_contact (hb : UnitProfile n b) (ht : t ≤ n) (fuel : ℕ) (hf : n-i ≤ fuel)
    (hi : i ≤ n) (hit : (i:ℝ) ≤ t) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ k : ℕ, k ≤ n → b k ≤ u+a*k) (he : b i = u+a*i) :
    ∃ w c : ℝ, Contact n b t w c := by
  induction fuel generalizing i u a with
  | zero =>
    have hn : i = n := by omega
    exact ⟨u,a,ha,hm,i,i,hi,hi,hit,by rwa [hn],he,he⟩
  | succ fuel ih =>
    rcases hit.eq_or_lt with heq|hlt
    · exact ⟨u,a,ha,hm,i,i,hi,hi,hit,heq.ge,he,he⟩
    have hin : i < n := Nat.cast_lt.mp (hlt.trans_le ht)
    obtain ⟨j,w,c,hij,hjn,hc,hw,hiw,hjw⟩ := next_edge hb hin ha.2 hm he
    rcases le_total t (j:ℝ) with htj|htj
    · exact ⟨w,c,hc,hw,i,j,hi,hjn,hit,htj,hiw,hjw⟩
    · exact ih (by omega : n-j ≤ fuel) hjn htj hc hw hjw

/-- Theorem 2.1: support with slope in [0,1] exists on the whole interval. -/
theorem UnitProfile.contact (hb : UnitProfile n b) (ht : t ∈ Set.Icc (0:ℝ) n) :
    ∃ u a : ℝ, Contact n b t u a := by
  refine find_contact hb ht.2 n (i := 0) (u := b 0) (a := 1) (by omega) (by omega)
    (by simpa using ht.1) ⟨by norm_num,le_rfl⟩ ?_ (by simp)
  intro k hk
  have h := (hb 0 k (by omega) hk).2
  rw [Nat.cast_zero] at h
  linarith

/-- Theorem 2.1: comparison with every affine majorant uses only two contacts. -/
theorem Contact.compare (h : Contact n b t u a) {w c : ℝ}
    (hm : ∀ k : ℕ, k ≤ n → b k ≤ w+c*k) : u+a*t ≤ w+c*t := by
  obtain ⟨l,r,hl,hr,hlt,htr,hel,her⟩ := h.ends
  rcases le_total a c with he|he
  · linarith [hm l hl,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hlt)]
  · linarith [hm r hr,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr htr)]

/-- (2.2): the supporting value realizes the least concave majorant. -/
theorem Contact.conc (h : Contact n b t u a) : concMajorant n b t = u+a*t := by
  apply IsLeast.csInf_eq
  refine ⟨⟨u,a,rfl,h.major⟩,?_⟩
  rintro _ ⟨w,c,rfl,hm⟩
  exact h.compare hm

/-- (2.3): signs reversed, the line realizes the greatest convex minorant. -/
theorem Contact.conv (h : Contact n (fun k => -b k) t u a) :
    convMinorant n b t = -(u+a*t) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨-u,-a,by ring,?_⟩,?_⟩
  · intro k hk
    have he : -b k ≤ u+a*k := h.major k hk
    linarith
  · rintro _ ⟨w,c,rfl,hm⟩
    have he := h.compare (w := -w) (c := -c) (fun k hk => by linarith [hm k hk])
    linarith

end Marton
