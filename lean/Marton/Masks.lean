import Marton.Average
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-! §4, Lemma 5.4: finite Bernoulli product masks. -/
noncomputable section
open Finset
namespace Marton
variable {n : ℕ} {s : Fin n → ℝ}

/-- §4: each weight of the product mask is nonnegative. -/
theorem maskProb_nonneg (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) (I : Coords n) :
    0 ≤ maskProb s I := by
  unfold maskProb
  apply prod_nonneg
  intro i _
  split
  · exact (hs i).1
  · exact sub_nonneg.mpr (hs i).2

/-- §4: expansion of the product of the sums of the two Bernoulli masses. -/
theorem maskProb_total (s : Fin n → ℝ) : ∑ I, maskProb s I = 1 := by
  have he (I : Coords n) : maskProb s I =
      (∏ i ∈ I, s i) * ∏ i ∈ univ \ I, (1 - s i) := by
    rw [maskProb, prod_ite, filter_mem_eq_inter, univ_inter, sdiff_eq_filter]
  simp_rw [he]
  rw [← powerset_univ, ← prod_add]
  simp

/-- §§4–5: law of the random set of selected coordinates. -/
def maskLaw (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) : Law (Coords n) where
  w := maskProb s
  nonneg := maskProb_nonneg hs
  total := maskProb_total s

/-- §4: a variable depends only on the bits in J. -/
def Depends {α : Type} (J : Coords n) (f : Coords n → α) : Prop :=
  ∀ I K, (∀ i ∈ J, i ∈ I ↔ i ∈ K) → f I = f K

/-- §4: resampling a coordinate outside the specified set has no effect. -/
theorem Depends.erase {α : Type} {J : Coords n} {f : Coords n → α} (hf : Depends J f)
    {i : Fin n} (hi : i ∉ J) (I : Coords n) : f (I.erase i) = f I := by
  apply hf
  intro j hj
  have hn : j ≠ i := fun e => hi (e ▸ hj)
  simp [hn]

/-- §4: setting an irrelevant coordinate to one has no effect. -/
theorem Depends.ins {α : Type} {J : Coords n} {f : Coords n → α} (hf : Depends J f)
    {i : Fin n} (hi : i ∉ J) (I : Coords n) : f (insert i I) = f I := by
  apply hf
  intro j hj
  have hn : j ≠ i := fun e => hi (e ▸ hj)
  simp [hn]

/-- §4: replacing a random bit by its two possible values with their original
probabilities preserves expectations. This includes s_i equal to zero and one. -/
theorem mask_resample (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    (i : Fin n) (f : Coords n → ℝ) :
    (maskLaw hs).avg f = (maskLaw hs).avg
      (fun I => (1-s i)*f (I.erase i) + s i*f (insert i I)) := by
  let S : Coords n := univ.erase i
  have hi : i ∉ S := notMem_erase _ _
  have he : (univ : Finset (Coords n)) = (insert i S).powerset := by
    rw [show insert i S = univ from insert_erase (mem_univ i), powerset_univ]
  change (∑ I, maskProb s I * f I) =
    ∑ I, maskProb s I * ((1-s i)*f (I.erase i) + s i*f (insert i I))
  rw [he, sum_powerset_insert hi, sum_powerset_insert hi,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro I hI
  have hn : i ∉ I := fun h => hi ((mem_powerset.mp hI) h)
  rw [erase_eq_of_notMem hn, erase_insert hn, insert_idem]
  let w := ∏ j ∈ S, if j ∈ I then s j else 1 - s j
  have h0 : maskProb s I = (1-s i) * w := by
    unfold maskProb
    rw [← insert_erase (mem_univ i), prod_insert (notMem_erase _ _), if_neg hn]
  have h1 : maskProb s (insert i I) = s i * w := by
    unfold maskProb
    rw [← insert_erase (mem_univ i), prod_insert (notMem_erase _ _), if_pos (mem_insert_self _ _)]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  rw [h0, h1]
  ring

/-- §4 and Lemma 5.4: expectations factor over disjoint sets of mask coordinates.
Induction removes one relevant bit at a time from the first variable. -/
theorem mask_independent (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    {J K : Coords n} {f g : Coords n → ℝ} (hf : Depends J f) (hg : Depends K g)
    (hdis : Disjoint J K) :
    (maskLaw hs).avg (fun I => f I * g I) = (maskLaw hs).avg f * (maskLaw hs).avg g := by
  induction J using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ => f ∅ := funext (fun I => hf _ _ (by simp))
    rw [he, Law.avg_const, Law.avg_mul]
  | @insert i J hi ih =>
    have hg' : i ∉ K := disjoint_left.mp hdis (mem_insert_self _ _)
    have hd : Disjoint J K := disjoint_left.mpr
      (fun j hj => disjoint_left.mp hdis (mem_insert_of_mem hj))
    let t := fun I : Coords n => (1-s i)*f (I.erase i) + s i*f (insert i I)
    have ht : Depends J t := by
      intro I L he
      have ha : f (I.erase i) = f (L.erase i) := by
        apply hf
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simp
        · simp [he j hj]
      have hb : f (insert i I) = f (insert i L) := by
        apply hf
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simp
        · simp [he j hj]
      simp [t, ha, hb]
    rw [mask_resample hs i (fun I => f I * g I), mask_resample hs i f, ← ih ht hd]
    apply Law.avg_congr
    intro I _
    rw [hg.erase hg' I, hg.ins hg' I]
    unfold t
    ring

/-- §4: the indicator that a coordinate is included in the mask. -/
def mark (i : Fin n) (I : Coords n) : ℝ := if i ∈ I then 1 else 0

/-- §4: Bernoulli means. -/
@[simp] theorem avg_mark (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) (i : Fin n) :
    (maskLaw hs).avg (mark i) = s i := by
  rw [mask_resample hs i]
  simp [mark]

end Marton
