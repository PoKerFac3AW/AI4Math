import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto
theorem mirrorDelta {X : Finset ℂ} {z e a b d x y r s : ℂ} (he : ‖e‖ = 1)
    (hx : ∀ p ∈ X, ∃ i : ℕ, i < 8 ∧ p = z + (i:ℂ)*e)
    (xX : x∈X) (yX : y∈X) (rX : r∈X) (sX : s∈X) (hxy : x ≠ y) (hrs : r ≠ s)
    (hax : dist a x=1) (hay : dist a y=1) (hbx : dist b x=1) (hby' : dist b y=1)
    (hdr : dist d r=1) (hds : dist d s=1) :
    dist d b ^ 2 = dist d a ^ 2 ∨ dist d b ^ 2 = dist d a ^ 2 + 3 ∨
      dist d b ^ 2 = dist d a ^ 2 - 3 := by
  let p (i : ℕ) := z+(i:ℂ)*e
  let f (s : ℂ) := (s-z)/e
  have he' : e ≠ 0 := by intro hf; simp [hf] at he
  have unit : ∀ s : ℂ, ∀ i : ℕ, dist s (p i) = 1 →
      ((f s).re - (i:ℝ))^2 + (f s).im^2 = 1 := by
    intro s i hi
    have hh : ‖(s-z)/e - (i:ℂ)‖ = 1 := by
      rw [show (s-z)/e - (i:ℂ) = (s - (z+(i:ℂ)*e))/e by field_simp; ring,
        norm_div, he, div_one, ← dist_eq_norm]
      exact hi
    have ht := Complex.normSq_eq_norm_sq ((s-z)/e - (i:ℂ))
    rw [hh, Complex.normSq_apply] at ht
    simpa [pow_two,f] using ht
  have pair : ∀ t : ℂ, ∀ i j : ℕ, i ≠ j → dist t (p i) = 1 → dist t (p j) = 1 →
      2*(f t).re = (i:ℝ)+j ∧ 4*(f t).im^2 = 4-((j:ℝ)-i)^2 ∧
      ((f t).im = 0 ∨ (f t).im^2 = 3/4) := by
    intro t i j hij hi hj
    have ui := unit t i hi
    have uj := unit t j hj
    have hxx : 2*(f t).re = (i:ℝ)+j := by
      have hl : (i:ℝ) ≠ j := by exact_mod_cast hij
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ((f t).re - (i:ℝ))^2 =
        ((f t).re - (j:ℝ))^2 by linarith) with h|h
      · exact (hl (by linarith)).elim
      · linarith
    have hyy : 4*(f t).im^2 = 4-((j:ℝ)-i)^2 := by
      have hx' : (f t).re = ((i:ℝ)+j)/2 := by linarith
      rw [hx'] at ui
      linarith
    refine ⟨hxx,hyy,?_⟩
    have hgap : j ≤ i+2 := by
      have hl : (j:ℝ) ≤ i+2 := by nlinarith [sq_nonneg (f t).im]
      exact_mod_cast hl
    have hgap' : i ≤ j+2 := by
      have hl : (i:ℝ) ≤ j+2 := by nlinarith [sq_nonneg (f t).im]
      exact_mod_cast hl
    rcases (show j=i+1 ∨ i=j+1 ∨ j=i+2 ∨ i=j+2 by omega) with h|h|h|h
    · right; rw [h] at hyy; push_cast at hyy; linarith
    · right; rw [h] at hyy; push_cast at hyy; linarith
    · left; rw [h] at hyy; push_cast at hyy; nlinarith
    · left; rw [h] at hyy; push_cast at hyy; nlinarith
  obtain ⟨i,_,rfl⟩ := hx x xX
  obtain ⟨j,_,rfl⟩ := hx y yX
  obtain ⟨k,_,rfl⟩ := hx r rX
  obtain ⟨l,_,rfl⟩ := hx s sX
  have hij : i ≠ j := fun h => hxy (congrArg p h)
  have hkl : k ≠ l := fun h => hrs (congrArg p h)
  obtain ⟨ar,ai,at'⟩ := pair a i j hij hax hay
  obtain ⟨br,bi,_⟩ := pair b i j hij hbx hby'
  obtain ⟨_,_,dt⟩ := pair d k l hkl hdr hds
  have hdist : ∀ t : ℂ, dist d t ^ 2 = ((f d).re-(f t).re)^2+((f d).im-(f t).im)^2 := by
    intro t
    have heq : dist d t = ‖f d - f t‖ := by
      unfold f
      rw [← sub_div, sub_sub_sub_cancel_right, norm_div, he, div_one, dist_eq_norm]
    rw [heq,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    simp only [sq]
  rw [hdist b,hdist a,show (f b).re=(f a).re by linarith]
  have hs : (f b).im^2 = (f a).im^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · left; rw [h]
  rw [h]
  rcases at' with h0|h0
  · left; rw [h0]; ring
  rcases dt with h1|h1
  · left; rw [h1]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h1.trans h0.symm) with h2|h2
  · right; left; rw [h2]; linarith
  · right; right; rw [h2]; linarith
#print axioms mirrorDelta