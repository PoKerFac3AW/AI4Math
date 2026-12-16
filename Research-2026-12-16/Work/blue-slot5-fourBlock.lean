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
section
variable (fourBlockInt : ∀ (i j k l : ℤ), 0 ≤ i → i < j → j < 8 → 0 ≤ k → k < l → l < 8 → j ≤ i+2 → l ≤ k+2 → i ≠ k → i ≠ l → j ≠ k → j ≠ l → ((i+j-k-l)^2 + (4-(j-i)^2) + (4-(l-k)^2) - 12)^2 ≠ 4*(4-(j-i)^2)*(4-(l-k)^2))
include fourBlockInt
theorem fourBlock {D : Finset ℂ} {z e a b : ℂ} (he : ‖e‖ = 1)
    (hD : ∀ p ∈ D, ∃ i : ℕ, i < 8 ∧ p = z + (i:ℂ)*e)
    (ha : a ∉ D) (hb : b ∉ D) (hab : dist a b ^ 2 = 3) :
    (D.filter (fun p => dist a p = 1 ∨ dist b p = 1)).card ≤ 3 := by
  classical
  let p (i : ℕ) := z+(i:ℂ)*e
  let f (s : ℂ) := (s-z)/e
  let B (s : ℂ) := D.filter (fun t => dist s t = 1)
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
  have pair : ∀ s : ℂ, 2 ≤ (B s).card →
      ∃ i j : ℕ, i < j ∧ j < 8 ∧ j ≤ i+2 ∧ B s = {p i,p j} ∧
        2*(f s).re = (i:ℝ)+j ∧ 4*(f s).im^2 = 4-((j:ℝ)-i)^2 := by
    intro s hs
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hs
    obtain ⟨i,hi,hix⟩ := hD x (Finset.mem_filter.mp hx).1
    obtain ⟨j,hj,hjy⟩ := hD y (Finset.mem_filter.mp hy).1
    have hij : i ≠ j := by intro h; exact hxy (hix.trans ((congrArg p h).trans hjy.symm))
    have hex : ∃ i j : ℕ, i < j ∧ j < 8 ∧ p i ∈ B s ∧ p j ∈ B s := by
      rw [hix] at hx
      rw [hjy] at hy
      rcases lt_or_gt_of_ne hij with h|h
      · exact ⟨i,j,h,hj,hx,hy⟩
      · exact ⟨j,i,h,hi,hy,hx⟩
    obtain ⟨i,j,hij,hj,hi',hj'⟩ := hex
    have ui := unit s i (Finset.mem_filter.mp hi').2
    have uj := unit s j (Finset.mem_filter.mp hj').2
    have hxx : 2*(f s).re = (i:ℝ)+j := by
      have hl : (i:ℝ) < j := by exact_mod_cast hij
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ((f s).re - (i:ℝ))^2 =
        ((f s).re - (j:ℝ))^2 by linarith) with h|h <;> linarith
    have hyy : 4*(f s).im^2 = 4-((j:ℝ)-i)^2 := by
      have hx' : (f s).re = ((i:ℝ)+j)/2 := by linarith
      rw [hx'] at ui
      linarith
    have hgap : j ≤ i+2 := by
      have hl : (j:ℝ) ≤ i+2 := by nlinarith [sq_nonneg (f s).im]
      exact_mod_cast hl
    refine ⟨i,j,hij,hj,hgap,?_,hxx,hyy⟩
    ext t
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ht
      obtain ⟨k,hk,rfl⟩ := hD t (Finset.mem_filter.mp ht).1
      have uk := unit s k (Finset.mem_filter.mp ht).2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ((f s).re - (k:ℝ))^2 =
        ((f s).re - (i:ℝ))^2 by linarith) with h|h
      · left
        exact congrArg p (show k = i by exact_mod_cast (show (k:ℝ) = i by linarith))
      · right
        exact congrArg p (show k = j by exact_mod_cast (show (k:ℝ) = j by linarith))
    · rintro (rfl|rfl)
      · exact hi'
      · exact hj'
  have hsmall : ∀ s : ℂ, (B s).card ≤ 2 := by
    intro s
    by_cases h : 2 ≤ (B s).card
    · obtain ⟨i,j,_,_,_,hset,_⟩ := pair s h
      rw [hset]
      exact (Finset.card_insert_le _ _).trans (by simp)
    · omega
  have hu : D.filter (fun p => dist a p = 1 ∨ dist b p = 1) = B a ∪ B b := by
    ext t
    simp only [B,Finset.mem_union,Finset.mem_filter]
    tauto
  rw [hu]
  by_contra hn
  have hc := Finset.card_union_add_card_inter (B a) (B b)
  have ca := hsmall a
  have cb := hsmall b
  obtain ⟨i,j,hij,hj,hgap,hA,hx,hy⟩ := pair a (by omega)
  obtain ⟨k,l,hkl,hl,hgap',hB,hu,hv⟩ := pair b (by omega)
  have hnone : B a ∩ B b = ∅ := Finset.card_eq_zero.mp (by omega)
  have hne : ∀ r s : ℕ, r = i ∨ r = j → s = k ∨ s = l → r ≠ s := by
    intro r s hr hs heq
    subst s
    have hmem : p r ∈ B a ∩ B b := by
      rw [hA,hB]
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨hr.imp (congrArg p) (congrArg p),hs.imp (congrArg p) (congrArg p)⟩
    simp [hnone] at hmem
  have H := fourBlockInt i j k l (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by exact_mod_cast hne i k (.inl rfl) (.inl rfl))
    (by exact_mod_cast hne i l (.inl rfl) (.inr rfl))
    (by exact_mod_cast hne j k (.inr rfl) (.inl rfl))
    (by exact_mod_cast hne j l (.inr rfl) (.inr rfl))
  have hd : ((f a).re - (f b).re)^2 + ((f a).im - (f b).im)^2 = 3 := by
    have hdist : dist a b = ‖f a - f b‖ := by
      unfold f
      rw [← sub_div, sub_sub_sub_cancel_right,norm_div,he,div_one,dist_eq_norm]
    rw [hdist,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hab
    simpa only [sq] using hab
  have hR : (((i:ℝ)+j-k-l)^2 + (4-((j:ℝ)-i)^2) + (4-((l:ℝ)-k)^2) - 12)^2 =
      4*(4-((j:ℝ)-i)^2)*(4-((l:ℝ)-k)^2) := by
    rw [← hy,← hv,show (i:ℝ)+j-k-l = 2*((f a).re-(f b).re) by linarith]
    rw [show (2*((f a).re-(f b).re))^2 + 4*(f a).im^2 + 4*(f b).im^2 - 12 =
      8*(f a).im*(f b).im by linarith only [hd]]
    ring
  apply H
  exact_mod_cast hR
#print axioms fourBlock
end