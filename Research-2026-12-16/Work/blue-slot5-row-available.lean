import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.WLOG
theorem blue188_coords (z d : ℂ) (hd : ‖d‖ = 1) (s : ℂ) (i : ℕ)
    (ha : dist s (z + ((2*i:ℕ):ℂ)*d) = 1)
    (hb : dist s (z + ((2*i+1:ℕ):ℂ)*d) = 1) :
    ((s - z) / d).re = 2*(i:ℝ)+1/2 ∧ ((s-z)/d).im ^ 2 = 3/4 := by
  have hd' : d ≠ 0 := by intro he; simp [he] at hd
  have H : ∀ j : ℕ, dist s (z+(j:ℂ)*d) = 1 →
      (((s-z)/d).re - (j:ℝ))^2 + ((s-z)/d).im^2 = 1 := by
    intro j hj
    have he : ‖(s-z)/d - (j:ℂ)‖ = 1 := by
      rw [show (s-z)/d - (j:ℂ) = (s - (z+(j:ℂ)*d))/d by field_simp; ring,
        norm_div, hd, div_one, ← dist_eq_norm, hj]
    have ht := Complex.normSq_eq_norm_sq ((s-z)/d - (j:ℂ))
    rw [he, Complex.normSq_apply] at ht
    simpa [pow_two] using ht
  have h0 := H _ ha
  have h1 := H _ hb
  push_cast at h0 h1
  have hre : ((s-z)/d).re = 2*(i:ℝ)+1/2 := by nlinarith
  rw [hre] at h0
  exact ⟨hre, by nlinarith⟩

theorem blue188_dist (z d a b : ℂ) (hd : ‖d‖ = 1) (i j : ℕ) (hi : i < 4) (hj : j < 4)
    (hne : i ≠ j)
    (ha : dist a (z + ((2*i:ℕ):ℂ)*d) = 1)
    (ha' : dist a (z + ((2*i+1:ℕ):ℂ)*d) = 1)
    (hb : dist b (z + ((2*j:ℕ):ℂ)*d) = 1)
    (hb' : dist b (z + ((2*j+1:ℕ):ℂ)*d) = 1) :
    dist a b ^ 2 ∈ ({4,7,16,19,36,39} : Finset ℝ) := by
  obtain ⟨har, hai⟩ := blue188_coords z d hd a i ha ha'
  obtain ⟨hbr, hbi⟩ := blue188_coords z d hd b j hb hb'
  have hdif : dist a b = ‖(a-z)/d - (b-z)/d‖ := by
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, hd, div_one, dist_eq_norm]
  rw [hdif, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, har, hbr]
  have hh : (((a-z)/d).im - ((b-z)/d).im)^2 = 0 ∨
      (((a-z)/d).im - ((b-z)/d).im)^2 = 3 := by
    have he := sq_eq_sq_iff_eq_or_eq_neg.mp (hai.trans hbi.symm)
    rcases he with h | h
    · left; rw [h]; ring
    · right; rw [h]; nlinarith
  have hk : (2*(i:ℝ)+1/2-(2*(j:ℝ)+1/2))^2 = 4 ∨
        (2*(i:ℝ)+1/2-(2*(j:ℝ)+1/2))^2 = 16 ∨
        (2*(i:ℝ)+1/2-(2*(j:ℝ)+1/2))^2 = 36 := by
    interval_cases i <;> interval_cases j <;> norm_num at *
  simp only [← sq, Finset.mem_insert, Finset.mem_singleton]
  rcases hk with h|h|h <;> rcases hh with t|t <;> rw [h,t] <;> norm_num


theorem blue188_bound (z d a b c : ℂ) (hd : ‖d‖ = 1)
    (hdis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ ({a,b,c} : Finset ℂ))
    (dab : dist a b ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dac : dist a c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dbc : dist b c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ)) :
    3 ≤ ((Finset.range 8).filter (fun i : ℕ => ∀ s ∈ ({a,b,c} : Finset ℂ),
      dist s (z+(i:ℂ)*d) ≠ 1)).card := by
  classical
  let p (i : ℕ) := z + (i:ℂ)*d
  let S : Finset ℂ := {a,b,c}
  let B (s : ℂ) := (Finset.range 8).filter (fun i => dist s (p i) = 1)
  have far : ∀ s ∈ S, ∀ i j : ℕ, i+2 ≤ j → j < 8 →
       dist s (p i) = 1 → dist s (p j) = 1 → False := by
    intro s hs i j hij hj hi hj'
    have hdist : dist (p j) (p i) = ((j-i:ℕ):ℝ) := by
      rw [dist_eq_norm, show p j - p i = ((j-i:ℕ):ℂ)*d by
        rw [Nat.cast_sub (by omega : i ≤ j)]
        unfold p
        ring, norm_mul, Complex.norm_natCast, hd, mul_one]
    have htri := dist_triangle (p j) (s) (p i)
    rw [hdist, dist_comm (p j), hj', hi] at htri
    have hle : j-i ≤ 2 := by exact_mod_cast (show ((j-i:ℕ):ℝ) ≤ 2 by linarith)
    have heq : j = i+2 := by omega
    have hab : ‖(p j - s) - (p i - s)‖ = 2 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hdist, show j-i = 2 by omega]
      norm_num
    have hpj : ‖p j - s‖ = 1 := by rw [← dist_eq_norm, dist_comm, hj']
    have hpi : ‖p i - s‖ = 1 := by rw [← dist_eq_norm, dist_comm, hi]
    have hpar : ∀ a c : ℂ, ‖a+c‖^2 + ‖a-c‖^2 = 2*‖a‖^2 + 2*‖c‖^2 := by
      intro a c
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    have H := hpar (p j - s) (p i - s)
    rw [hab, hpj, hpi] at H
    have hzero : (p j - s) + (p i - s) = 0 := by
      apply norm_eq_zero.mp
      nlinarith
    rw [heq] at hzero
    have hmid : z + ((i+1:ℕ):ℂ)*d = s := by
      unfold p at hzero
      push_cast at hzero ⊢
      linear_combination (norm := ring) hzero / 2
    exact hdis (i+1) (by omega) (hmid.symm ▸ hs)

  have pair : ∀ s ∈ S, 2 ≤ (B s).card →
      ∃ i : ℕ, i < 7 ∧ B s = {i,i+1} ∧ dist s (p i) = 1 ∧ dist s (p (i+1)) = 1 := by
    intro s hs h
    obtain ⟨i,hii,j,hjj,hij⟩ := Finset.one_lt_card.mp h
    wlog hlt : i < j generalizing i j
    · exact this j hjj i hii hij.symm (by omega)
    obtain ⟨hi,hei⟩ := Finset.mem_filter.mp hii
    obtain ⟨hj,hej⟩ := Finset.mem_filter.mp hjj
    rw [Finset.mem_range] at hi hj
    have hh : j = i+1 := by
      by_contra hne
      exact far s hs i j (by omega) hj hei hej
    subst j
    refine ⟨i,by omega,?_,hei,hej⟩
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      obtain ⟨hk',hek⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hk'
      by_cases hki : k < i
      · exact (far s hs k (i+1) (by omega) hj hek hej).elim
      by_cases hik : i+1 < k
      · exact (far s hs i k (by omega) hk' hei hek).elim
      omega
    · rintro (rfl|rfl)
      · exact hii
      · exact hjj
  have small : ∀ s ∈ S, (B s).card ≤ 2 := by
    intro s hs
    by_cases h : 2 ≤ (B s).card
    · obtain ⟨i,_,he,_⟩ := pair s hs h
      rw [he]
      simp
    · omega
  have hdiff : ∀ x y : ℂ, dist x y ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ) →
      ∀ i j : ℕ, i < 7 → j < 7 → dist x (p i) = 1 → dist x (p (i+1)) = 1 →
         dist y (p j) = 1 → dist y (p (j+1)) = 1 → i%2 = j%2 → i = j := by
    intro x y hxy i j hi hj hxi hxi' hyj hyj' hmod
    by_contra hn
    have split : ∀ k : ℕ, k%2=i%2 → ∀ t : ℕ,
        p (k+t) = z+((i%2:ℕ):ℂ)*d + ((2*(k/2)+t:ℕ):ℂ)*d := by
      intro k hk t
      have he : k+t = i%2+(2*(k/2)+t) := by omega
      unfold p
      rw [he,Nat.cast_add]
      ring
    apply hxy
    apply blue188_dist (z+((i%2:ℕ):ℂ)*d) d x y hd (i/2) (j/2) (by omega) (by omega) (by omega)
    · have he := split i rfl 0; simp only [Nat.add_zero] at he; rw [← he]; exact hxi
    · rw [← split i rfl 1]; exact hxi'
    · have he := split j hmod.symm 0; simp only [Nat.add_zero] at he; rw [← he]; exact hyj
    · rw [← split j hmod.symm 1]; exact hyj'
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  have hc : c ∈ S := by simp [S]
  have ca := small a ha
  have cb := small b hb
  have cc := small c hc
  have hu : (B a ∪ B b ∪ B c).card ≤ 5 := by
    have hf := Finset.card_union_le (B a ∪ B b) (B c)
    have hg := Finset.card_union_le (B a) (B b)
    by_contra hn
    obtain ⟨i,hi,ei,hxi,hxi'⟩ := pair a ha (by omega)
    obtain ⟨j,hj,ej,hyj,hyj'⟩ := pair b hb (by omega)
    obtain ⟨k,hk,ek,hzk,hzk'⟩ := pair c hc (by omega)
    rcases (show i%2=j%2 ∨ i%2=k%2 ∨ j%2=k%2 by omega) with h|h|h
    · have he : B a = B b := by rw [ei,ej,hdiff a b dab i j hi hj hxi hxi' hyj hyj' h]
      rw [he,Finset.union_idempotent] at hn
      exact hn ((Finset.card_union_le _ _).trans (by omega))
    · have he : B a = B c := by rw [ei,ek,hdiff a c dac i k hi hk hxi hxi' hzk hzk' h]
      rw [← he,Finset.union_comm (B a) (B b),Finset.union_assoc,Finset.union_idempotent] at hn
      exact hn ((Finset.card_union_le _ _).trans (by omega))
    · have he : B b = B c := by rw [ej,ek,hdiff b c dbc j k hj hk hyj hyj' hzk hzk' h]
      rw [← he,Finset.union_assoc,Finset.union_idempotent] at hn
      exact hn ((Finset.card_union_le _ _).trans (by omega))
  let T := (Finset.range 8).filter (fun i => ∀ s ∈ S, dist s (p i) ≠ 1)
  have hall : Finset.range 8 ⊆ B a ∪ B b ∪ B c ∪ T := by
    intro i hi
    by_cases h : ∀ s ∈ S, dist s (p i) ≠ 1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    push Not at h
    obtain ⟨s,hs,he⟩ := h
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hs
    apply Finset.mem_union_left
    rcases hs with rfl|rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,he⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,he⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,he⟩)
  have hm := (Finset.card_le_card hall).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hm
  change 3 ≤ T.card
  omega

namespace ThreeRows

open Finset

def Grid (A : Finset ℂ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ n : ℕ, dist x y = n

def Row (A : Finset ℂ) : Prop :=
  Grid A ∧ A.card = 3 ∧ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧
    ∀ u : ℂ, dist u x = 1 → dist u y = 1 → u ∈ A

lemma mid {a b u : ℂ} (ha : dist u a = 1) (hb : dist u b = 1)
    (hab : dist a b = 2) : 2*u = a+b := by
  have hpar : ∀ x y : ℂ, ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
    intro x y
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have h := hpar (u-a) (u-b)
  rw [show u-a-(u-b)=b-a by ring, ←dist_eq_norm, ←dist_eq_norm, ←dist_eq_norm,
    ha,hb,dist_comm b a,hab] at h
  have h0 : u-a+(u-b)=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u-a+(u-b))])
  linear_combination h0

theorem row_of_free (z d : ℂ) (hd : ‖d‖ = 1) (U : Finset ℕ) (hc : 3 ≤ U.card) :
    ∃ A : Finset ℂ, Row A ∧ A ⊆ U.image (fun i : ℕ => z+(i:ℂ)*d) := by
  classical
  let p (i : ℕ) := z+(i:ℂ)*d
  have hdist : ∀ i j : ℕ, i ≤ j → dist (p i) (p j) = ((j-i:ℕ):ℝ) := by
    intro i j hij
    rw [dist_comm, dist_eq_norm, show p j - p i = ((j-i:ℕ):ℂ)*d by
      rw [Nat.cast_sub hij]
      unfold p
      ring, norm_mul, Complex.norm_natCast, hd, mul_one]
  have hgrid : Grid (U.image p) := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rcases le_total i j with h|h
    · exact ⟨j-i,hdist i j h⟩
    · exact ⟨i-j,(dist_comm _ _).trans (hdist j i h)⟩
  have hne : ∀ i j : ℕ, i < j → p i ≠ p j := by
    intro i j hij
    apply dist_pos.mp
    rw [hdist i j hij.le]
    exact_mod_cast (show 0 < j-i by omega)
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  let i := U.min' hU
  have hi : i ∈ U := Finset.min'_mem U hU
  have h2 : 1 < (U.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp h2
  have hsort : ∃ j k : ℕ, j ∈ U ∧ k ∈ U ∧ i < j ∧ j < k := by
    obtain ⟨hj',hjU⟩ := Finset.mem_erase.mp hj
    obtain ⟨hk',hkU⟩ := Finset.mem_erase.mp hk
    have hij : i ≤ j := Finset.min'_le U j hjU
    have hik : i ≤ k := Finset.min'_le U k hkU
    rcases lt_or_gt_of_ne hjk with h|h
    · exact ⟨j,k,hjU,hkU,by omega,h⟩
    · exact ⟨k,j,hkU,hjU,by omega,h⟩
  obtain ⟨m,n,hm,hn,him,hmn⟩ := hsort
  let A : Finset ℂ := {p i,p m,p n}
  have hsub : A ⊆ U.image p := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    · exact Finset.mem_image.mpr ⟨m,hm,rfl⟩
    · exact Finset.mem_image.mpr ⟨n,hn,rfl⟩
  have hin := him.trans hmn
  refine ⟨A, ⟨fun x hx y hy => hgrid x (hsub hx) y (hsub hy), ?_, p i, by simp [A], p n,
    by simp [A], hne i n hin, ?_⟩, hsub⟩
  · simp [A,hne i m him,hne i n hin,hne m n hmn]
  intro u hu hv
  have ht := dist_triangle (p i) u (p n)
  rw [hdist i n hin.le,dist_comm (p i) u,hu,hv] at ht
  have hle : n-i ≤ 2 := by exact_mod_cast (show ((n-i:ℕ):ℝ) ≤ 2 by linarith)
  have h2' : dist (p i) (p n) = 2 := by
    rw [hdist i n hin.le,show n-i = 2 by omega]
    norm_num
  have he := mid hu hv h2'
  have hu' : u = p m := by
    have hm' : m=i+1 := by omega
    have hn' : n=i+2 := by omega
    rw [hn'] at he
    rw [hm']
    unfold p at he ⊢
    push_cast at he ⊢
    linear_combination he / 2
  simp [hu', A]

theorem blue188_row_available (a b c : ℂ) (B : Finset ℂ)
    (hline : ∃ z d : ℂ, ‖d‖=1 ∧ B=(Finset.range 8).image (fun i : ℕ => z+(i:ℂ)*d))
    (hdis : Disjoint B ({a,b,c} : Finset ℂ))
    (dab : dist a b ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dac : dist a c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dbc : dist b c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ)) :
    ∃ W : Finset ℂ, Row W ∧ W ⊆ B ∧ ∀ w ∈ W, ∀ s ∈ ({a,b,c} : Finset ℂ), dist w s ≠ 1 := by
  classical
  obtain ⟨z,d,hd,rfl⟩ := hline
  have hn : ∀ i : ℕ, i < 8 → z+(i:ℂ)*d ∉ ({a,b,c} : Finset ℂ) := by
    intro i hi hmem
    exact Finset.disjoint_left.mp hdis
      (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩) hmem
  obtain ⟨W,hw,hsub⟩ := row_of_free z d hd _ (blue188_bound z d a b c hd hn dab dac dbc)
  refine ⟨W,hw,?_,?_⟩
  · intro w h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hsub h)
    exact Finset.mem_image.mpr ⟨i,(Finset.mem_filter.mp hi).1,rfl⟩
  · intro w h s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hsub h)
    rw [dist_comm]
    exact (Finset.mem_filter.mp hi).2 s hs
#print axioms blue188_row_available
end ThreeRows