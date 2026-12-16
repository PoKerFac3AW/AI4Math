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


theorem blue188_gap_sources (z d a b c : ℂ) (hd : ‖d‖ = 1)
    (hdis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ ({a,b,c} : Finset ℂ))
    (dab : dist a b ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dac : dist a c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ))
    (dbc : dist b c ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ)) :
    let V := (Finset.range 8).filter (fun i : ℕ => ∀ s ∈ ({a,b,c} : Finset ℂ),
      dist s (z+(i:ℂ)*d) ≠ 1)
    V.card ≤ 3 → ∃ i j : ℕ, i < 7 ∧ j < 7 ∧
      (i+3=j ∨ i+5=j ∨ j+3=i ∨ j+5=i) ∧
      ∀ k ∈ V, k ≠ i ∧ k ≠ i+1 ∧ k ≠ j ∧ k ≠ j+1 := by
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
  intro V hV
  change T.card ≤ 3 at hV
  have hlarge : 5 ≤ (B a ∪ B b ∪ B c).card := by omega
  have hex : 4 ≤ (B a ∪ B b).card ∨ 4 ≤ (B a ∪ B c).card ∨ 4 ≤ (B b ∪ B c).card := by
    have hlow := Finset.card_union_le (B a) (B b ∪ B c)
    rw [← Finset.union_assoc] at hlow
    have he := Finset.card_union_add_card_inter (B a ∪ B b) (B a ∪ B c)
    have hf : (B a ∪ B b) ∪ (B a ∪ B c) = B a ∪ B b ∪ B c := by
      ext k
      simp only [Finset.mem_union]
      tauto
    rw [hf] at he
    have hsub : B a ⊆ (B a ∪ B b) ∩ (B a ∪ B c) := by
      intro k hk
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hk,Finset.mem_union_left _ hk⟩
    have hh := Finset.card_le_card hsub
    omega
  have hex' : ∃ x ∈ S, ∃ y ∈ S, dist x y ^ 2 ∉ ({4,7,16,19,36,39} : Finset ℝ) ∧
      4 ≤ (B x ∪ B y).card := by
    rcases hex with h|h|h
    · exact ⟨a,ha,b,hb,dab,h⟩
    · exact ⟨a,ha,c,hc,dac,h⟩
    · exact ⟨b,hb,c,hc,dbc,h⟩
  obtain ⟨x,hx,y,hy,hxy,hfour⟩ := hex'
  have cl := small x hx
  have cr := small y hy
  have hcard := Finset.card_union_add_card_inter (B x) (B y)
  obtain ⟨i,hi,ei,hxi,hxi'⟩ := pair x hx (by omega)
  obtain ⟨j,hj,ej,hyj,hyj'⟩ := pair y hy (by omega)
  have hsep : i+2 ≤ j ∨ j+2 ≤ i := by
    by_contra hn
    have hmeet : (B x ∩ B y).Nonempty := by
      rw [ei,ej]
      refine ⟨max i j, ?_⟩
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      omega
    have ht := Finset.card_pos.mpr hmeet
    omega
  have hpar : i%2 ≠ j%2 := by
    intro hh
    have he := hdiff x y hxy i j hi hj hxi hxi' hyj hyj' hh
    omega
  refine ⟨i,j,hi,hj,by omega,?_⟩
  intro k hk
  have hgood : ∀ s ∈ S, dist s (p k) ≠ 1 := (Finset.mem_filter.mp hk).2
  exact ⟨fun he => hgood x hx (he.symm ▸ hxi),
    fun he => hgood x hx (he.symm ▸ hxi'),fun he => hgood y hy (he.symm ▸ hyj),
    fun he => hgood y hy (he.symm ▸ hyj')⟩
#print axioms blue188_gap_sources