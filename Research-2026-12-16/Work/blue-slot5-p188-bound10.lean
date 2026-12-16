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
import Mathlib.Tactic.Tauto
theorem blue188_gen_coords (z d : ℂ) (hd : ‖d‖ = 1) (s : ℂ) (i : ℕ)
    (ha : dist s (z + ((i:ℕ):ℂ)*d) = 1)
    (hb : dist s (z + ((i+1:ℕ):ℂ)*d) = 1) :
    ((s - z) / d).re = (i:ℝ)+1/2 ∧ ((s-z)/d).im ^ 2 = 3/4 := by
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
  have hre : ((s-z)/d).re = (i:ℝ)+1/2 := by nlinarith
  rw [hre] at h0
  exact ⟨hre, by nlinarith⟩

theorem blue188_gen_dist (z d a b : ℂ) (hd : ‖d‖ = 1) (i j : ℕ) (hi : i < 7) (hj : j < 7)
    (hne : i+2 ≤ j ∨ j+2 ≤ i)
    (ha : dist a (z + ((i:ℕ):ℂ)*d) = 1)
    (ha' : dist a (z + ((i+1:ℕ):ℂ)*d) = 1)
    (hb : dist b (z + ((j:ℕ):ℂ)*d) = 1)
    (hb' : dist b (z + ((j+1:ℕ):ℂ)*d) = 1) :
    dist a b ^ 2 ∈ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ) := by
  obtain ⟨har, hai⟩ := blue188_gen_coords z d hd a i ha ha'
  obtain ⟨hbr, hbi⟩ := blue188_gen_coords z d hd b j hb hb'
  have hdif : dist a b = ‖(a-z)/d - (b-z)/d‖ := by
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, hd, div_one, dist_eq_norm]
  rw [hdif, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, har, hbr]
  have hh : (((a-z)/d).im - ((b-z)/d).im)^2 = 0 ∨
      (((a-z)/d).im - ((b-z)/d).im)^2 = 3 := by
    have he := sq_eq_sq_iff_eq_or_eq_neg.mp (hai.trans hbi.symm)
    rcases he with h | h
    · left; rw [h]; ring
    · right; rw [h]; nlinarith
  have hk : ((i:ℝ)+1/2-((j:ℝ)+1/2))^2 = 4 ∨
        ((i:ℝ)+1/2-((j:ℝ)+1/2))^2 = 9 ∨
        ((i:ℝ)+1/2-((j:ℝ)+1/2))^2 = 16 ∨
        ((i:ℝ)+1/2-((j:ℝ)+1/2))^2 = 25 ∨
        ((i:ℝ)+1/2-((j:ℝ)+1/2))^2 = 36 := by
    have he : (i:ℤ)-j = -6 ∨ (i:ℤ)-j = -5 ∨ (i:ℤ)-j = -4 ∨
        (i:ℤ)-j = -3 ∨ (i:ℤ)-j = -2 ∨ (i:ℤ)-j = 2 ∨ (i:ℤ)-j = 3 ∨
        (i:ℤ)-j = 4 ∨ (i:ℤ)-j = 5 ∨ (i:ℤ)-j = 6 := by omega
    rw [show (i:ℝ)+1/2-((j:ℝ)+1/2) = (((i:ℤ)-j : ℤ) : ℝ) by push_cast; ring]
    rcases he with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num
  simp only [← sq, Finset.mem_insert, Finset.mem_singleton]
  rcases hk with h|h|h|h|h <;> rcases hh with t|t <;> rw [h,t] <;> norm_num



theorem blue188_bound10 (z d a b c : ℂ) (hd : ‖d‖ = 1)
    (hdis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ ({a,b,c} : Finset ℂ))
    (dab : dist a b ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ))
    (dac : dist a c ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ))
    (dbc : dist b c ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ)) :
    4 ≤ ((Finset.range 8).filter (fun i : ℕ => ∀ s ∈ ({a,b,c} : Finset ℂ),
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
  have pair_small : ∀ x ∈ S, ∀ y ∈ S, dist x y ^ 2 ∉ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ) →
      (B x ∪ B y).card ≤ 3 := by
    intro x hx y hy hxy
    have hx' := small x hx
    have hy' := small y hy
    have hle := Finset.card_union_le (B x) (B y)
    by_contra hn
    obtain ⟨i,hi,ei,hxi,hxi'⟩ := pair x hx (by omega)
    obtain ⟨j,hj,ej,hyj,hyj'⟩ := pair y hy (by omega)
    have hnear : ¬ (i+2 ≤ j ∨ j+2 ≤ i) :=
      fun hs => hxy (blue188_gen_dist z d x y hd i j hi hj hs hxi hxi' hyj hyj')
    have hmeet : (B x ∩ B y).Nonempty := by
      rw [ei,ej]
      refine ⟨max i j, ?_⟩
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      omega
    have ht := Finset.card_union_add_card_inter (B x) (B y)
    have hm := Finset.card_pos.mpr hmeet
    omega
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  have hc : c ∈ S := by simp [S]
  have hu : (B a ∪ B b ∪ B c).card ≤ 4 := by
    have hab := pair_small a ha b hb dab
    have hac := pair_small a ha c hc dac
    have hbc := pair_small b hb c hc dbc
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
  change 4 ≤ T.card
  omega
#print axioms blue188_bound10