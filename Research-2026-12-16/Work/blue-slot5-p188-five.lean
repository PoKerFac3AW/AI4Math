import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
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

theorem blue188_five (z d : ℂ) (S : Finset ℂ) (hd : ‖d‖ = 1)
    (hdis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ S)
    (hblock : ∀ i : ℕ, i < 8 → ∃ s ∈ S, dist s (z + (i:ℂ)*d) = 1)
    (hc : S.card ≤ 5) :
    ∃ (b : ℕ → ℂ) (I : Finset ℕ),
      (∀ i : ℕ, i < 8 → b i ∈ S ∧ dist (b i) (z + (i:ℂ)*d) = 1) ∧
      I = (Finset.range 7).filter (fun i => b i = b (i+1)) ∧
      I.card + ((Finset.range 8).image b).card = 8 ∧
      3 ≤ I.card ∧ I.card ≤ 4 ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (i+2 ≤ j ∨ j+2 ≤ i) ∧ b i ≠ b j ∧
        dist (b i) (b j) ^ 2 ∈ ({4,7,9,12,16,19,25,28,36,39} : Finset ℝ) := by
  classical
  let p (i : ℕ) := z + (i:ℂ)*d
  have hsel : ∀ i : ℕ, ∃ s : ℂ, i < 8 → s ∈ S ∧ dist s (p i) = 1 := by
    intro i
    by_cases hi : i < 8
    · obtain ⟨s, hs, hd'⟩ := hblock i hi
      exact ⟨s, fun _ => ⟨hs, hd'⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose b hb using hsel
  have far : ∀ i j : ℕ, i+2 ≤ j → j < 8 → b i ≠ b j := by
    intro i j hij hj he
    have hi := hb i (by omega)
    have hj' := (hb j hj).2
    rw [← he] at hj'
    have hdist : dist (p j) (p i) = ((j-i:ℕ):ℝ) := by
      rw [dist_eq_norm, show p j - p i = ((j-i:ℕ):ℂ)*d by
        rw [Nat.cast_sub (by omega : i ≤ j)]
        unfold p
        ring, norm_mul, Complex.norm_natCast, hd, mul_one]
    have htri := dist_triangle (p j) (b i) (p i)
    rw [hdist, dist_comm (p j), hj', hi.2] at htri
    have hle : j-i ≤ 2 := by exact_mod_cast (show ((j-i:ℕ):ℝ) ≤ 2 by linarith)
    have heq : j = i+2 := by omega
    have hab : ‖(p j - b i) - (p i - b i)‖ = 2 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hdist, show j-i = 2 by omega]
      norm_num
    have hpj : ‖p j - b i‖ = 1 := by rw [← dist_eq_norm, dist_comm, hj']
    have hpi : ‖p i - b i‖ = 1 := by rw [← dist_eq_norm, dist_comm, hi.2]
    have hpar : ∀ a c : ℂ, ‖a+c‖^2 + ‖a-c‖^2 = 2*‖a‖^2 + 2*‖c‖^2 := by
      intro a c
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    have H := hpar (p j - b i) (p i - b i)
    rw [hab, hpj, hpi] at H
    have hzero : (p j - b i) + (p i - b i) = 0 := by
      apply norm_eq_zero.mp
      nlinarith
    rw [heq] at hzero
    have hmid : z + ((i+1:ℕ):ℂ)*d = b i := by
      unfold p at hzero
      push_cast at hzero ⊢
      linear_combination (norm := ring) hzero / 2
    exact hdis (i+1) (by omega) (hmid.symm ▸ hi.1)
  let c (i : ℕ) := b (2*i)
  have hsub : (Finset.range 4).image c ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi
    exact (hb (2*i) (by omega)).1
  have hinj : Set.InjOn c (↑(Finset.range 4) : Set ℕ) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact (far (2*i) (2*j) (by omega) (by omega) he).elim
    · exact h
    · exact (far (2*j) (2*i) (by omega) (by omega) he.symm).elim
  have hcard : ((Finset.range 4).image c).card = 4 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]

  let I := (Finset.range 7).filter (fun i => b i = b (i+1))
  have count : ∀ k : ℕ, k < 8 →
      ((Finset.range k).filter (fun i => b i = b (i+1))).card +
      ((Finset.range (k+1)).image b).card = k+1 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ih' := ih (by omega)
      have he : b (k+1) ∈ (Finset.range (k+1)).image b ↔ b k = b (k+1) := by
        constructor
        · intro h'
          obtain ⟨i,hi,hbi⟩ := Finset.mem_image.mp h'
          rw [Finset.mem_range] at hi
          have hik : i = k := by
            by_contra hne
            exact far i (k+1) (by omega) hk hbi
          exact hik ▸ hbi
        · intro h'
          exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),h'⟩
      conv_lhs =>
        lhs
        rw [Finset.range_add_one, Finset.filter_insert]
      conv_lhs =>
        rhs
        rw [Finset.range_add_one, Finset.image_insert]
      by_cases hh : b k = b (k+1)
      · rw [if_pos hh, Finset.card_insert_of_notMem (by simp), Finset.insert_eq_of_mem (he.mpr hh)]
        omega
      · rw [if_neg hh, Finset.card_insert_of_notMem (mt he.mp hh)]
        omega
  have htotal : I.card + ((Finset.range 8).image b).card = 8 := count 7 (by decide)
  have hupper : ((Finset.range 8).image b).card ≤ 5 := by
    refine (Finset.card_le_card ?_).trans hc
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (hb i (Finset.mem_range.mp hi)).1
  have hlower : 4 ≤ ((Finset.range 8).image b).card := by
    rw [← hcard]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi
    exact Finset.mem_image.mpr ⟨2*i,Finset.mem_range.mpr (by omega),rfl⟩
  refine ⟨b,I,hb,rfl,htotal,by omega,by omega,?_⟩
  intro i hi j hj hne
  obtain ⟨hi',hei⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj',hej⟩ := Finset.mem_filter.mp hj
  rw [Finset.mem_range] at hi' hj'
  have hsep : i+2 ≤ j ∨ j+2 ≤ i := by
    by_contra h
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hmid : i+1=j := by omega
      exact far i (j+1) (by omega) (by omega) (hei.trans ((congrArg b hmid).trans hej))
    · have hmid : j+1=i := by omega
      exact far j (i+1) (by omega) (by omega) (hej.trans ((congrArg b hmid).trans hei))
  refine ⟨hsep, ?_, blue188_gen_dist z d (b i) (b j) hd i j hi' hj' hsep
      (hb i (by omega)).2 (by rw [hei]; exact (hb (i+1) (by omega)).2)
      (hb j (by omega)).2 (by rw [hej]; exact (hb (j+1) (by omega)).2)⟩
  rcases hsep with h|h
  · exact far i j h (by omega)
  · exact (far j i h (by omega)).symm
#print axioms blue188_five