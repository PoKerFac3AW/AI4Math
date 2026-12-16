import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases

import Mathlib.Tactic.LinearCombination
theorem blue188_every (z d : ℂ) (S : Finset ℂ) (hd : ‖d‖ = 1)
    (hdis : ∀ i : ℕ, i < 8 → z + (i:ℂ)*d ∉ S)
    (hblock : ∀ i : ℕ, i < 8 → ∃ s ∈ S, dist s (z + (i:ℂ)*d) = 1)
    (hc : S.card ≤ 4) :
    S.card = 4 ∧ ∀ s ∈ S, ∃ i : ℕ, i < 4 ∧
      dist s (z + ((2*i:ℕ):ℂ)*d) = 1 ∧ dist s (z + ((2*i+1:ℕ):ℂ)*d) = 1 := by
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
  have heqs := Finset.eq_of_subset_of_card_le hsub (hc.trans hcard.ge)
  have which : ∀ i : ℕ, i < 8 → b i = b 0 ∨ b i = b 2 ∨ b i = b 4 ∨ b i = b 6 := by
    intro i hi
    have hm := (hb i hi).1
    rw [← heqs] at hm
    obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range] at hj
    interval_cases j <;> simp [← hj', c]
  have e7 : b 7 = b 6 := (which 7 (by decide)).resolve_left (Ne.symm (far 0 7 (by decide) (by decide))) |>.resolve_left (Ne.symm (far 2 7 (by decide) (by decide))) |>.resolve_left (Ne.symm (far 4 7 (by decide) (by decide)))
  have e5 : b 5 = b 4 := by
    rcases which 5 (by decide) with h|h|h|h
    · exact (far 0 5 (by decide) (by decide) h.symm).elim
    · exact (far 2 5 (by decide) (by decide) h.symm).elim
    · exact h
    · exact (far 5 7 (by decide) (by decide) (h.trans e7.symm)).elim
  have e3 : b 3 = b 2 := by
    rcases which 3 (by decide) with h|h|h|h
    · exact (far 0 3 (by decide) (by decide) h.symm).elim
    · exact h
    · exact (far 3 5 (by decide) (by decide) (h.trans e5.symm)).elim
    · exact (far 3 6 (by decide) (by decide) h).elim
  have e1 : b 1 = b 0 := by
    rcases which 1 (by decide) with h|h|h|h
    · exact h
    · exact (far 1 3 (by decide) (by decide) (h.trans e3.symm)).elim
    · exact (far 1 4 (by decide) (by decide) h).elim
    · exact (far 1 6 (by decide) (by decide) h).elim
  refine ⟨heqs ▸ hcard, ?_⟩
  intro s hs
  rw [← heqs] at hs
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  rw [Finset.mem_range] at hi
  unfold c
  have he : b (2*i+1) = b (2*i) := by
    interval_cases i
    · exact e1
    · exact e3
    · exact e5
    · exact e7
  refine ⟨i, hi, (hb (2*i) (by omega)).2, ?_⟩
  rw [← he]
  exact (hb (2*i+1) (by omega)).2
#print axioms blue188_every