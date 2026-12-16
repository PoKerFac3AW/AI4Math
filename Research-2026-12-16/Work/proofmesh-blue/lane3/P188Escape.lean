import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases

import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
theorem p188_escape : ∀ (a z d : ℂ), ‖d‖ = 1 → ∀ r ∈ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d), dist r a = 1 →
   ∃ b ∈ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d), dist b a ≠ 1 ∧ ¬ ((fun t : ℝ => t = 4 ∨ t = 7 ∨ t = 16 ∨ t = 19 ∨ t = 36 ∨ t = 39) ((dist b a)^2)) :=
by
  intro a z d hd r hr hra
  let L := (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  have hi8 := Finset.mem_range.mp hi
  let p := z + (i:ℂ)*d
  have hstep : ∃ e : ℂ, ‖e‖ = 1 ∧ p + e ∈ L ∧ p + 4*e ∈ L := by
    by_cases h : i ≤ 3
    · refine ⟨d, hd, Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr (by omega), ?_⟩,
        Finset.mem_image.mpr ⟨i+4, Finset.mem_range.mpr (by omega), ?_⟩⟩ <;>
        unfold p <;> push_cast <;> ring
    · refine ⟨-d, by simpa using hd, Finset.mem_image.mpr ⟨i-1, Finset.mem_range.mpr (by omega), ?_⟩,
        Finset.mem_image.mpr ⟨i-4, Finset.mem_range.mpr (by omega), ?_⟩⟩
      · rw [Nat.cast_sub (by omega : 1 ≤ i)]; unfold p; norm_num; ring
      · rw [Nat.cast_sub (by omega : 4 ≤ i)]; unfold p; norm_num; ring
  obtain ⟨e, he, hu, hv⟩ := hstep
  have iden : ∀ x y : ℂ, ‖x+4*y‖^2 = 4*‖x+y‖^2 - 3*‖x‖^2 + 12*‖y‖^2 := by
    intro x y
    rw [show (4:ℂ)*y=y+y+y+y by ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have H : dist (p+4*e) a ^ 2 = 9 + 4 * dist (p+e) a ^ 2 := by
    have hp : ‖p-a‖ = 1 := by rw [← dist_eq_norm]; exact hra
    rw [dist_eq_norm, dist_eq_norm, show p+4*e-a=p-a+4*e by ring, show p+e-a=p-a+e by ring,
      iden, hp, he]
    ring
  let D := fun t : ℝ => t = 4 ∨ t = 7 ∨ t = 16 ∨ t = 19 ∨ t = 36 ∨ t = 39
  by_cases h : dist (p+e) a = 1 ∨ D (dist (p+e) a ^ 2)
  · refine ⟨p+4*e, hv, ?_, ?_⟩
    · intro h1
      rw [h1] at H
      nlinarith [sq_nonneg (dist (p+e) a)]
    · change ¬ D (dist (p+4*e) a ^ 2)
      rw [H]
      unfold D at *
      rcases h with h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  · exact ⟨p+e, hu, fun h1 => h (.inl h1), fun h2 => h (.inr h2)⟩
#print axioms p188_escape
