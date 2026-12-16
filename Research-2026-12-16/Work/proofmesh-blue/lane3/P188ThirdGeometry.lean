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
theorem p188_dist_pair : ∀ (a z d : ℂ), ‖d‖ = 1 → a ∉ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d) →
  ∀ r ∈ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d), dist r a = 1 →
   ∃ b ∈ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d),
     (1 < dist b a ^ 2 ∧ dist b a ^ 2 < 4) ∨ dist b a ^ 2 = 9 :=
by
  intro a z d hd hnot r hr hra
  let L := (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  have hi8 := Finset.mem_range.mp hi
  let p := z + (i:ℂ)*d
  have hstep : ∃ e : ℂ, ‖e‖ = 1 ∧ p + e ∈ L ∧ p + 2*e ∈ L := by
    by_cases h : i ≤ 3
    · refine ⟨d, hd, Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr (by omega), ?_⟩,
        Finset.mem_image.mpr ⟨i+2, Finset.mem_range.mpr (by omega), ?_⟩⟩ <;>
        unfold p <;> push_cast <;> ring
    · refine ⟨-d, by simpa using hd, Finset.mem_image.mpr ⟨i-1, Finset.mem_range.mpr (by omega), ?_⟩,
        Finset.mem_image.mpr ⟨i-2, Finset.mem_range.mpr (by omega), ?_⟩⟩
      · rw [Nat.cast_sub (by omega : 1 ≤ i)]; unfold p; norm_num; ring
      · rw [Nat.cast_sub (by omega : 2 ≤ i)]; unfold p; norm_num; ring
  obtain ⟨e, he, hu, hv⟩ := hstep
  have iden : ∀ x y : ℂ, ‖x+2*y‖^2 = 2*‖x+y‖^2 - ‖x‖^2 + 2*‖y‖^2 := by
    intro x y
    rw [show (2:ℂ)*y=y+y by ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have H : dist (p+2*e) a ^ 2 = 1 + 2 * dist (p+e) a ^ 2 := by
    have hp : ‖p-a‖ = 1 := by rw [← dist_eq_norm]; exact hra
    rw [dist_eq_norm, dist_eq_norm, show p+2*e-a=p-a+2*e by ring, show p+e-a=p-a+e by ring,
      iden, hp, he]
    ring
  have hpos : 0 < dist (p+e) a := dist_pos.mpr (by intro h; exact hnot (h ▸ hu))
  have hle : dist (p+e) a ≤ 2 := by
    have h := dist_triangle (p+e) p a
    rw [dist_eq_norm (p+e) p, add_sub_cancel_left, he, show dist p a = 1 from hra] at h
    linarith
  by_cases h : dist (p+e) a ^ 2 ≤ 1
  · exact ⟨p+2*e,hv,.inl ⟨by nlinarith,by nlinarith⟩⟩
  by_cases g : dist (p+e) a ^ 2 < 4
  · exact ⟨p+e,hu,.inl ⟨lt_of_not_ge h,g⟩⟩
  exact ⟨p+2*e,hv,.inr (by nlinarith)⟩
#print axioms p188_dist_pair
theorem p188_geom_third (hcert : ∀ x y u v : ℝ, ((1 < (x-u)^2+(y-v)^2 ∧ (x-u)^2+(y-v)^2 < 4) ∨ (x-u)^2+(y-v)^2 = 9) →
  ∃ i : ℕ, i < 8 ∧ (x-(i:ℝ))^2+y^2 ∉ ({1,4,7,16,19,36,39} : Finset ℝ) ∧
    (u-(i:ℝ))^2+v^2 ∉ ({1,4,7,16,19,36,39} : Finset ℝ)) (z d a b : ℂ) (hd : ‖d‖ = 1)
    (hab : (1 < dist b a ^ 2 ∧ dist b a ^ 2 < 4) ∨ dist b a ^ 2 = 9) :
    ∃ c ∈ (Finset.range 8).image (fun i : ℕ => z + (i:ℂ)*d),
      dist b c ^ 2 ∉ ({1,4,7,16,19,36,39} : Finset ℝ) ∧
      dist a c ^ 2 ∉ ({1,4,7,16,19,36,39} : Finset ℝ) := by
  let f := fun x : ℂ => (x-z)/d
  have hd' : d ≠ 0 := by intro he; simp [he] at hd
  have hdist : ∀ x y : ℂ, dist x y ^ 2 = ((f x).re-(f y).re)^2+((f x).im-(f y).im)^2 := by
    intro x y
    have e : dist x y = ‖f x - f y‖ := by
      unfold f
      rw [← sub_div, sub_sub_sub_cancel_right, norm_div, hd, div_one, dist_eq_norm]
    rw [e, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hdist] at hab
  obtain ⟨i, hi, hx, hy⟩ := hcert (f b).re (f b).im (f a).re (f a).im hab
  have hval : f (z+(i:ℂ)*d) = (i:ℂ) := by
    unfold f
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hd']
  refine ⟨_, Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,?_⟩
  rw [hdist, hdist, hval]
  simpa using And.intro hx hy
#print axioms p188_geom_third

