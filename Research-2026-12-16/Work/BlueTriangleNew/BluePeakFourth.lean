import Mathlib

namespace BluePeakFourth

noncomputable def detector (d : ℝ) : ℝ :=
  2*((1:ℝ)/3 + max 1 (2/(3*(1-4*d))))/(1-d)

theorem poly (d : ℝ) (_h0 : 1/12 ≤ d) (h1 : d ≤ 1/8) :
    1/2 ≤ 12-170*d+696*d^2-576*d^3 := by
  have h : 0 ≤ 1/8-d := by linarith
  nlinarith only [h, sq_nonneg (1/8-d), pow_nonneg h 3]

theorem room (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1/8) :
    (5-24*d)*(2+detector d) < 24*(1-4*d) := by
  have hp : 0 < 1-4*d := by linarith
  have hq : 0 < 1-d := by linarith
  have h2 : 0 < 3*(1-4*d) := by positivity
  unfold detector
  by_cases h : d ≤ 1/12
  · have he : 2/(3*(1-4*d)) ≤ 1 := (div_le_iff₀ h2).mpr (by linarith)
    rw [max_eq_left he]
    field_simp
    nlinarith
  · have he : 1 ≤ 2/(3*(1-4*d)) := (le_div_iff₀ h2).mpr (by linarith)
    rw [max_eq_right he]
    have ho := poly d (by linarith) h1
    have hx : 0 < 1-d*4 := by linarith
    field_simp [hx.ne']
    nlinarith

theorem high_test (d s : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1/8)
    (hs : 2/(2+detector d) ≤ s) :
    1-d+(2*d-1/2)*s < 19/24 := by
  have hq : 0 < 1-d := by linarith
  have hp : 0 < 2+detector d := by
    unfold detector
    positivity
  have hm : 0 < 1-4*d := by linarith
  have h2 := (div_le_iff₀ hp).mp hs
  have hr := room d h0 h1
  apply lt_of_mul_lt_mul_right _ hp.le
  nlinarith only [hr, mul_le_mul_of_nonneg_left h2 hm.le]

theorem mid_test (b s : ℝ) (h0 : 4/5 ≤ b) (h1 : b ≤ 7/8)
    (hs : 1/3 ≤ s) :
    b+(3/2-2*b)*s ≤ 19/24 := by
  nlinarith

theorem low_test (b s : ℝ) (_h0 : 1/2 ≤ b) (h1 : b ≤ 4/5)
    (hs : 0.27 ≤ s) (ht : s ≤ 5/12) :
    b+(7/3*(1-b)-1/2)*s ≤ 0.791 := by
  have hh : 0 ≤ 1-7/3*s := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

#print axioms room
#print axioms high_test
#print axioms mid_test
#print axioms low_test
end BluePeakFourth
