import Mathlib
namespace BlueJointPeak

noncomputable def B : ℝ := (43 + Real.sqrt 217) / 64
noncomputable def c : ℝ := 1/2 + B/3

theorem root : 128*B^2 - 172*B + 51 = 0 := by
  unfold B
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 217 by norm_num)
  nlinarith

theorem bounds : 0.902 < B ∧ B < 0.9021 ∧ c < 0.8007 := by
  unfold c B
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 217 by norm_num)
  have h0 := Real.sqrt_nonneg 217
  have h1 : 14.728 < Real.sqrt 217 := by nlinarith
  have h2 : Real.sqrt 217 < 14.734 := by nlinarith
  constructor
  · linarith
  constructor <;> linarith

def J (x s : ℝ) : ℝ := x + (1.5-2*x)*s
noncomputable def cut (x : ℝ) : ℝ :=
  if x ≤ B then 1/3 else 8*(4*x-3)*(2*x-1)/(64*x^2-68*x+21)

theorem transition (x : ℝ) :
    J x (cut x) ≤ c := by
  unfold cut J
  split
  · unfold c
    linarith
  · rename_i h
    have hB := bounds.1
    have hC : 0.8006 < c := by unfold c; linarith
    have hC' := bounds.2.2
    have hxB : 0 ≤ x-B := by linarith
    have hp : 0 < 64*x^2-68*x+21 := by nlinarith [sq_nonneg (x-0.902)]
    have base : -64*B^3+(188-64*c)*B^2+(-147+68*c)*B+36-21*c = 0 := by
      unfold c
      linear_combination (-(2:ℝ)/3*B+1/2) * root
    have h1 : -192*B^2+2*(188-64*c)*B-147+68*c < 0 := by
      nlinarith [sq_nonneg (B-0.902), mul_nonneg
        (show 0 ≤ B-0.902 by linarith) (show 0 ≤ c-0.8006 by linarith)]
    have h2 : 188-64*c-192*B < 0 := by linarith
    have hn : -64*x^3+(188-64*c)*x^2+(-147+68*c)*x+36-21*c ≤ 0 := by
      nlinarith only [base, mul_nonpos_of_nonpos_of_nonneg h1.le hxB,
        mul_nonpos_of_nonpos_of_nonneg h2.le (sq_nonneg (x-B)),
        pow_nonneg hxB 3]
    rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ hp]
    linarith

theorem point_test (x s : ℝ) (hx : 0.8 ≤ x) (hs : cut x ≤ s) :
    J x s ≤ c := by
  apply le_trans _ (transition x)
  unfold J
  nlinarith

theorem cut_exact (x : ℝ) (hx : 0.8 ≤ x) :
    cut x = 2 / (min 4 (3*(4*x-1)/(4*(4*x-3)*(2*x-1)))+2) := by
  have hd : 0 < 4*(4*x-3)*(2*x-1) := by
    have a : 0 < 4*x-3 := by linarith
    have b : 0 < 2*x-1 := by linarith
    positivity
  have he : 128*x^2-172*x+51 = (x-B)*(128*(x+B)-172) := by
    linear_combination root
  have hf : 0 < 128*(x+B)-172 := by linarith [bounds.1]
  unfold cut
  split
  · rename_i h
    have hi : 4 ≤ 3*(4*x-1)/(4*(4*x-3)*(2*x-1)) := by
      rw [le_div_iff₀ hd]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hf.le]
    rw [min_eq_left hi]
    norm_num
  · rename_i h
    have hi : 3*(4*x-1)/(4*(4*x-3)*(2*x-1)) ≤ 4 := by
      rw [div_le_iff₀ hd]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hf.le]
    rw [min_eq_right hi]
    have hx' : 0 < 4*x-1 := by linarith
    have hq : 0 < 64*x^2-68*x+21 := by nlinarith [sq_nonneg (x-0.8)]
    have hf' : 3*(4*x-1)/(4*(4*x-3)*(2*x-1))+2 =
        (64*x^2-68*x+21)/(4*(4*x-3)*(2*x-1)) := by
      symm
      rw [add_comm (3*(4*x-1)/(4*(4*x-3)*(2*x-1))) 2, ← sub_eq_iff_eq_add, div_sub_div_same, div_eq_iff hd.ne']
      ring
    rw [hf', div_div_eq_mul_div]
    ring

#print axioms cut_exact
#print axioms bounds
#print axioms transition
#print axioms point_test
end BlueJointPeak
