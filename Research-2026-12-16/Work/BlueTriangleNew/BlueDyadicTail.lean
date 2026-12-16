import Mathlib
open Finset
namespace BlueDyadicTail
noncomputable section

def V (t : ℝ) := 1 / (1+t)^2

theorem telescope_kernel (x : ℝ) (hx : 0 ≤ x) :
    min x (1/x^2) ≤ 18 * (V x - V (2*x)) := by
  have hx1 : 0 < 1+x := by linarith
  have hx2 : 0 < 1+2*x := by linarith
  have h : V x - V (2*x) = x*(2+3*x) / ((1+x)^2 * (1+2*x)^2) := by
    unfold V
    field_simp
    ring
  rw [h,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < (1+x)^2 * (1+2*x)^2)).mpr
  by_cases hs : x ≤ 1
  · have hp : (1+x)^2 * (1+2*x)^2 ≤ (2:ℝ)^2 * 3^2 :=
      mul_le_mul (pow_le_pow_left₀ hx1.le (by linarith) 2)
        (pow_le_pow_left₀ hx2.le (by linarith) 2) (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_right (min_le_left x (1/x^2)) (by positivity :
        0 ≤ (1+x)^2 * (1+2*x)^2)).trans
    apply (mul_le_mul_of_nonneg_left hp hx).trans
    nlinarith
  · have hxp : 0 < x := by linarith
    have hp : (1+x)^2 * (1+2*x)^2 ≤ (2*x)^2 * (3*x)^2 :=
      mul_le_mul (pow_le_pow_left₀ hx1.le (by linarith) 2)
        (pow_le_pow_left₀ hx2.le (by linarith) 2) (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_right (min_le_right x (1/x^2)) (by positivity :
        0 ≤ (1+x)^2 * (1+2*x)^2)).trans
    apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1/x^2)).trans
    field_simp
    nlinarith

theorem combined (W : ℝ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hw : ∀ y : ℝ, |W y| ≤ C * min |y| (1/|y|^2))
    (s : Finset ℕ) (u : ℝ) :
    |∑ j ∈ s, W ((2:ℝ)^j*u)| ≤ 18*C / (1+|u|)^2 := by
  let v : ℕ → ℝ := fun j => V |(2:ℝ)^j*u|
  have hb (j : ℕ) :
      |W ((2:ℝ)^j*u)| ≤ 18*C*(v j - v (j+1)) := by
    apply (hw _).trans
    have a := mul_le_mul_of_nonneg_left (telescope_kernel _ (abs_nonneg ((2:ℝ)^j*u))) hc
    apply a.trans
    have ee : |(2:ℝ)^(j+1)*u| = 2*|(2:ℝ)^j*u| := by
      rw [pow_succ, mul_comm ((2:ℝ)^j) 2, mul_assoc, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp only [v]
    rw [ee]
    exact le_of_eq (by ring)
  let n := s.sup id + 1
  have hs : s ⊆ range n := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (show j ≤ s.sup id from le_sup (f := id) hj))
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => abs_nonneg (W ((2:ℝ)^j*u)))).trans
  apply (sum_le_sum fun j _ => hb j).trans
  rw [← mul_sum,sum_range_sub']
  apply (mul_le_mul_of_nonneg_left (sub_le_self (v 0)
    (show 0 ≤ v n by unfold v V; positivity)) (by positivity : 0 ≤ 18*C)).trans
  simp [v,V,div_eq_mul_inv]

end
end BlueDyadicTail
#print axioms BlueDyadicTail.telescope_kernel
#print axioms BlueDyadicTail.combined
