import Mathlib
open Finset
namespace BlueEndpointBudget
noncomputable section

/-- Exact choice R = L^4 / x^2 where x^4 = r L^4. -/
theorem balance (L r x : ℝ) (hl : 0 < L) (hx : 0 < x) (e : x^4 = r*L^4) :
    let R := L^4/x^2
    R*r = x^2 ∧ L^2/Real.sqrt R = x := by
  dsimp
  constructor
  · field_simp
    linarith
  · rw [Real.sqrt_div (by positivity),show L^4=(L^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hx.le]
    field_simp

lemma geom (q : ℝ) (hq : 0 ≤ q) (h : q < 1) (n : ℕ) :
    ∑ i ∈ range n, q^i ≤ 1/(1-q) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-q),show 1-q= -(q-1) by ring,mul_neg,geom_sum_mul]
  linarith [pow_nonneg hq n]

theorem full_layers (K L C q : ℝ) (hk : 0 ≤ K) (hl : 0 ≤ L) (hc : 0 ≤ C)
    (hq : 0 ≤ q) (hu : q < 1) (J : ℕ) (width : ℕ → ℕ)
    (S : ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ j < J, (width j : ℝ) ≤ C*L)
    (hs : ∀ j < J, ∑ i ∈ range (width j), w j i ≤ C*q^j)
    (hb : ∀ j < J, ∀ i < width j, |S j i| ≤ K*(q^j + L*w j i)) :
    (∑ j ∈ range J, ∑ i ∈ range (width j), |S j i|) ≤ 2*K*C*L/(1-q) := by
  calc
    _ ≤ ∑ j ∈ range J, 2*K*C*L*q^j := by
      refine sum_le_sum fun j hj => ?_
      have a := mem_range.mp hj
      apply (sum_le_sum fun i hi => hb j a i (mem_range.mp hi)).trans
      rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
      have d := mul_le_mul_of_nonneg_right (hw j a) (pow_nonneg hq j)
      have f := mul_le_mul_of_nonneg_left (hs j a) hl
      apply le_trans (mul_le_mul_of_nonneg_left (add_le_add d f) hk)
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (geom q hq hu J) (by positivity : 0 ≤ 2*K*C*L)).trans
      exact le_of_eq (by ring)

end
end BlueEndpointBudget
#print axioms BlueEndpointBudget.balance
#print axioms BlueEndpointBudget.full_layers
