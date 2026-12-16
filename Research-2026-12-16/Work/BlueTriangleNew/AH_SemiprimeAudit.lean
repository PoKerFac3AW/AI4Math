import Mathlib
open MeasureTheory
namespace AH_SemiprimeAudit
theorem kernel (u v : ℝ) (h : 0 < u+v) :
    2*u*v*(2/(u+v)*(1+((v-u)/(u+v))^2+((v-u)/(u+v))^4)) =
    (u+v)*(1-((v-u)/(u+v))^6) := by
  field_simp
  ring

theorem envelope (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) :
    1-x ≤ 1-x^6 ∧ 1-x^6 ≤ 1 := by
  constructor
  · have h5 : x^5 ≤ 1 := pow_le_one₀ hx h
    nlinarith [mul_le_mul_of_nonneg_left h5 hx]
  · linarith [show 0 ≤ x^6 by positivity]

theorem integral :
    (∫ u : ℝ in (0:ℝ)..1, 2*u*(1+(1-u)^2+(1-u)^4)) = 37/30 := by
  let F := fun u : ℝ => 3*u^2-4*u^3+(7/2)*u^4-(8/5)*u^5+u^6/3
  have dh (u : ℝ) (_ : u ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt F (2*u*(1+(1-u)^2+(1-u)^4)) u := by
    unfold F
    convert ((((((hasDerivAt_id' u).pow 2).const_mul 3).sub
      (((hasDerivAt_id' u).pow 3).const_mul 4)).add
      (((hasDerivAt_id' u).pow 4).const_mul (7/2))).sub
      (((hasDerivAt_id' u).pow 5).const_mul (8/5))).add
      (((hasDerivAt_id' u).pow 6).div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dh
    ((by fun_prop : Continuous (fun u : ℝ => 2*u*(1+(1-u)^2+(1-u)^4))).intervalIntegrable 0 1)]
  norm_num [F]

theorem margin (total projected : ℝ)
    (ht : |total+1| ≤ 1/100) (hp : |projected+37/30| ≤ 1/100) :
    1/5 < total-projected := by
  linarith [(abs_le.mp ht).1, (abs_le.mp hp).2]
#print axioms kernel
#print axioms envelope
#print axioms integral
#print axioms margin
end AH_SemiprimeAudit
