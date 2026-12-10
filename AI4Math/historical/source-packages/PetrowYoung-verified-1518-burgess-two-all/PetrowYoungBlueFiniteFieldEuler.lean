import PetrowYoungBlueFiniteFieldCensus
open Finset Polynomial
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 1100000
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
/-- Formal logarithmic derivative of the marked monic Euler product,
obtained by finite incidence; no convergence or Weil estimate is assumed. -/
theorem logarithmic_derivative {k:ℕ} (z:Fin k→K) (ξ:Fin k→MulChar K ℂ) (n:ℕ):
    (∑ j∈Icc 1 n, logCoeff z ξ j*lcoeff z ξ (n-j))=(n:ℂ)*lcoeff z ξ n:=by
  classical
  let I (P:K[X]) (j:ℕ) (Q:Monics K n):ℕ:=
    if Irreducible P ∧ P.natDegree∣j ∧ P^(j/P.natDegree)∣Q.val then P.natDegree else 0
  have localterm (j:ℕ) (hj:j∈Icc 1 n) (P:K[X]) (hP:P∈flat K n):
      ((if Irreducible P ∧ P.natDegree∣j then (P.natDegree:ℂ)*value z ξ P^(j/P.natDegree) else 0)*lcoeff z ξ (n-j)) =
      ∑ Q:Monics K n,(I P j Q:ℂ)*value z ξ Q.val:=by
    by_cases hh:Irreducible P ∧ P.natDegree∣j
    · have h:=power_multiples z ξ P (mem_flat.mp hP).1 hh.2 (mem_Icc.mp hj).2
      rw [if_pos hh,mul_assoc,←h,mul_sum]
      apply sum_congr rfl;intro Q _
      by_cases hd:P^(j/P.natDegree)∣Q.val <;> simp [I,hh.1,hh.2,hd]
    · have h:(∀Q:Monics K n,¬(Irreducible P ∧ P.natDegree∣j ∧ P^(j/P.natDegree)∣Q.val)):=fun Q h=>hh ⟨h.1,h.2.1⟩
      simp [hh,I,h]
  calc
    _ = ∑ j∈Icc 1 n,∑ P∈flat K n,∑ Q:Monics K n,(I P j Q:ℂ)*value z ξ Q.val:=by
      apply sum_congr rfl;intro j hj;rw [log_flat z ξ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2,sum_mul]
      apply sum_congr rfl;intro P hP;exact localterm j hj P hP
    _ = ∑ Q:Monics K n,∑ P∈flat K n,∑ j∈Icc 1 n,(I P j Q:ℂ)*value z ξ Q.val:=by
      rw [sum_comm];conv_lhs => arg 2; intro P;rw [sum_comm]
      rw [sum_comm]
    _ = ∑ Q:Monics K n,(n:ℂ)*value z ξ Q.val:=by
      apply sum_congr rfl;intro Q _
      simp_rw [←sum_mul]
      congr 1
      have hv:(∑ P∈flat K n, ∑ j∈Icc 1 n,I P j Q)=n:=census Q
      exact_mod_cast hv
    _ = _:=by rw [as_monic_sum,mul_sum]
end
end PetrowYoungField
#print axioms PetrowYoungField.logarithmic_derivative