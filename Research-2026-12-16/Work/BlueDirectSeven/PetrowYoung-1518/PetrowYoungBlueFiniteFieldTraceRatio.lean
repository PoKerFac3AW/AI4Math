import PetrowYoungBlueStepanovNorm
import PetrowYoungBlueFiniteFieldTraceLog
open Finset Polynomial PetrowYoungField
open scoped Classical
namespace PetrowYoungStepanov
noncomputable section
set_option maxHeartbeats 1050000
set_option linter.unusedSectionVars false
variable {K F:Type*} [Field K] [Fintype K] [DecidableEq K] [Field F] [Fintype F] [Algebra K F] [FiniteDimensional K F]
theorem trace_ratio (a b c d:K) (χ:MulChar K ℂ):
    logCoeff (quadNodes a b c d) (quadChars χ) (Module.finrank K F)=
      ∑ y:F,normLift χ (ratio (algebraMap K F (b-a)) (algebraMap K F (c-a)) (algebraMap K F (d-a)) y):=by
  classical
  rw [←trace_logCoeff (L:=F)]
  let A:=algebraMap K F a
  let h:= (normLift (F:=F) χ).toMonoidWithZeroHom
  let g (y:F):=ratio (algebraMap K F (b-a)) (algebraMap K F (c-a)) (algebraMap K F (d-a)) y
  change _=∑ y:F,h (g y)
  rw [←Equiv.sum_comp (Equiv.addRight A) (fun y:F=>h (g y))]
  apply sum_congr rfl;intro x _
  have eq:g (x+A)=((algebraMap K F (-a)-x)*(algebraMap K F (-b)-x))/
      ((algebraMap K F (-c)-x)*(algebraMap K F (-d)-x)):=by
    simp only [g,ratio,fpoly,hpoly,eval_mul,eval_X,eval_add,eval_C,eval_sub,map_sub,map_neg,A]
    congr 1 <;> ring
  change _=h (g (x+A));rw [eq,map_div₀,map_mul,map_mul]
  simp only [Fin.prod_univ_four,quadNodes,quadChars,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,MulChar.inv_apply_eq_inv',div_eq_mul_inv,mul_inv_rev]
  change _=(χ (Algebra.norm K (algebraMap K F (-a)-x))*χ (Algebra.norm K (algebraMap K F (-b)-x)))*
    ((χ (Algebra.norm K (algebraMap K F (-d)-x)))⁻¹*(χ (Algebra.norm K (algebraMap K F (-c)-x)))⁻¹)
  change χ _ * χ _ * χ⁻¹ (Algebra.norm K (algebraMap K F (-c)-x)) * χ⁻¹ (Algebra.norm K (algebraMap K F (-d)-x)) = _
  simp only [MulChar.inv_apply_eq_inv'];ac_rfl
end
end PetrowYoungStepanov
#print axioms PetrowYoungStepanov.trace_ratio