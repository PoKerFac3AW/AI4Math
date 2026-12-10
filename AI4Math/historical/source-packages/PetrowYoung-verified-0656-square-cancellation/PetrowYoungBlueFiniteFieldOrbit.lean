import PetrowYoungBlueFiniteFieldCoeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Norm.Transitivity
open Finset Polynomial Matrix Algebra Module
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 900000

/-- Evaluation at a branch node of the monic irreducible for a generated
extension is exactly the norm of its linear displacement, with no sign. -/
theorem norm_generator_difference {K E:Type*} [Field K] [Field E] [Algebra K E]
    (pb:PowerBasis K E) (z:K):
    Algebra.norm K (algebraMap K E z-pb.gen)=(minpoly K pb.gen).eval z:=by
  classical
  rw [Algebra.norm_eq_matrix_det pb.basis,←charpoly_leftMulMatrix pb,Matrix.eval_charpoly]
  congr 1
  rw [map_sub,AlgHom.commutes]
  rfl

/-- Over a larger field the same norm gains the relative degree as a power.
This is the local Euler-factor exponent needed in the extension power sums. -/
theorem norm_tower_difference {K E L:Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional E L]
    (pb:PowerBasis K E) (z:K):
    Algebra.norm K (algebraMap K L z-algebraMap E L pb.gen)=((minpoly K pb.gen).eval z)^(finrank E L):=by
  have e:algebraMap K L z-algebraMap E L pb.gen=algebraMap E L (algebraMap K E z-pb.gen):=by
    rw [map_sub,←IsScalarTower.algebraMap_apply]
  rw [e,←Algebra.norm_norm (S:=E),Algebra.norm_algebraMap,map_pow,norm_generator_difference]

/-- Consequently the contribution of a Frobenius orbit to the twisted
character product is the corresponding irreducible-polynomial weight to
the n/f power, even when a value of a local character is zero. -/
theorem orbit_weight {K E L:Type*} [Field K] [Field E] [Field L] [Fintype K] [DecidableEq K]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional E L]
    (pb:PowerBasis K E) {r:ℕ} (z:Fin r→K) (ξ:Fin r→MulChar K ℂ):
    (∏ i:Fin r,ξ i (Algebra.norm K (algebraMap K L (z i)-algebraMap E L pb.gen)))=
      (value z ξ (minpoly K pb.gen))^(finrank E L):=by
  simp only [norm_tower_difference pb,map_pow,value,prod_pow]
end
end PetrowYoungField
#print axioms PetrowYoungField.orbit_weight