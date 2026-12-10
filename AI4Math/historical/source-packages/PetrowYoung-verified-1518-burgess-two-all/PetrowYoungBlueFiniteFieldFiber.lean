import PetrowYoungBlueFiniteFieldMonic
import Mathlib.FieldTheory.Finite.Extension
open Finset Polynomial Module Algebra
open scoped Classical IntermediateField
namespace PetrowYoungField
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {K L:Type*} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [Algebra K L] [FiniteDimensional K L]
def fiber (P:K[X]):Finset L:=univ.filter (fun x:L=>minpoly K x=P)
lemma deg_count (x:L): (minpoly K x).natDegree*finrank K⟮x⟯ L=finrank K L:=by
  rw [←IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x),Module.finrank_mul_finrank]
lemma relative_rank (x:L):finrank K⟮x⟯ L=finrank K L/(minpoly K x).natDegree:=by
  have hp:0<(minpoly K x).natDegree:=minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
  rw [←deg_count (K:=K) x,Nat.mul_div_cancel_left _ hp]

theorem fiber_card {P:K[X]} (hP:P.Monic) (hi:Irreducible P) (hd:P.natDegree∣finrank K L):
    (fiber (L:=L) P).card=P.natDegree:=by
  classical
  have sp:Splits (P.map (algebraMap K L)):=by
    have dv:=hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
    rw [Nat.card_eq_fintype_card,←Module.card_eq_pow_finrank] at dv
    have hs:= (FiniteField.isSplittingField_sub L K).splits
    apply hs.of_dvd ?_ (map_dvd _ dv)
    exact map_ne_zero (X_pow_sub_X_ne_zero Fintype.one_lt_card)
  let e:{x:L//x∈fiber (L:=L) P}≃P.rootSet L:={
    toFun:=fun x=>⟨x.val,(mem_rootSet_of_ne hi.ne_zero).mpr ((minpoly.eq_iff_aeval_eq_zero hi hP).mp ((mem_filter.mp x.prop).2.symm))⟩,
    invFun:=fun x=>⟨x.val,mem_filter.mpr ⟨mem_univ _,((minpoly.eq_iff_aeval_eq_zero hi hP).mpr ((mem_rootSet_of_ne hi.ne_zero).mp x.prop)).symm⟩⟩,
    left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  simpa only [Fintype.card_coe] using (Fintype.card_congr e).trans (card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi) sp)

theorem fiber_weight {k:ℕ} (z:Fin k→K) (ξ:Fin k→MulChar K ℂ) {P:K[X]} (hP:P.Monic) (hi:Irreducible P) (hd:P.natDegree∣finrank K L):
    (∑ x∈fiber (L:=L) P,∏ i:Fin k,ξ i (Algebra.norm K (algebraMap K L (z i)-x)))=
      (P.natDegree:ℂ)*value z ξ P^(finrank K L/P.natDegree):=by
  calc
    _ = ∑ _x∈fiber (L:=L) P,value z ξ P^(finrank K L/P.natDegree):=by
      apply sum_congr rfl;intro x hx
      rw [field_orbit,relative_rank,(mem_filter.mp hx).2]
    _ = _:=by rw [sum_const,nsmul_eq_mul,fiber_card hP hi hd]
end
end PetrowYoungField
#print axioms PetrowYoungField.fiber_weight