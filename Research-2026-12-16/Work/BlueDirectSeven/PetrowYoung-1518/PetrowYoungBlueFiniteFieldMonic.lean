import PetrowYoungBlueFiniteFieldOrbit
import Mathlib.RingTheory.Polynomial.Basic
open Finset Polynomial Algebra Module
open scoped Classical IntermediateField
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 900000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
abbrev Monics (F:Type*) [Field F] (n:ℕ):= {P:F[X]//P.Monic ∧ P.natDegree=n}
def monicsEquiv (d:ℕ):Monics F d≃(Fin d→F):=(monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv
noncomputable instance (d:ℕ):Fintype (Monics F d):=Fintype.ofEquiv (Fin d→F) (monicsEquiv d).symm

lemma as_monic_sum {k:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ) (d:ℕ):
    lcoeff z ξ d=∑ P:Monics F d,value z ξ P.val:=by
  have he (u:Fin d→F):((monicsEquiv d).symm u).val=X^d+ofFn d u:=by
    rw [ofFn_eq_sum_monomial];rfl
  rw [←(monicsEquiv d).symm.sum_comp (fun P=>value z ξ P.val)]
  simp only [he,lcoeff,value]
lemma value_mul {k:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ) (P Q:F[X]):
    value z ξ (P*Q)=value z ξ P*value z ξ Q:=by simp only [value,eval_mul,map_mul,prod_mul_distrib]

/-- The weight of all monic multiples of a fixed monic polynomial is an
exact multiple of an unconditioned monic coefficient; this is the finite
degree Euler-product division identity. -/
def multiplesEquiv {d e:ℕ} (P:Monics F e):
    Monics F d≃{Q:Monics F (d+e)//P.val∣Q.val}:=by
  let f (R:Monics F d):{Q:Monics F (d+e)//P.val∣Q.val}:=⟨⟨P.val*R.val,P.prop.1.mul R.prop.1,
    by rw [natDegree_mul P.prop.1.ne_zero R.prop.1.ne_zero,P.prop.2,R.prop.2,add_comm]⟩,dvd_mul_right ..⟩
  apply Equiv.ofBijective f;constructor
  · intro R S h
    have he:P.val*R.val=P.val*S.val:=congrArg (fun Q:{Q:Monics F (d+e)//P.val∣Q.val}=>Q.val.val) h
    exact Subtype.ext (mul_left_cancel₀ P.prop.1.ne_zero he)
  · rintro ⟨Q,⟨A,hA⟩⟩
    have ha:A.Monic:=by
      have e:=Q.prop.1;rw [Monic.def,hA,leadingCoeff_mul,P.prop.1.leadingCoeff,one_mul] at e;exact e
    have had:A.natDegree=d:=by
      have h:=Q.prop.2;rw [hA,natDegree_mul P.prop.1.ne_zero ha.ne_zero,P.prop.2] at h;omega
    exact ⟨⟨A,ha,had⟩,Subtype.ext (Subtype.ext hA.symm)⟩

lemma multiples_sum {k d e:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ) (P:Monics F e):
    (∑ Q:{Q:Monics F (d+e)//P.val∣Q.val},value z ξ Q.val.val)=value z ξ P.val*lcoeff z ξ d:=by
  rw [←(multiplesEquiv (d:=d) P).sum_comp (fun Q=>value z ξ Q.val.val),as_monic_sum,mul_sum]
  apply sum_congr rfl;intro A _
  exact value_mul z ξ P.val A.val

theorem field_orbit {K L:Type*} [Field K] [Field L] [Fintype K] [DecidableEq K] [Algebra K L] [FiniteDimensional K L]
    (x:L) {r:ℕ} (z:Fin r→K) (ξ:Fin r→MulChar K ℂ):
    (∏ i:Fin r,ξ i (Algebra.norm K (algebraMap K L (z i)-x)))=
      (value z ξ (minpoly K x))^(finrank K⟮x⟯ L):=by
  let P:=IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R:=K) x)
  have H:=orbit_weight (L:=L) P z ξ
  simpa only [P,IntermediateField.adjoin.powerBasis_gen,IntermediateField.minpoly_gen,IntermediateField.algebraMap_apply,IntermediateField.AdjoinSimple.coe_gen] using H
end
end PetrowYoungField
#print axioms PetrowYoungField.multiples_sum
#print axioms PetrowYoungField.field_orbit