import PetrowYoungBluePowerfulBurgess
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.OfFn
open Finset Polynomial
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 900000
/-- An additive surjection preserves vanishing of complete translated sums.
No choice of a particular transversal enters the estimate. -/
lemma sum_pull_zero {A B:Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    (E:A→+B) (hE:Function.Surjective E) (f:B→ℂ) (h:∑ y:B,f y=0) (c:B):
    (∑ x:A,f (E x+c))=0:=by
  have sh (y:B):(∑ x:A,f (E x+c+y))=∑ x:A,f (E x+c):=by
    obtain ⟨z,rfl⟩:=hE y
    have hh:=Equiv.sum_comp (Equiv.addRight z) (fun x=>f (E x+c))
    simpa only [Equiv.coe_addRight,map_add,add_right_comm] using hh
  have hy (x:A):(∑ y:B,f (E x+c+y))=0:=by
    rw [←h];exact Equiv.sum_comp (Equiv.addLeft (E x+c)) f
  have total:(∑ y:B,∑ x:A,f (E x+c+y))=0:=by rw [sum_comm];simp_rw [hy];simp
  simp_rw [sh] at total
  simp only [sum_const,card_univ,nsmul_eq_mul] at total
  exact (mul_eq_zero.mp total).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
def lowEval {k:ℕ} (d:ℕ) (z:Fin k→F) : (Fin d→F) →+ (Fin k→F) where
  toFun u i:=(ofFn d u).eval (z i)
  map_zero':=by ext i;simp
  map_add' u v:=by ext i;simp

lemma eval_surjective {k d:ℕ} (hkd:k≤d) (hd:0<d) (z:Fin k→F) (hz:Function.Injective z):
    Function.Surjective (lowEval d z):=by
  intro w
  let P:=Lagrange.interpolate univ z w
  have hp:P.degree<(k:ℕ):=by simpa only [card_univ,Fintype.card_fin] using Lagrange.degree_interpolate_lt w (s:=univ) hz.injOn
  have hD:P.natDegree<d:=by
    by_cases h:P=0
    · simpa [h] using hd
    · exact (natDegree_lt_iff_degree_lt h).mpr (hp.trans_le (by exact_mod_cast hkd))
  refine ⟨toFn d P,?_⟩
  ext i
  change (ofFn d (toFn d P)).eval (z i)=w i
  rw [ofFn_comp_toFn_eq_id_of_natDegree_lt hD]
  exact Lagrange.eval_interpolate_at_node w hz.injOn (mem_univ _)

def lcoeff {k:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ) (d:ℕ):ℂ:=
  ∑ u:Fin d→F,∏ i:Fin k,ξ i ((X^d+ofFn d u).eval (z i))

/-- For a split divisor of k points with at least one nontrivial local
character, the Euler L-series has zero coefficients from degree k on. -/
theorem high_coeff_zero {k d:ℕ} (hkd:k≤d) (z:Fin k→F) (hz:Function.Injective z)
    (ξ:Fin k→MulChar F ℂ) (hn:∃i,ξ i≠1):lcoeff z ξ d=0:=by
  obtain ⟨i,hi⟩:=hn
  let f (y:Fin k→F):=∏ j:Fin k,ξ j (y j)
  have hf:(∑ y:Fin k→F,f y)=0:=by
    dsimp only [f]
    rw [←Fintype.prod_sum]
    exact prod_eq_zero (mem_univ i) (MulChar.sum_eq_zero_of_ne_one hi)
  have hd:0<d:=by have := i.isLt;omega
  have h:=sum_pull_zero (lowEval d z) (eval_surjective hkd hd z hz) f hf (fun i=>z i^d)
  simpa only [lcoeff,f,lowEval,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.add_apply,eval_add,eval_pow,eval_X,add_comm] using h
end
end PetrowYoungField
#print axioms PetrowYoungField.high_coeff_zero