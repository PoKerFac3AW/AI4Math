import PetrowYoungBlueFiniteFieldRank
import Mathlib.LinearAlgebra.Dimension.Finite
open Finset Polynomial
open scoped Classical
namespace PetrowYoungStepanov
noncomputable section
set_option maxHeartbeats 1100000
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

/-- Distinct lowest Taylor degrees ensure a nonzero auxiliary polynomial,
even over extensions whose characteristic is much smaller than the degrees. -/
theorem lowest_terms (e:I→ℕ) (he:Function.Injective e) (P:I→F[X]) (hP:∀i,(P i).coeff 0≠0)
    (a:I→F) (ha:∃i,a i≠0): (∑ i:I,C (a i)*(X^(e i)*P i))≠0:=by
  classical
  let T:=univ.filter (fun i=>a i≠0)
  obtain ⟨u,hu⟩:=ha
  have hne:T.Nonempty:=⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨i,hi,hmin⟩:=exists_min_image T e hne
  have ai:a i≠0:=(mem_filter.mp hi).2
  intro h
  have hz:=congrArg (fun q:F[X]=>q.coeff (e i)) h
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow_mul',coeff_zero] at hz
  have hz' (j:I) (hj:j∈univ) (hji:j≠i):a j*(if e j≤e i then (P j).coeff (e i-e j) else 0)=0:=by
    by_cases h:a j=0
    · simp [h]
    · have hle:=hmin j (mem_filter.mpr ⟨hj,h⟩)
      have hlt:e i<e j:=lt_of_le_of_ne hle (fun h=>hji (he h).symm)
      simp [not_le.mpr hlt]
  rw [sum_eq_single i hz' (by simp)] at hz
  simp only [le_refl,ite_true,Nat.sub_self,mul_eq_zero] at hz
  exact hz.elim ai (hP i)

abbrev symbols (A B m:ℕ):=Fin A×Fin B×Fin m
def exponent {A B m:ℕ} (Q L:ℕ) (v:symbols A B m):ℕ:=v.1.val+Q*v.2.1.val+L*v.2.2.val
theorem exponents_distinct {A B m Q L:ℕ} (hQ:Q=m*L+1) (hL:0<L) (hA:A≤L):
    Function.Injective (@exponent A B m Q L):=by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ e
  change i.val+Q*j.val+L*k.val=i'.val+Q*j'.val+L*k'.val at e
  have rem (i:Fin A) (k:Fin m):i.val+L*k.val<Q:=by
    have h:=Nat.mul_le_mul_left L (show k.val+1≤m from k.isLt)
    have :=i.isLt
    nlinarith only [h,this,hA,hQ]
  have e':(i.val+L*k.val)+Q*j.val=(i'.val+L*k'.val)+Q*j'.val:=by linarith only [e]
  have div:=congrArg (fun x:ℕ=>x/Q) e'
  have pos:0<Q:=by omega
  simp only [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (rem i k),Nat.div_eq_of_lt (rem i' k'),zero_add] at div
  have e0:i.val+L*k.val=i'.val+L*k'.val:=by simpa only [div,add_left_inj] using e'
  have hdi:i.val<L:=i.isLt.trans_le hA
  have hdj:i'.val<L:=i'.isLt.trans_le hA
  have div':=congrArg (fun x:ℕ=>x/L) e0
  simp only [Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt hdi,Nat.div_eq_of_lt hdj,zero_add] at div'
  have eqi:i.val=i'.val:=by simpa only [div',add_left_inj] using e0
  exact Prod.ext (Fin.ext eqi) (Prod.ext (Fin.ext div) (Fin.ext div'))

/-- Roots have already been translated so the marked simple zero of the
numerator is at zero. Each of b,c,d is nonzero. -/
def auxUnit {A B m:ℕ} (L:ℕ) (b c d:F) (v:symbols A B m):F[X]:=
  (X+C b)^(L*v.2.2.val)*((X+C c)*(X+C d))^(L*(m-1-v.2.2.val))
theorem auxiliary_nonzero {A B m Q L:ℕ} (hQ:Q=m*L+1) (hL:0<L) (hA:A≤L)
    {b c d:F} (hb:b≠0) (hc:c≠0) (hd:d≠0) (a:symbols A B m→F) (ha:∃i,a i≠0):
    (∑ i:symbols A B m,C (a i)*(X^(exponent Q L i)*auxUnit L b c d i))≠0:=by
  classical
  apply lowest_terms _ (exponents_distinct hQ hL hA) _ _ _ ha
  intro i
  rw [coeff_zero_eq_eval_zero]
  simp [auxUnit,hb,hc,hd]
end
end PetrowYoungStepanov
#print axioms PetrowYoungStepanov.auxiliary_nonzero