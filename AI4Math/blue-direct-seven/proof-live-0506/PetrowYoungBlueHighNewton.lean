import PetrowYoungBlueFiniteFieldNewton
import PetrowYoungBlueGeneralSpectralRadius
open Finset Polynomial PetrowYoungField
open scoped Classical
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 1200000
lemma normalize_factors (P:ℂ[X]) (h0:P.coeff 0=1):
    ∃d:ℕ, d=P.natDegree ∧ ∃v:Fin d→ℂ, P=∏i,lin (v i):=by
  classical
  generalize he:P.natDegree=n
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih=>
    by_cases hn:n=0
    · have hz:P.natDegree=0:=he.trans hn
      refine ⟨0,hn.symm,Fin.elim0,?_⟩
      rw [eq_C_of_natDegree_eq_zero hz,h0];simp
    · have nz:P≠0:=by intro e;subst P;simp at h0
      have hd:P.degree≠0:=by rw [degree_eq_natDegree nz,he];exact_mod_cast hn
      obtain ⟨x,hx⟩:=IsAlgClosed.exists_root P hd
      have x0:x≠0:=by intro e;subst x;rw [IsRoot,←coeff_zero_eq_eval_zero,h0] at hx;exact one_ne_zero hx
      obtain ⟨g,hg⟩:=dvd_iff_isRoot.mpr hx
      have gn:g≠0:=by intro e;rw [e,mul_zero] at hg;exact nz hg
      let B:=C (-x)*g
      have bdeg:B.natDegree=g.natDegree:=by dsimp only [B];exact natDegree_C_mul (neg_ne_zero.mpr x0)
      have nb:n=g.natDegree+1:=by
        rw [←he,hg,natDegree_mul (X_sub_C_ne_zero x) gn,natDegree_X_sub_C,add_comm]
      have b0:B.coeff 0=1:=by
        have hx':=(congrArg (fun p:ℂ[X]=>p.eval 0) hg)
        simp only [eval_mul,eval_sub,eval_X,eval_C,zero_sub,←coeff_zero_eq_eval_zero,h0] at hx'
        simpa [B] using hx'.symm
      obtain ⟨d,ed,v,hv⟩:=ih g.natDegree (by omega) B b0 bdeg
      have ex:P=lin x⁻¹*B:=by
        rw [hg];dsimp [lin,B]
        have xx:(C x⁻¹:ℂ[X])*C x=1:=by rw [←map_mul,inv_mul_cancel₀ x0,map_one]
        simp only [map_neg];linear_combination -X*g*xx
      refine ⟨d+1,by omega,Fin.cons x⁻¹ v,?_⟩
      rw [Fin.prod_univ_succ];simpa only [Fin.cons_zero,Fin.cons_succ,←hv] using ex
lemma manyNewton {d:ℕ} (a:Fin d→ℂ) (n:ℕ):
    let P:=∏i,lin (a i)
    (∑ j∈Icc 1 (n+1),-(∑i,(a i)^j)*P.coeff (n+1-j))=((n+1:ℕ):ℂ)*P.coeff (n+1):=by
  classical
  intro P
  let g (i:Fin d):ℂ[X]:=∏j∈univ.erase i,lin (a j)
  have rem (i:Fin d):P=lin (a i)*g i:=(mul_prod_erase univ _ (mem_univ _)).symm
  have E (i:Fin d):(∑j∈Icc 1 (n+1),(a i)^j*P.coeff (n+1-j))=a i*(g i).coeff n:=by
    rw [rem i];exact divided_eval _ _ _
  have dv (i:Fin d):derivative (lin (a i))= -C (a i):=by simp [lin]
  have pd:derivative P=∑i,g i*(-C (a i)):=by
    dsimp [P,g];simp only [derivative_prod_finset,dv]
  have ce:=congrArg (fun q:ℂ[X]=>q.coeff n) pd
  simp only [coeff_derivative,finsetSum_coeff,mul_neg,coeff_neg,coeff_mul_C,sum_neg_distrib] at ce
  simp_rw [neg_mul,sum_mul,sum_neg_distrib]
  rw [sum_comm];simp_rw [E]
  rw [Nat.cast_succ,mul_comm (_+1),ce]
  congr 1;apply sum_congr rfl;intro i _;ring
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.manyNewton