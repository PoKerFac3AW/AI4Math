import PetrowYoungBlueFiniteFieldL
open Finset Polynomial PetrowYoungGeneral PetrowYoungBalancedDigit
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 900000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

def value {k:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ) (P:F[X]):ℂ:=∏ i:Fin k,ξ i (P.eval (z i))
lemma one_coeff {k:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ):
    lcoeff z ξ 1=∑ x:F,∏ i:Fin k,ξ i (z i+x):=by
  let e:(Fin 1→F)≃F:={toFun:=fun v=>v 0,invFun:=fun x _=>x,left_inv:=by intro v;ext i;fin_cases i;rfl,right_inv:=fun _=>rfl}
  let f (x:F):=∏ i:Fin k,ξ i (z i+x)
  calc
    _ =∑ v:Fin 1→F,f (e v):=by
      unfold lcoeff;apply sum_congr rfl;intro u _
      have he:ofFn 1 u=C (u 0):=by simp [ofFn_eq_sum_monomial,Fin.sum_univ_one]
      simp only [he,pow_one,eval_add,eval_X,eval_C];rfl
    _ = _:=e.sum_comp f

def quadNodes (a b c d:F):Fin 4→F:= ![-a,-b,-c,-d]
def quadChars (χ:MulChar F ℂ):Fin 4→MulChar F ℂ:= ![χ,χ,χ⁻¹,χ⁻¹]
theorem quartic_eq_coeff (a b c d:F) (χ:MulChar F ℂ):
    (∑ x:F,χ (quad a b x)/χ (quad c d x))=lcoeff (quadNodes a b c d) (quadChars χ) 1:=by
  rw [one_coeff];apply sum_congr rfl;intro x _
  simp [quadNodes,quadChars,Fin.prod_univ_four,quad,map_mul,MulChar.inv_apply_eq_inv',div_eq_mul_inv,sub_eq_add_neg,add_comm,mul_comm,mul_left_comm,mul_assoc]

def rawCoeff {k:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ) (d:ℕ):ℂ:=
  ∑ u:Fin d→F,value z ξ (ofFn d u)

lemma raw_vanish {k d:ℕ} (hkd:k≤d) (z:Fin k→F) (hz:Function.Injective z)
    (ξ:Fin k→MulChar F ℂ) (hn:∃i,ξ i≠1):rawCoeff z ξ d=0:=by
  obtain ⟨i,hi⟩:=hn
  let f (y:Fin k→F):=∏ j:Fin k,ξ j (y j)
  have hf:(∑ y:Fin k→F,f y)=0:=by
    dsimp only [f];rw [←Fintype.prod_sum];exact prod_eq_zero (mem_univ i) (MulChar.sum_eq_zero_of_ne_one hi)
  have hd:0<d:=by have := i.isLt;omega
  have h:=sum_pull_zero (lowEval d z) (eval_surjective hkd hd z hz) f hf 0
  simpa only [rawCoeff,value,f,lowEval,AddMonoidHom.coe_mk,ZeroHom.coe_mk,add_zero] using h

lemma monic_scalar {k d:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ)
    (hc:∀ t:F,t≠0→(∏ i,ξ i t)=1) (t:F) (ht:t≠0) :
    (∑ v:Fin d→F,value z ξ (C t*X^d+ofFn d v))=lcoeff z ξ d:=by
  let e:(Fin d→F)≃(Fin d→F):={
    toFun:=fun u j=>t*u j,invFun:=fun u j=>t⁻¹*u j,
    left_inv:=by intro u;ext j;simp only [←mul_assoc,inv_mul_cancel₀ ht,one_mul],
    right_inv:=by intro u;ext j;simp only [←mul_assoc,mul_inv_cancel₀ ht,one_mul]}
  let f (v:Fin d→F):=value z ξ (C t*X^d+ofFn d v)
  have hh (u:Fin d→F):f (e u)=value z ξ (X^d+ofFn d u):=by
    have hu:e u=t • u:=rfl
    have eq:C t*X^d+ofFn d (e u)=C t*(X^d+ofFn d u):=by rw [hu,map_smul,smul_eq_C_mul,mul_add]
    dsimp only [f];rw [eq]
    simp only [value,eval_mul,eval_C,map_mul,prod_mul_distrib,hc t ht,one_mul]
  have h:=e.sum_comp f;simp_rw [hh] at h
  exact h.symm
end
end PetrowYoungField
#print axioms PetrowYoungField.quartic_eq_coeff
#print axioms PetrowYoungField.monic_scalar