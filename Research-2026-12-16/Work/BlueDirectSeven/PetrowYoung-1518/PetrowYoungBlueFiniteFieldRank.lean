import PetrowYoungBlueFiniteFieldCoeff
open Finset Polynomial
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 900000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

theorem raw_step {k:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ) (d:ℕ)
    (hc:∀ t:F,t≠0→(∏ i,ξ i t)=1):
    rawCoeff z ξ (d+1)=rawCoeff z ξ d+((Fintype.card F:ℂ)-1)*lcoeff z ξ d:=by
  let e:=Fin.snocEquiv (n:=d) (fun _=>F)
  let g (v:Fin (d+1)→F):=value z ξ (ofFn (d+1) v)
  have hsplit (t:F) (v:Fin d→F):ofFn (d+1) (e (t,v))=C t*X^d+ofFn d v:=by
    rw [ofFn_eq_sum_monomial,ofFn_eq_sum_monomial,Fin.sum_univ_castSucc]
    change (∑ i:Fin d,monomial i.castSucc.val (Fin.snoc (α:=fun _=>F) v t i.castSucc))+monomial (Fin.last d).val (Fin.snoc (α:=fun _=>F) v t (Fin.last d))=_
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_last,Fin.val_castSucc,C_mul_X_pow_eq_monomial]
    rw [add_comm]
  have ss (t:F):(∑ v:Fin d→F,g (e (t,v)))=if t=0 then rawCoeff z ξ d else lcoeff z ξ d:=by
    dsimp only [g];simp_rw [hsplit]
    by_cases ht:t=0
    · subst t;simp [rawCoeff]
    · rw [if_neg ht];exact monic_scalar z ξ hc t ht
  change (∑ v:Fin (d+1)→F,g v)=_
  rw [←e.sum_comp g,Fintype.sum_prod_type];simp_rw [ss]
  have hj (t:F):(if t=0 then rawCoeff z ξ d else lcoeff z ξ d)=(if t=0 then rawCoeff z ξ d else 0)+(if t=0 then 0 else lcoeff z ξ d):=by split <;> simp_all
  simp_rw [hj];rw [sum_add_distrib];simp only [sum_ite_eq',mem_univ,if_true]
  congr 1
  have hm:((univ:Finset F).erase 0).card=Fintype.card F-1:=by simp
  have hsum:(∑ t:F,if t=0 then 0 else lcoeff z ξ d)=∑ _t∈(univ:Finset F).erase 0,lcoeff z ξ d:=by
    calc
      _ = ∑ t:F,if t≠0 then lcoeff z ξ d else 0:=by apply sum_congr rfl;intro t _;by_cases h:t=0 <;> simp [h]
      _ = _:=by rw [←sum_filter];congr 1;ext t;simp
  rw [hsum,sum_const,hm,nsmul_eq_mul,Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance),Nat.cast_one]

theorem raw_origin {k:ℕ} (hk:0<k) (z:Fin k→F) (ξ:Fin k→MulChar F ℂ):rawCoeff z ξ 0=0:=by
  have h:∀ v:Fin 0→F,value z ξ (ofFn 0 v)=0:=by
    intro v;rw [ofFn_zero'];unfold value;apply prod_eq_zero (mem_univ (⟨0,hk⟩:Fin k));rw [eval_zero];exact (ξ _).map_nonunit (by simp)
  simp only [rawCoeff,h,sum_const_zero]

theorem even_L_sum {k:ℕ} (hk:0<k) (z:Fin k→F) (hz:Function.Injective z)
    (ξ:Fin k→MulChar F ℂ) (hn:∃i,ξ i≠1) (hc:∀t:F,t≠0→(∏ i,ξ i t)=1):
    (∑ d∈range k,lcoeff z ξ d)=0:=by
  have h (j:ℕ):rawCoeff z ξ j=((Fintype.card F:ℂ)-1)*(∑ d∈range j,lcoeff z ξ d):=by
    induction j with
    | zero => simp [raw_origin hk]
    | succ j ih => rw [raw_step z ξ j hc,ih,sum_range_succ,mul_add]
  have hnz:(Fintype.card F:ℂ)-1≠0:=by
    apply sub_ne_zero.mpr;exact_mod_cast (ne_of_gt Fintype.one_lt_card)
  have he:=h k;rw [raw_vanish le_rfl z hz ξ hn] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hnz

theorem quartic_rank_two (a b c d:F) (hz:Function.Injective (quadNodes a b c d)) (χ:MulChar F ℂ) (hn:χ≠1):
    let z:=quadNodes a b c d
    let ξ:=quadChars χ
    (∀ j:ℕ,4≤j→lcoeff z ξ j=0) ∧ lcoeff z ξ 0+lcoeff z ξ 1+lcoeff z ξ 2+lcoeff z ξ 3=0:=by
  let z:=quadNodes a b c d
  let ξ:=quadChars χ
  have hN:∃i,ξ i≠1:=⟨0,by simpa [ξ,quadChars] using hn⟩
  refine ⟨fun j hj=>high_coeff_zero hj z hz ξ hN,?_⟩
  have hc (t:F) (ht:t≠0):(∏ i,ξ i t)=1:=by
    have hn':χ t≠0:=MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr ht)
    simp [ξ,quadChars,Fin.prod_univ_four,MulChar.inv_apply_eq_inv',hn',mul_assoc]
  have he:=even_L_sum (by decide:0<4) z hz ξ hN hc
  simpa [sum_range_succ] using he
end
end PetrowYoungField
#print axioms PetrowYoungField.quartic_rank_two