import PetrowYoungBlueOrderIndependentWeil
open Finset Polynomial PetrowYoungField
open scoped Classical
namespace PetrowYoungSingleton
noncomputable section
set_option maxHeartbeats 1150000
set_option linter.unusedSectionVars false
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
theorem affine_vanish {k d:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ) (i:Fin k)
    (hi:∀j,j≠i→z j≠z i) (hn:ξ i≠1) (hd:k≤d) (c:F[X]):
    (∑ u:Fin d→F,value z ξ (c+ofFn d u))=0:=by
  classical
  let U:Finset (Fin k):=univ.erase i
  let E:F[X]:=∏ j∈U,(X-C (z j))
  have hiE:E.eval (z i)≠0:=by
    unfold E;rw [eval_prod];apply prod_ne_zero_iff.mpr
    intro j h;simp only [eval_sub,eval_X,eval_C];exact sub_ne_zero.mpr (Ne.symm (hi j (mem_erase.mp h).1))
  have hjE (j:Fin k) (hj:j∈U):E.eval (z j)=0:=by
    unfold E;rw [eval_prod];apply prod_eq_zero hj;simp
  have ed:E.natDegree<d:=by
    have hk:0<k:=Nat.zero_lt_of_lt i.isLt
    have ec:U.card=k-1:=by simp [U]
    have hh:E.natDegree≤U.card:=by
      unfold E;apply (natDegree_prod_le _ _).trans
      simp
    omega
  let shift (t:F):Fin d→F:=toFn d (C t*E)
  have move (t:F):ofFn d (shift t)=C t*E:=by
    exact ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt ed)
  let f (u:Fin d→F):=value z ξ (c+ofFn d u)
  have split (u:Fin d→F) (t:F):f (u+shift t)=
      ξ i ((c+ofFn d u).eval (z i)+t*E.eval (z i))*(∏ j∈U,ξ j ((c+ofFn d u).eval (z j))):=by
    change (∏ j:Fin k,ξ j ((c+ofFn d (u+shift t)).eval (z j)))=_
    have add (x:F):(ofFn d (u+shift t)).eval x=(ofFn d u).eval x+t*E.eval x:=by
      change lowEval d (fun _:Fin 1=>x) (u+shift t) 0=_
      rw [map_add];change _+(ofFn d (shift t)).eval x=_
      rw [move,eval_mul,eval_C];rfl
    rw [←mul_prod_erase univ _ (mem_univ i)]
    congr 1
    · congr 1;simp only [eval_add,add];ring
    · apply prod_congr rfl;intro j hj
      rw [eval_add,add,hjE j hj,mul_zero,add_zero,eval_add]
  have line (u:Fin d→F):(∑ t:F,f (u+shift t))=0:=by
    simp_rw [split,←sum_mul]
    have hh:(∑ t:F,ξ i ((c+ofFn d u).eval (z i)+t*E.eval (z i)))=0:=by
      let e: F≃F :=(Equiv.mulRight₀ (E.eval (z i)) hiE).trans (Equiv.addLeft ((c+ofFn d u).eval (z i)))
      exact (Equiv.sum_comp e (ξ i)).trans (MulChar.sum_eq_zero_of_ne_one hn)
    rw [hh,zero_mul]
  have total:(∑ t:F,∑ u:Fin d→F,f (u+shift t))=0:=by rw [sum_comm];simp_rw [line];simp
  have shift_eq (t:F):(∑ u:Fin d→F,f (u+shift t))=∑ u:Fin d→F,f u:=Equiv.sum_comp (Equiv.addRight (shift t)) f
  simp_rw [shift_eq] at total
  simp only [sum_const,card_univ,nsmul_eq_mul] at total
  exact (mul_eq_zero.mp total).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
end
end PetrowYoungSingleton
#print axioms PetrowYoungSingleton.affine_vanish