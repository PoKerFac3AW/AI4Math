import PetrowYoungBlueHighHasseMultiplicity
open Finset Polynomial
open PetrowYoungStepanov (symbols)
open scoped Classical
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 1100000
variable {r:ℕ} {F:Type*} [Field F] [Fintype F] [DecidableEq F]
theorem aux_degree {A B m Q L:ℕ} (hQ:Q=m*L+1) (a b:Fin r→F) (i:Fin r) (hi:a i=0) (coeffs:symbols A B m→F):
    (auxPoly Q L a b i coeffs).natDegree≤A+Q*B+r*Q:=by
  unfold auxPoly;apply natDegree_sum_le_of_forall_le;intro v _
  rw [aux_eq Q L a b i hi]
  have hf:=block_deg a
  have hh:=block_deg b
  have ht : (C (coeffs v)*(X^v.1.val*(X^Q)^v.2.1.val*block a^(L*v.2.2.val)*block b^(L*(m-1-v.2.2.val)))).natDegree≤
      v.1.val+Q*v.2.1.val+r*(L*v.2.2.val)+r*(L*(m-1-v.2.2.val)):=by
    have a1:=natDegree_pow_le (p:=block a) (n:=L*v.2.2.val)
    have a2:=natDegree_pow_le (p:=block b) (n:=L*(m-1-v.2.2.val))
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans;apply Nat.add_le_add
    · apply natDegree_mul_le.trans;apply Nat.add_le_add
      · rw [←pow_mul];simpa using natDegree_mul_le (p:=(X^v.1.val:F[X])) (q:=X^(Q*v.2.1.val))
      · exact a1.trans (by nlinarith only [Nat.mul_le_mul_left (L*v.2.2.val) hf])
    · exact a2.trans (by nlinarith only [Nat.mul_le_mul_left (L*(m-1-v.2.2.val)) hh])
  apply ht.trans
  have hk:v.2.2.val+(m-1-v.2.2.val)≤m:=by have :=v.2.2.isLt;omega
  have hkk:=Nat.mul_le_mul_left L hk
  have hj:=Nat.mul_le_mul_left Q v.2.1.isLt.le
  have hv:=v.1.isLt
  have rr:=Nat.mul_le_mul_left r hkk
  have qr:=congrArg (fun u:ℕ=>r*u) hQ
  change r*Q=r*(m*L+1) at qr
  nlinarith only [qr,rr,hj,hv]
def goodPoints (L:ℕ) (a b:Fin r→F) (θ:F):Finset F:=univ.filter (fun x:F=>(tot a b).eval x≠0 ∧ ((block a).eval x)^L=θ*((block b).eval x)^L)
theorem count_twist {p n Q L D A B m:ℕ} [pp:Fact p.Prime] [CharP F p]
    (eQ:Q=p^n) (card:Fintype.card F=Q) (hQ:Q=m*L+1) (hL:0<L) (hA:A≤L)
    (hD:D≤Q) (dim:D*(A+B+2*r*D)<A*B*m) (a b:Fin r→F) (i:Fin r) (hi:a i=0)
    (ha:∀j,j≠i→a j≠0) (hb:∀j,b j≠0) (θ:F):
    (goodPoints L a b θ).card*D≤A+Q*B+r*Q:=by
  obtain ⟨coeffs,han,hac⟩:=exists_system hQ hL hA dim a b i ha hb θ
  let P:=auxPoly Q L a b i coeffs
  have hp:P≠0:=han
  let T:=goodPoints L a b θ
  have contain (x:F) (hx:x∈T):D≤P.roots.count x:=by
    rw [count_roots,le_rootMultiplicity_iff hp]
    obtain ⟨hx₀,hxθ⟩:=(mem_filter.mp hx).2
    exact multiplicity eQ hD a b i hi θ x coeffs (by rw [←card];exact FiniteField.pow_card _) hxθ hx₀ hac
  change T.card*D≤_
  calc
    _ = ∑ _x∈T,D:=by simp
    _ ≤ ∑ x∈T,P.roots.count x:=sum_le_sum (fun x hx=>contain x hx)
    _ ≤ ∑ x:F,P.roots.count x:=sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)
    _ = P.roots.card:=Multiset.sum_count_eq_card (fun _ _=>mem_univ _)
    _ ≤ P.natDegree:=card_roots' P
    _ ≤ _:=aux_degree hQ a b i hi coeffs
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.count_twist