import PetrowYoungBlueStepanovMultiplicity
open Finset Polynomial
open scoped Classical
namespace PetrowYoungStepanov
noncomputable section
set_option maxHeartbeats 1100000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

theorem aux_degree {A B m Q L:ℕ} (hQ:Q=m*L+1) (b c d:F) (a:symbols A B m→F):
    (auxPoly Q L b c d a).natDegree≤A+Q*B+2*Q:=by
  unfold auxPoly;apply natDegree_sum_le_of_forall_le;intro v _
  rw [aux_term]
  have hf:(fpoly b).natDegree≤2:=by dsimp [fpoly];compute_degree
  have hh:(hpoly c d).natDegree≤2:=by dsimp [hpoly];compute_degree
  have ht : (C (a v)*(X^v.1.val*(X^Q)^v.2.1.val*fpoly b^(L*v.2.2.val)*hpoly c d^(L*(m-1-v.2.2.val)))).natDegree≤
      v.1.val+Q*v.2.1.val+2*(L*v.2.2.val)+2*(L*(m-1-v.2.2.val)):=by
    have a1:=natDegree_pow_le (p:=fpoly b) (n:=L*v.2.2.val)
    have a2:=natDegree_pow_le (p:=hpoly c d) (n:=L*(m-1-v.2.2.val))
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
  have hi:=v.1.isLt
  nlinarith only [hQ,hkk,hj,hi]

def goodPoints (L:ℕ) (b c d θ:F):Finset F:=univ.filter (fun x:F=>(dpoly b c d).eval x≠0 ∧ ((fpoly b).eval x)^L=θ*((hpoly c d).eval x)^L)
theorem count_twist {p n Q L D A B m:ℕ} [pp:Fact p.Prime] [CharP F p]
    (eQ:Q=p^n) (card:Fintype.card F=Q) (hQ:Q=m*L+1) (hL:0<L) (hA:A≤L)
    (hD:D≤Q) (hdim:D*(A+B+3*D)<A*B*m) {b c d:F} (hb:b≠0) (hc:c≠0) (hd:d≠0) (θ:F):
    (goodPoints L b c d θ).card*D≤A+Q*B+2*Q:=by
  obtain ⟨a,han,hac⟩:=aux_exists hQ hL hA hdim hb hc hd θ
  let P:=auxPoly Q L b c d a
  have hp:P≠0:=han
  let T:=goodPoints L b c d θ
  have contain (x:F) (hx:x∈T):D≤P.roots.count x:=by
    rw [count_roots,le_rootMultiplicity_iff hp]
    obtain ⟨hx₀,hxθ⟩:=(mem_filter.mp hx).2
    exact multiplicity eQ hD b c d θ x a (by rw [←card];exact FiniteField.pow_card _) hxθ hx₀ hac
  change T.card*D≤_
  calc
    _ = ∑ _x∈T,D:=by simp
    _ ≤ ∑ x∈T,P.roots.count x:=sum_le_sum (fun x hx=>contain x hx)
    _ ≤ ∑ x:F,P.roots.count x:=sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)
    _ = P.roots.card:=Multiset.sum_count_eq_card (fun _ _=>mem_univ _)
    _ ≤ P.natDegree:=card_roots' P
    _ ≤ _:=aux_degree hQ b c d a
end
end PetrowYoungStepanov
#print axioms PetrowYoungStepanov.count_twist