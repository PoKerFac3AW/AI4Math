import PetrowYoungBlueHighHasseWeights
open Finset Polynomial
open PetrowYoungStepanov (Bi symbols exponent lowest_terms exponents_distinct nonzero_kernel)
open scoped Classical
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 1200000
variable {F:Type*} [Field F] {r:ℕ}
def auxUnit {A B m:ℕ} (L:ℕ) (a b:Fin r→F) (i:Fin r) (v:symbols A B m):F[X]:=
  (omitOne a i)^(L*v.2.2.val)*(block b)^(L*(m-1-v.2.2.val))
def auxPoly {A B m:ℕ} (Q L:ℕ) (a b:Fin r→F) (i:Fin r) (coeffs:symbols A B m→F):F[X]:=
  ∑ v:symbols A B m,C (coeffs v)*(X^(exponent Q L v)*auxUnit L a b i v)
lemma aux_eq {A B m:ℕ} (Q L:ℕ) (a b:Fin r→F) (i:Fin r) (hi:a i=0) (v:symbols A B m):
    X^(exponent Q L v)*auxUnit L a b i v=X^v.1.val*(X^Q)^v.2.1.val*block a^(L*v.2.2.val)*block b^(L*(m-1-v.2.2.val)):=by
  rw [block_factor a i];simp only [line,hi,map_zero,add_zero,exponent,auxUnit,pow_add,mul_pow,pow_mul];ring
lemma aux_ne {A B m Q L:ℕ} (hQ:Q=m*L+1) (hL:0<L) (hA:A≤L) (a b:Fin r→F) (i:Fin r)
    (ha:∀ j,j≠i→a j≠0) (hb:∀ j,b j≠0) (coeffs:symbols A B m→F) (hn:∃v,coeffs v≠0):auxPoly Q L a b i coeffs≠0:=by
  apply lowest_terms _ (exponents_distinct hQ hL hA) _ _ _ hn
  intro v;rw [coeff_zero_eq_eval_zero];unfold auxUnit
  have A: (omitOne a i).eval 0≠0:=by
    rw [omitOne,eval_prod];apply prod_ne_zero_iff.mpr;intro j h
    simpa [line] using ha j (mem_erase.mp h).1
  have B:(block b).eval 0≠0:=by
    rw [block,eval_prod];apply prod_ne_zero_iff.mpr;intro j _;simpa [line] using hb j
  simp [A,B]
def conTerm {A B m:ℕ} (L:ℕ) (a b:Fin r→F) (θ:F) (v:symbols A B m):Bi F:=
  C (C (θ^v.2.2.val))*C (X^v.2.1.val)*shift a b^v.1.val*side a b^(L*v.2.2.val)*side b a^(L*(m-1-v.2.2.val))
lemma conDeg {A B m:ℕ} (L:ℕ) (a b:Fin r→F) (θ:F) (v:symbols A B m) (j:ℕ):
    ((conTerm L a b θ v).coeff j).natDegree≤v.1.val+v.2.1.val+2*r*j:=by
  have ha:wt (2*r) 0 (C (C (θ^v.2.2.val)):Bi F):=by change wt _ 0 (monomial 0 _);apply wt_mono;simp
  have hb:wt (2*r) v.2.1.val (C (X^v.2.1.val):Bi F):=by change wt _ _ (monomial 0 _);apply wt_mono;simp
  have h:=wt_mul (wt_mul (wt_mul (wt_mul ha hb) (wt_pow (wt_shift a b) v.1.val)) (wt_pow (wt_side a b) (L*v.2.2.val))) (wt_pow (wt_side b a) (L*(m-1-v.2.2.val)))
  simpa only [conTerm,zero_mul,add_zero,zero_add,one_mul,Nat.add_comm v.2.1.val v.1.val] using h j
def con {A B m:ℕ} (L:ℕ) (a b:Fin r→F) (θ:F) (coeffs:symbols A B m→F):Bi F:=
  ∑ v:symbols A B m,C (C (coeffs v))*conTerm L a b θ v
theorem exists_system {A B m Q L D:ℕ} (hQ:Q=m*L+1) (hL:0<L) (hA:A≤L)
    (dim:D*(A+B+2*r*D)<A*B*m) (a b:Fin r→F) (i:Fin r)
    (ha:∀j,j≠i→a j≠0) (hb:∀j,b j≠0) (θ:F):
    ∃coeffs:symbols A B m→F,auxPoly Q L a b i coeffs≠0 ∧ ∀j<D,(con L a b θ coeffs).coeff j=0:=by
  classical
  let E:=A+B+2*r*D
  let V (v:symbols A B m) (t:Fin D×Fin E):= ((conTerm L a b θ v).coeff t.1.val).coeff t.2.val
  obtain ⟨coeffs,hn,h⟩:=nonzero_kernel V (by simpa only [symbols,Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc,E] using dim)
  refine ⟨coeffs,aux_ne hQ hL hA a b i ha hb coeffs hn,?_⟩
  intro l hl;ext x
  simp only [con,finsetSum_coeff,coeff_C_mul,coeff_zero]
  by_cases hx:x<E
  · exact h (⟨l,hl⟩,⟨x,hx⟩)
  · apply sum_eq_zero;intro v _
    have deg:=conDeg L a b θ v l
    have hi:=v.1.isLt;have hj:=v.2.1.isLt
    have hh:=Nat.mul_le_mul_left (2*r) hl.le
    rw [coeff_eq_zero_of_natDegree_lt (by dsimp [E] at hx;omega:((conTerm L a b θ v).coeff l).natDegree<x),mul_zero]
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.exists_system