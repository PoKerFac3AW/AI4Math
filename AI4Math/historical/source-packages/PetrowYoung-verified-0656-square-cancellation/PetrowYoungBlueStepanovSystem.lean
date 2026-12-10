import PetrowYoungBlueStepanovHasse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open Finset Polynomial Module
open scoped Classical
namespace PetrowYoungStepanov
noncomputable section
set_option maxHeartbeats 1050000
variable {F:Type*} [Field F]
def systemMap {I J:Type*} [Fintype I] (v:I→J→F):(I→F)→ₗ[F](J→F) where
  toFun a j:=∑ i:I,a i*v i j
  map_add' a b:=by ext j;simp [add_mul,sum_add_distrib]
  map_smul' c a:=by ext j;simp [mul_sum,mul_assoc]

lemma nonzero_kernel {I J:Type*} [Fintype I] [Fintype J] (v:I→J→F)
    (h:Fintype.card J<Fintype.card I):∃a:I→F,(∃i,a i≠0) ∧ ∀j:J,(∑i:I,a i*v i j)=0:=by
  let f:=systemMap v
  have hk:LinearMap.ker f≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [finrank_fintype_fun_eq_card] using h)
  obtain ⟨a,ha,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨a,?_,?_⟩
  · by_contra! he;apply hne;ext i;exact he i
  · intro j;exact congrFun (LinearMap.mem_ker.mp ha) j

def linearConstraints {A B m:ℕ} (L:ℕ) (b c d θ:F) (a:symbols A B m→F):Bi F:=
  ∑ i:symbols A B m,C (C (a i))*constraintTerm L b c d θ i

theorem vanishing_system {A B m D L:ℕ} (hdim:D*(A+B+3*D)<A*B*m)
    (b c d θ:F):
    ∃a:symbols A B m→F,(∃i,a i≠0) ∧ ∀ j<D,(linearConstraints L b c d θ a).coeff j=0:=by
  classical
  let E:=A+B+3*D
  let V (i:symbols A B m) (t:Fin D×Fin E):= ((constraintTerm L b c d θ i).coeff t.1.val).coeff t.2.val
  obtain ⟨a,ha,h⟩:=nonzero_kernel V (by simpa only [symbols,Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc,E] using hdim)
  refine ⟨a,ha,?_⟩
  intro l hl
  ext x
  simp only [linearConstraints,finsetSum_coeff,coeff_C_mul,coeff_zero]
  by_cases hx:x<E
  · exact h (⟨l,hl⟩,⟨x,hx⟩)
  · apply sum_eq_zero;intro i _
    have deg:=constraint_degree L b c d θ i l
    have hi:=i.1.isLt;have hj:=i.2.1.isLt
    rw [coeff_eq_zero_of_natDegree_lt (by dsimp [E] at hx;omega:((constraintTerm L b c d θ i).coeff l).natDegree<x),mul_zero]

theorem aux_exists {A B m Q L D:ℕ} (hQ:Q=m*L+1) (hL:0<L) (hA:A≤L)
    (hdim:D*(A+B+3*D)<A*B*m) {b c d:F} (hb:b≠0) (hc:c≠0) (hd:d≠0) (θ:F):
    ∃a:symbols A B m→F,
      (∑ i:symbols A B m,C (a i)*(X^(exponent Q L i)*auxUnit L b c d i))≠0 ∧
      ∀ j<D,(linearConstraints L b c d θ a).coeff j=0:=by
  obtain ⟨a,ha,h⟩:=vanishing_system hdim b c d θ
  exact ⟨a,auxiliary_nonzero hQ hL hA hb hc hd a ha,h⟩
end
end PetrowYoungStepanov
#print axioms PetrowYoungStepanov.aux_exists