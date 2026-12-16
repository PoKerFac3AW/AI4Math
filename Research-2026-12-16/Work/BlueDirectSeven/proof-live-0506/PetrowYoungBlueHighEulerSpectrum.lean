import PetrowYoungBlueHighNewton
import PetrowYoungBlueSingletonCharacter
open Finset Polynomial PetrowYoungField
open scoped Classical
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 1150000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
theorem log_spectrum {k:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ)
    {d:ℕ} (v:Fin d→ℂ) (co:∀i,lcoeff z ξ i=(∏j,lin (v j)).coeff i) {n:ℕ} (nn:0<n):
    logCoeff z ξ n= -(∑ j,(v j)^n):=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero nn.ne'
    let f (j:ℕ):=(logCoeff z ξ j+(∑t,(v t)^j))*lcoeff z ξ (a+1-j)
    have hs:(∑ j∈Icc 1 (a+1),f j)=0:=by
      have ec:=logarithmic_derivative z ξ (a+1)
      have nc:=manyNewton v a
      change (∑ j∈Icc 1 (a+1),-(∑t,(v t)^j)*(∏t,lin (v t)).coeff (a+1-j))=_ at nc
      simp_rw [←co] at nc
      simp only [neg_mul,sum_neg_distrib] at nc
      simp only [f,add_mul,sum_add_distrib]
      linear_combination ec-nc
    rw [sum_eq_single_of_mem (a+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)] at hs
    · simp only [f,Nat.sub_self,zero_coeff,mul_one] at hs
      exact eq_neg_of_add_eq_zero_left hs
    · intro j hj he;obtain ⟨hy,hu⟩:=mem_Icc.mp hj
      simp only [f,ih j (by omega) hy,neg_add_cancel,zero_mul]


theorem spectrum {k:ℕ} (hk:0<k) (z:Fin k→F) (ξ:Fin k→MulChar F ℂ) (i:Fin k)
    (hi:∀j,j≠i→z j≠z i) (hn:ξ i≠1):
    ∃d:ℕ,d<k ∧ ∃v:Fin d→ℂ,∀ n:ℕ,0<n→logCoeff z ξ n = -(∑j,(v j)^n):=by
  let A:=lcoeff z ξ
  let P:ℂ[X]:=∑j∈range k,C (A j)*X^j
  have high (j:ℕ) (hj:k≤j):A j=0:=PetrowYoungSingleton.affine_vanish z ξ i hi hn hj (X^j)
  have co (j:ℕ):P.coeff j=A j:=by
    dsimp only [P];rw [finsetSum_coeff]
    by_cases h:j<k
    · rw [sum_eq_single_of_mem j (mem_range.mpr h)]
      · simp
      · intro t _ ht;simp [Ne.symm ht]
    · rw [high _ (by omega)];apply sum_eq_zero;intro t ht
      have ne:j≠t:=by have :=mem_range.mp ht;omega
      simp [ne]
  have hp:P.natDegree<k:=by
    apply Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le (range k) (fun j=>C (A j)*X^j) (n:=k-1) ?_) (by omega)
    intro j hj
    apply (natDegree_C_mul_le _ _).trans
    have :=mem_range.mp hj;simp;omega
  obtain ⟨d,hd,v,he⟩:=normalize_factors P ((co 0).trans (zero_coeff z ξ))
  refine ⟨d,hd ▸ hp,v,fun n hn=>log_spectrum z ξ v ?_ hn⟩
  intro j;rw [←he];exact (co j).symm
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.spectrum