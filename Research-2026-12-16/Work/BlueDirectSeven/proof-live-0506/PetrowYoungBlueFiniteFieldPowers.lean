import PetrowYoungBlueFiniteFieldNewton
open Finset Polynomial
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 1100000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
lemma coefficient_presentation {A:ℕ→ℂ} (hz:∀ i : ℕ, 4 ≤ i → A i = 0) (j:ℕ):
    (∑ i∈range 4,C (A i)*X^i).coeff j=A j:=by
  rw [finsetSum_coeff]
  by_cases h:j<4
  · rw [sum_eq_single_of_mem j (mem_range.mpr h)]
    · simp
    · intro i _ hi; simp [coeff_C_mul_X_pow,hi,Ne.symm hi]
  · rw [hz _ (by omega)];apply sum_eq_zero;intro i hi
    have ne:i≠j:=by have :=mem_range.mp hi;omega
    simp [coeff_C_mul_X_pow,ne,Ne.symm ne]

theorem log_powers {k:ℕ} (z:Fin k→F) (ξ:Fin k→MulChar F ℂ)
    (u v:ℂ) (co:∀i,lcoeff z ξ i=(lin 1*lin u*lin v).coeff i) {n:ℕ} (nn:0<n):
    logCoeff z ξ n= -(1+u^n+v^n):=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero nn.ne'
    let f (j:ℕ):=(logCoeff z ξ j+(1+u^j+v^j))*lcoeff z ξ (a+1-j)
    have hs:(∑ j∈Icc 1 (a+1),f j)=0:=by
      have ec:=logarithmic_derivative z ξ (a+1)
      have nc:=cubicNewton u v a
      change (∑ j∈Icc 1 (a+1),-(1+u^j+v^j)*(lin 1*lin u*lin v).coeff (a+1-j))=_ at nc
      simp_rw [←co] at nc
      simp only [neg_mul,sum_neg_distrib,add_mul,sum_add_distrib] at nc
      simp only [f,add_mul,sum_add_distrib]
      linear_combination ec-nc
    rw [sum_eq_single_of_mem (a+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)] at hs
    · simp only [f,Nat.sub_self,zero_coeff,mul_one] at hs
      exact eq_neg_of_add_eq_zero_left hs
    · intro j hj he;obtain ⟨hy,hu⟩:=mem_Icc.mp hj
      simp only [f,ih j (by omega) hy,neg_add_cancel,zero_mul]

theorem quartic_euler {a b c d:F} (hz:Function.Injective (quadNodes a b c d)) (χ:MulChar F ℂ) (hn:χ≠1):
    ∃u v:ℂ,(∑ x:F,χ (PetrowYoungBalancedDigit.quad a b x)/χ (PetrowYoungBalancedDigit.quad c d x))=-(1+u+v) ∧
      ∀ n:ℕ,0<n→ logCoeff (quadNodes a b c d) (quadChars χ) n= -(1+u^n+v^n):=by
  obtain ⟨u,v,e,ev⟩:=quartic_roots a b c d hz χ hn
  refine ⟨u,v,ev,fun n h=>log_powers _ _ u v ?_ h⟩
  intro i
  rw [←coefficient_presentation (quartic_rank_two a b c d hz χ hn).1 i,e]
  simp [lin]
end
end PetrowYoungField
#print axioms PetrowYoungField.quartic_euler