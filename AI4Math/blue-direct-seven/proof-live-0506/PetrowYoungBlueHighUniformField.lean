import PetrowYoungBlueHighEulerSpectrum
import PetrowYoungBlueHighTraceEstimate
open Finset Polynomial PetrowYoungField
open scoped Classical
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 1250000
variable {r p:ℕ} [Fact p.Prime]
/-- A single simple numerator point suffices even with arbitrary collisions
among the other marked positions. The constant is independent of p and χ. -/
theorem field_bound (hp:3≤p) (a b:Fin r→ZMod p) (i:Fin r) (hi:a i=0)
    (ha:∀j,j≠i→a j≠0) (hb:∀j,b j≠0) (χ:MulChar (ZMod p) ℂ) (hχ:χ≠1):
    ‖∑x:ZMod p,χ (ratio a b x)‖≤(2*r:ℕ)*Real.sqrt p:=by
  classical
  have hr:0<r:=Nat.zero_lt_of_lt i.isLt
  let I:=Fin.castAdd r i
  have sep:∀j:Fin (r+r),j≠I→nodes a b j≠nodes a b I:=by
    intro j
    refine Fin.addCases (motive:=fun j=>j≠I→nodes a b j≠nodes a b I) ?_ ?_ j
    · intro k hh
      have hk:k≠i:=fun e=>hh (congrArg (Fin.castAdd r) e)
      simpa [I,nodes,hi] using ha k hk
    · intro k _
      simp only [I,nodes,Fin.addCases_right,Fin.addCases_left,hi,neg_zero,ne_eq,neg_eq_zero];exact hb k
  have hI:chars χ I≠1:=by simpa [I,chars] using hχ
  obtain ⟨d,hd,v,ev⟩:=spectrum (by omega:0<r+r) (nodes a b) (chars χ) I sep hI
  have base:(∑x:ZMod p,χ (ratio a b x))=logCoeff (nodes a b) (chars χ) 1:=by
    have h:=trace_ratio (F:=ZMod p) a b χ
    simpa [PetrowYoungStepanov.normLift] using h.symm
  rw [base,ev _ (by decide),norm_neg];simp only [pow_one]
  by_cases dpos:0<d
  · letI:Nonempty (Fin d):=⟨⟨0,dpos⟩⟩
    let B:ℝ:=d+2*(r:ℝ)+loss r (p-1)
    have bound:∀n:ℕ,‖∑j,(v j^2)^n‖≤B*(p:ℝ)^n:=by
      intro n;cases n with
      | zero=>
        simp only [pow_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Complex.norm_natCast]
        dsimp only [B];have h1:=Nat.cast_nonneg (α:=ℝ) r;have h2:=Nat.cast_nonneg (α:=ℝ) (loss r (p-1));linarith
      | succ n=>
        have hh:=extension_bound hp (Nat.succ_pos n) a b i hi ha hb χ hχ
        rw [ev _ (by omega),norm_neg] at hh
        simp only [←pow_mul]
        exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [B];have :=Nat.cast_nonneg (α:=ℝ) d;linarith) (by positivity))
    have roots (j:Fin d):‖v j‖≤Real.sqrt p:=by
      have H:=radii (fun t:Fin d=>v t^2) p B (by positivity) bound j
      rw [norm_pow] at H
      nlinarith only [H,Real.sq_sqrt (Nat.cast_nonneg p),Real.sqrt_nonneg (p:ℝ),norm_nonneg (v j)]
    calc
      _ ≤ ∑j,‖v j‖:=norm_sum_le _ _
      _ ≤ ∑_j:Fin d,Real.sqrt p:=sum_le_sum (fun j _=>roots j)
      _ = (d:ℝ)*Real.sqrt p:=by simp [nsmul_eq_mul]
      _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast (show d≤2*r by omega)) (Real.sqrt_nonneg _)
  · have h:d=0:=by omega
    subst d;simp <;> positivity
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.field_bound