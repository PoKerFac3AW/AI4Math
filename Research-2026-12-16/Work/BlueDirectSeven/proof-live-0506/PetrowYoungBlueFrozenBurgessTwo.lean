import PetrowYoungBlueAllModuliBurgess
import PetrowYoungBlueChar
open Finset PetrowYoungBlue
open scoped Classical
namespace PetrowYoungAll
noncomputable section
theorem frozen_burgess_two (ε:ℝ) (hε:0<ε):∃ C_bur:ℝ,0<C_bur ∧
    ∀ (q N H:ℕ) (χ:ℕ→ℂ),2≤q→1≤H→
      χ 1=1→(∀ n,¬Nat.Coprime n q→χ n=0)→(∀ m n,χ (m*n)=χ m*χ n)→
      (∀ n,χ (n+q)=χ n)→(∃n,Nat.Coprime n q ∧ χ n≠1)→
      ‖∑ n∈Icc (N+1) (N+H),χ n‖≤C_bur*(H:ℝ)^(1-1/(2:ℝ))*(q:ℝ)^(((2:ℝ)+1)/(4*(2:ℝ)^2)+ε):=by
  obtain ⟨C,hC,h⟩:=burgess_two_all hε;refine ⟨C,hC,?_⟩
  intro q N H χ hq hH h1 h0 hm hp hn
  letI:NeZero q:=⟨by omega⟩
  let ψ:=ofPeriodic χ h1 h0 hm hp
  have hh:=h q ψ (ofPeriodic_ne_one χ h1 h0 hm hp hn) N H
  have he:Icc (N+1) (N+H)=Ioc N (N+H):=by ext n;simp only [mem_Icc,mem_Ioc];omega
  rw [he]
  simp only [ψ,ofPeriodic_apply] at hh
  norm_num at hh ⊢;exact hh
end
end PetrowYoungAll
#print axioms PetrowYoungAll.frozen_burgess_two