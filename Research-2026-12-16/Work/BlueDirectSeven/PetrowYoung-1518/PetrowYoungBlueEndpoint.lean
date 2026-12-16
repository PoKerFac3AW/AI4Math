import PetrowYoungBluePV
import PetrowYoungBlueConductor
import PetrowYoungBlueChar

open Finset PetrowYoungInterval PetrowYoungPV PetrowYoungBlue
namespace PetrowYoungEndpoint
noncomputable section
private lemma raw_interval {q:ℕ} (χ: DirichletCharacter ℂ q) (n h:ℕ) :
    (∑ k ∈ Ioc n (n+h), χ k) = win χ ((n+1:ℕ):ZMod q) h := by
  have he : Ioc n (n+h)=Ico (n+1) (n+h+1) := by ext k; simp only [mem_Ioc,mem_Ico];omega
  rw [he,sum_Ico_eq_sum_range]
  simp [win,show n+h+1-(n+1)=h by omega]

/-- Exact r=1 Burgess endpoint for all nonprincipal characters, including
those induced from smaller conductors. All constants are uniform in N,H,q. -/
theorem burgess_one (ε : ℝ) (hε : 0<ε) : ∃ C : ℝ, 0<C ∧
    ∀ (q N H : ℕ) (χ : ℕ→ℂ), 2≤q → 1≤H →
      χ 1=1 → (∀ n, ¬ n.Coprime q → χ n=0) →
      (∀ m n, χ (m*n)=χ m*χ n) → (∀ n, χ (n+q)=χ n) →
      (∃ n, n.Coprime q ∧ χ n≠1) →
      ‖∑ n ∈ Icc (N+1) (N+H), χ n‖ ≤ C*(H:ℝ)^(1-1/(1:ℝ))*
        (q:ℝ)^(((1:ℝ)+1)/(4*(1:ℝ)^2)+ε) := by
  have hp (η:ℝ) (hη:0<η) : ∃ A:ℝ, 0<A ∧
      ∀ (q:ℕ) [NeZero q] (ψ:DirichletCharacter ℂ q), 2≤q → ψ.IsPrimitive → ψ≠1 →
      True → ∀ n h:ℕ, 1≤h →
      ‖∑ k ∈ Ioc n (n+h), ψ k‖ ≤ A*(h:ℝ)^(0:ℝ)*(q:ℝ)^((1/2:ℝ)+η) := by
    refine ⟨1+η⁻¹,by positivity,?_⟩
    intro q _ ψ hq hc _ _ n h _
    have hq₁ : (1:ℝ)≤q := by exact_mod_cast (by omega : 1≤q)
    have hq₀ := zero_lt_one.trans_le hq₁
    have hh : 1+Real.log q ≤ (1+η⁻¹)*(q:ℝ)^η := by
      have hu := Real.one_le_rpow hq₁ hη.le
      have hv := Real.log_natCast_le_rpow_div q hη
      rw [add_mul,one_mul]
      rw [div_eq_inv_mul] at hv
      linarith
    rw [raw_interval,Real.rpow_zero,mul_one,Real.rpow_add hq₀,← Real.sqrt_eq_rpow]
    calc
      _ ≤ _ := primitive_polya_vinogradov hq ψ hc _ h
      _ ≤ Real.sqrt q*((1+η⁻¹)*(q:ℝ)^η) := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
      _ = _ := by ring
  obtain ⟨C,hC,h⟩ := PetrowYoungBlueConductor.primitive_to_all (a:=0) (b:=1/2)
    (by norm_num) (by norm_num) (fun _ => True) (by simp) hp hε
  refine ⟨C,hC,?_⟩
  intro q N H χ hq _ h₁ h₀ hm hper hne
  letI : NeZero q := ⟨by omega⟩
  let ψ := ofPeriodic χ h₁ (q:=q) h₀ hm hper
  have hχ : ψ≠1 := ofPeriodic_ne_one χ h₁ h₀ hm hper hne
  have ht := h q ψ hχ trivial N H
  have hset : Icc (N+1) (N+H)=Ioc N (N+H) := by ext k;simp only [mem_Icc,mem_Ioc];omega
  rw [hset]
  simp only [ψ,ofPeriodic_apply] at ht
  norm_num at ht ⊢
  exact ht
end
end PetrowYoungEndpoint
#print axioms PetrowYoungEndpoint.burgess_one
