import PetrowYoungBlueEndpoint
import Mathlib.Tactic.Positivity
open Finset PetrowYoungBlue PetrowYoungEndpoint
namespace PetrowYoungRanges
noncomputable section
/-- Discharge every r and every modulus in both outer length ranges. The only
remaining Burgess interval lengths are the critical intermediate lengths. -/
theorem outer_ranges (r:ℕ) (hr:1≤r) (ε:ℝ) (hε:0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (q N H:ℕ) (χ:ℕ→ℂ), 2≤q → 1≤H →
      χ 1=1 → (∀ n, ¬ n.Coprime q → χ n=0) →
      (∀ m n, χ (m*n)=χ m*χ n) → (∀ n, χ (n+q)=χ n) →
      (∃ n, n.Coprime q ∧ χ n≠1) →
      ((H:ℝ)≤(q:ℝ)^(((r:ℝ)+1)/(4*r)) ∨
       (q:ℝ)^((1/2:ℝ)+1/(4*r))≤H) →
      ‖∑ n ∈ Icc (N+1) (N+H), χ n‖ ≤ C*(H:ℝ)^(1-1/(r:ℝ))*
        (q:ℝ)^(((r:ℝ)+1)/(4*((r:ℝ)^2))+ε) := by
  obtain ⟨D,hD,hPV⟩ := burgess_one ε hε
  refine ⟨max 1 D,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro q N H χ hq hH h₁ h₀ hm hP hne hlen
  letI : NeZero q := ⟨by omega⟩
  let ψ:=ofPeriodic χ h₁ (q:=q) h₀ hm hP
  let α : ℝ := 1-1/(r:ℝ)
  let β : ℝ := ((r:ℝ)+1)/(4*(r:ℝ)^2)
  have r1 : (1:ℝ)≤r := by exact_mod_cast hr
  have r0 : (0:ℝ)<r := zero_lt_one.trans_le r1
  have q1 : (1:ℝ)≤q := by exact_mod_cast (by omega : 1≤q)
  have q0 := zero_lt_one.trans_le q1
  have H0 : (0:ℝ)<H := by exact_mod_cast hH
  have hα : 0≤α := by dsimp [α];rw [sub_nonneg,div_le_iff₀ r0];linarith
  change _ ≤ max 1 D*(H:ℝ)^α*(q:ℝ)^(β+ε)
  rcases hlen with hs|hl
  · have trivial_bound : ‖∑ n ∈ Icc (N+1) (N+H), χ n‖ ≤ H := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _n ∈ Icc (N+1) (N+H), (1:ℝ) := by
          apply sum_le_sum;intro n _
          change ‖χ n‖≤1
          rw [←ofPeriodic_apply χ h₁ (q:=q) h₀ hm hP n];exact ψ.norm_le_one _
        _ = _ := by simp [Nat.card_Icc]
    have hpow := Real.rpow_le_rpow H0.le hs (by positivity : 0≤1/(r:ℝ))
    rw [← Real.rpow_mul q0.le] at hpow
    have e : (((r:ℝ)+1)/(4*r))*(1/(r:ℝ))=β := by dsimp [β];field_simp
    rw [e] at hpow
    have hα' : α+1/(r:ℝ)=1 := by dsimp [α];ring
    have hβ := Real.rpow_le_rpow_of_exponent_le q1 (by linarith : β ≤ β+ε)
    calc
      _ ≤ (H:ℝ) := trivial_bound
      _ = 1*(H:ℝ)^α*(H:ℝ)^(1/(r:ℝ)) := by rw [one_mul,←Real.rpow_add H0,hα',Real.rpow_one]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg H0.le _))
        (hpow.trans hβ) (by positivity) (by positivity)
  · have hh := Real.rpow_le_rpow (Real.rpow_nonneg q0.le _) hl hα
    rw [← Real.rpow_mul q0.le] at hh
    have e : ((1/2:ℝ)+1/(4*r))*α+β=1/2 := by dsimp [α,β];field_simp;ring
    have hc := hPV q N H χ hq hH h₁ h₀ hm hP hne
    norm_num at hc
    apply hc.trans
    calc
      _ = D*(q:ℝ)^(((1/2:ℝ)+1/(4*r))*α)*(q:ℝ)^(β+ε) := by
        rw [mul_assoc,←Real.rpow_add q0];congr 2;linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right ..) hh
        (Real.rpow_nonneg q0.le _) (by positivity)) (by positivity)
end
end PetrowYoungRanges
#print axioms PetrowYoungRanges.outer_ranges
