import PetrowYoungBlueCompositeAverage

open Finset PetrowYoungOptimize PetrowYoungInterval PetrowYoungParameters PetrowYoungAverage
open scoped Classical
namespace PetrowYoungComposite
noncomputable section
set_option maxHeartbeats 850000

private lemma quarter {n H r:ℕ} (hr:2≤r) (hk:16*n≤H) :
    (n:ℝ)^(alpha r) ≤ (H:ℝ)^(alpha r)/4 := by
  have rr : (2:ℝ)≤r := by exact_mod_cast hr
  have r0 : (0:ℝ)<r := by linarith
  have ha : (1/2:ℝ)≤alpha r := by
    dsimp [alpha];apply (le_sub_comm).mpr
    rw [div_le_iff₀ r0];linarith
  have hg : (4:ℝ) ≤ (16:ℝ)^(alpha r) := by
    calc (4:ℝ) = (16:ℝ)^(1/2:ℝ) := by rw [←Real.sqrt_eq_rpow,show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4)]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
  have hv : (16:ℝ)*n≤H := by exact_mod_cast hk
  have hv' := Real.rpow_le_rpow (by positivity : (0:ℝ)≤16*n) hv (by linarith:0≤alpha r)
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hv'
  have hfinal := (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg (Nat.cast_nonneg n) (alpha r))).trans hv'
  linarith

/-- Complete Burgess inequality modulo a squarefree integer squared, all real epsilon > 0
and every integer r≥2, every shift and every length including the critical
range. Uniform even in the number or the sizes of the prime factors. -/
theorem burgess_powerful_cubefree {r:ℕ} (hr:2≤r) {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (p:ℕ) [NeZero p] [NeZero (p^2)] (hp:1<p) (hsq:Squarefree p)
      (χ:DirichletCharacter ℂ (p^2)), χ.IsPrimitive → ∀ (H:ℕ) (N:ZMod (p^2)),
      ‖win χ N H‖ ≤ C*(H:ℝ)^(alpha r)*(p:ℝ)^(gamma r ε) := by
  classical
  obtain ⟨s,hs⟩ : ∃s:ℕ, r=s+1 := ⟨r-1,by omega⟩
  obtain ⟨K,hK,havg⟩ := average_all s ε hε
  let C:=max 64 (max (1+ε⁻¹) (2*K))
  have c64 : 64≤C := le_max_left ..
  have clong : 1+ε⁻¹≤C := (le_max_left ..).trans (le_max_right ..)
  have cK : 2*K≤C := (le_max_right ..).trans (le_max_right ..)
  have c0 : 0<C := lt_of_lt_of_le (by norm_num: (0:ℝ)<64) c64
  refine ⟨C,c0,?_⟩
  intro p _ _ hp hsq χ hc H
  have hr₁ : 1≤r := by omega
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    intro N
    by_cases small : H<64*Blen p r
    · exact (small_composite hp hr₁ ε hε χ N small).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c64 (by positivity)) (by positivity))
    by_cases large : (p:ℝ)^(1+1/(2*(r:ℝ)))≤H
    · exact (long_composite hp hr₁ ε hε χ hc N large).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right clong (by positivity)) (by positivity))
    have hlo := le_of_not_gt small
    have hhi := le_of_lt (lt_of_not_ge large)
    let B:=Blen p r
    let A:=H/(64*B)
    let U:=unitsU p A
    let T:= U ×ˢ (univ:Finset (Fin B))
    let k (t:ℕ×Fin B) := t.1*t.2.val
    have h₁ := B_props (p:=p) (by omega) hr₁
    have h₂ := params hp hr₁ hlo hhi
    obtain ⟨ha,_,hab,_,hu⟩ := h₂
    have H0 : 0<H := by have := h₁.1;omega
    have wpos : (0:ℝ)<(U.card:ℝ)*B := by
      have ub : 0<U.card := by
        have hh : H≤256*B*p.divisors.card^2*U.card := hu
        by_contra! e
        rw [Nat.eq_zero_of_le_zero e,mul_zero] at hh;omega
      exact mul_pos (by exact_mod_cast ub) (by exact_mod_cast h₁.1)
    have hka t (ht:t∈T) : k t ≤ A*B := by
      have hca := (mem_Icc.mp (mem_filter.mp (mem_product.mp ht).1).1).2
      exact Nat.mul_le_mul hca t.2.isLt.le
    let M := C*((H:ℝ)^(alpha r)/4)*(p:ℝ)^(gamma r ε)
    have hind n (hn:n≤A*B) (x:ZMod (p^2)) : ‖win χ x n‖≤M := by
      have hnat : 64*(A*B)≤H := hab
      have hsmall : 16*n≤H := by omega
      have hlen : n<H := by omega
      exact (ih n hlen x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (quarter hr hsmall) c0.le) (by positivity))
    have hm := average_shifts T k χ N H (A*B) hind hka
    have tc : (T.card:ℝ)=(U.card:ℝ)*B := by simp [T]
    rw [tc] at hm
    change (U.card:ℝ)*B*‖win χ N H‖ ≤ ‖avg χ N U B H‖ + (U.card:ℝ)*B*(2*M) at hm
    have hh : ‖avg χ N U B H‖ ≤ (U.card:ℝ)*B*(K*(H:ℝ)^(alpha r)*(p:ℝ)^(gamma r ε)) := by
      subst r
      exact havg p H hp hsq χ N hc hlo hhi
    apply (mul_le_mul_iff_right₀ wpos).mp
    apply hm.trans <| (add_le_add_left hh _).trans ?_
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ wpos.le
    have hk' := mul_le_mul_of_nonneg_right cK
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg H) (alpha r)) (Real.rpow_nonneg (Nat.cast_nonneg p) (gamma r ε)))
    dsimp [M]
    linarith only [hk']
open PetrowYoungBlue
/-- Exactly the frozen Burgess exponents, interval, and character interface
for squarefree integers squared and primitive characters. Uniform in p,N,H. -/
theorem raw_primitive_powerful_cubefree (r:ℕ) (ε:ℝ) (hr:1≤r) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (p N H:ℕ) (χ:ℕ→ℂ), 1<p → Squarefree p → 1≤H →
    χ 1=1 → (∀ n, ¬n.Coprime (p^2) → χ n=0) →
    (∀ m n, χ (m*n)=χ m*χ n) → (∀ n, χ (n+p^2)=χ n) →
    (∃ n, n.Coprime (p^2) ∧ χ n≠1) →
    (∀ d:ℕ, 1≤d → d<p^2 → d∣p^2 →
      ∃ a b:ℕ, a.Coprime (p^2) ∧ b.Coprime (p^2) ∧ a%d=b%d ∧ χ a≠χ b) →
    ‖∑ n∈Icc (N+1) (N+H), χ n‖ ≤ C*(H:ℝ)^(1-1/(r:ℝ))*
      ((p^2:ℕ):ℝ)^(((r:ℝ)+1)/(4*(r:ℝ)^2)+ε) := by
  by_cases h : r=1
  · subst r
    obtain ⟨C,hC,ht⟩:=PetrowYoungEndpoint.burgess_one ε hε
    refine ⟨C,hC,?_⟩
    intro p N H χ hp hsq hH h₁ h₀ hm hP hne _
    exact ht (p^2) N H χ (by nlinarith) hH h₁ h₀ hm hP hne
  · have hr₂:2≤r := by omega
    obtain ⟨C,hC,ht⟩:=burgess_powerful_cubefree hr₂ hε
    refine ⟨C,hC,?_⟩
    intro p N H χ hp hsq hH h₁ h₀ hm hP hne hprim
    letI : NeZero p := ⟨by omega⟩
    letI : NeZero (p^2) := ⟨pow_ne_zero _ (by omega)⟩
    let ψ := ofPeriodic χ h₁ (q:=p^2) h₀ hm hP
    have hc : ψ.IsPrimitive := ofPeriodic_primitive χ h₁ h₀ hm hP hprim
    have hf := ht p hp hsq ψ hc H ((N+1:ℕ):ZMod (p^2))
    have eq : (∑ n∈Icc (N+1) (N+H), χ n)=win ψ ((N+1:ℕ):ZMod (p^2)) H := by
      have hI : Icc (N+1) (N+H)=Ico (N+1) (N+H+1) := by ext n;simp only [mem_Icc,mem_Ico];omega
      rw [hI,sum_Ico_eq_sum_range]
      rw [show N+H+1-(N+1)=H by omega]
      unfold win
      apply sum_congr rfl
      intro i _
      rw [←Nat.cast_add]
      exact (ofPeriodic_apply χ h₁ h₀ hm hP _).symm
    have eg : ((p^2:ℕ):ℝ)^(((r:ℝ)+1)/(4*(r:ℝ)^2)+ε)=(p:ℝ)^(gamma r ε) := by
      rw [Nat.cast_pow,←Real.rpow_two (p:ℝ),←Real.rpow_mul (Nat.cast_nonneg p)]
      congr 1;dsimp [gamma];ring
    rw [eq,eg];exact hf
end
end PetrowYoungComposite
#print axioms PetrowYoungComposite.raw_primitive_powerful_cubefree

