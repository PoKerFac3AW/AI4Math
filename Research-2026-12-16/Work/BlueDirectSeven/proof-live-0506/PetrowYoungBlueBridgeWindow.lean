import PetrowYoungBlueBridge

open Finset PetrowYoungOptimize PetrowYoungInterval PetrowYoungParameters PetrowYoungAverage
open PetrowYoungComposite
open scoped Classical
namespace PetrowYoungBridge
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
theorem burgess_from_moment {r:ℕ} (hr:2≤r) (E:ℕ→Prop)
    (family:∀ (p:ℕ) [NeZero p] [NeZero (p^2)],1<p → E p → ∀ χ:DirichletCharacter ℂ (p^2), χ.IsPrimitive → momentOK p r χ)
    {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (p:ℕ) [NeZero p] [NeZero (p^2)] (hp:1<p) (hsq:E p)
      (χ:DirichletCharacter ℂ (p^2)), χ.IsPrimitive → ∀ (H:ℕ) (N:ZMod (p^2)),
      ‖win χ N H‖ ≤ C*(H:ℝ)^(alpha r)*(p:ℝ)^(gamma r ε) := by
  classical
  obtain ⟨s,hs⟩ : ∃s:ℕ, r=s+1 := ⟨r-1,by omega⟩
  obtain ⟨K,hK,havg⟩ := average_from_moment s E (hs ▸ family) ε hε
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
end
end PetrowYoungBridge
#print axioms PetrowYoungBridge.burgess_from_moment
