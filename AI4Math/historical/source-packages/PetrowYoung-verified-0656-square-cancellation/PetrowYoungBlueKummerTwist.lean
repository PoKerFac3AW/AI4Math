import PetrowYoungBlueFiniteFieldCoeff
open Finset Polynomial
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 900000
variable {F X:Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype X]
/-- The unit-y affine Kummer point count; g=0 contributes only in the zero twist,
which every multiplicative character on a field annihilates. -/
def twistCount (m:ℕ) (g:X→F) (c:F):ℕ:=∑ x:X,∑ y:Fˣ,if c*(y:F)^m=g x then 1 else 0

theorem twist_identity (m:ℕ) (g:X→F) (χ:MulChar F ℂ) (hm:∀ y:Fˣ,χ ((y:F)^m)=1):
    (∑ c:F,χ c*(twistCount m g c:ℂ))=(Fintype.card Fˣ:ℂ)*(∑ x:X,χ (g x)):=by
  classical
  have each (x:X) (y:Fˣ):(∑ c:F,if c*(y:F)^m=g x then χ c else 0)=χ (g x):=by
    have hy:(y:F)^m≠0:=pow_ne_zero _ y.ne_zero
    have eq (c:F):c*(y:F)^m=g x ↔ c=g x/(y:F)^m:=(eq_div_iff hy).symm
    simp_rw [eq];rw [sum_ite_eq',if_pos (mem_univ _)]
    have h:=congrArg χ (div_mul_cancel₀ (g x) hy)
    simpa only [map_mul,hm y,mul_one] using h
  calc
    _ =∑ c:F,∑ x:X,∑ y:Fˣ, if c*(y:F)^m=g x then χ c else 0:=by
      apply sum_congr rfl;intro c _;unfold twistCount;push_cast
      rw [mul_sum];apply sum_congr rfl;intro x _;rw [mul_sum]
      apply sum_congr rfl;intro y _;by_cases h:c*(y:F)^m=g x <;> simp [h]
    _ = ∑ x:X,∑ y:Fˣ,χ (g x):=by
      rw [sum_comm];apply sum_congr rfl;intro x _;rw [sum_comm];simp_rw [each x]
    _ = _:=by simp [nsmul_eq_mul,mul_sum]

theorem from_twist_count (m:ℕ) (g:X→F) (χ:MulChar F ℂ) (hχ:χ≠1)
    (hm:∀y:Fˣ,χ ((y:F)^m)=1) (main:ℂ) (B:ℝ) (hB:0≤B)
    (h:∀ c:F,c≠0→‖(twistCount m g c:ℂ)-main‖≤B):
    ‖∑ x:X,χ (g x)‖≤B:=by
  have z0:χ 0=0:=χ.map_nonunit (by simp)
  have id:=twist_identity m g χ hm
  have center:(∑ c:F,χ c*((twistCount m g c:ℂ)-main))=(Fintype.card Fˣ:ℂ)*(∑ x:X,χ (g x)):=by
    simp_rw [mul_sub];rw [sum_sub_distrib,←sum_mul,MulChar.sum_eq_zero_of_ne_one hχ,zero_mul,sub_zero,id]
  have ht (c:F):‖χ c*((twistCount m g c:ℂ)-main)‖ ≤ (if c=0 then 0 else B):=by
    by_cases hc:c=0
    · subst c;simp [z0]
    · rw [if_neg hc,norm_mul]
      obtain ⟨u,hu⟩:=isUnit_iff_ne_zero.mpr hc
      have hu':‖χ c‖=1:=by
        rw [←hu]
        refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.card_pos (α:=Fˣ)).ne').mp ?_
        rw [←norm_pow,←map_pow,←Units.val_pow_eq_pow_val,pow_card_eq_one',Units.val_one,map_one,norm_one]
      rw [hu',one_mul];exact h c hc
  have sumB:(∑ c:F,if c=0 then 0 else B)=(Fintype.card Fˣ:ℝ)*B:=by
    have he (c:F):(if c=0 then 0 else B)=if c≠0 then B else 0:=by by_cases hc:c=0 <;> simp [hc]
    simp_rw [he];rw [←sum_filter]
    have e:univ.filter (fun c:F=>c≠0)=univ.erase 0:=by ext c;simp
    rw [e,sum_const,nsmul_eq_mul,Fintype.card_units,card_erase_of_mem (mem_univ _),card_univ]
  have hnorm:(Fintype.card Fˣ:ℝ)*‖∑ x:X,χ (g x)‖≤(Fintype.card Fˣ:ℝ)*B:=by
    calc
      _ = ‖(Fintype.card Fˣ:ℂ)*(∑ x:X,χ (g x))‖:=by simp
      _ = _ :=congrArg norm center.symm
      _ ≤ _ :=norm_sum_le _ _
      _ ≤ _ :=(sum_le_sum fun c _=>ht c).trans_eq sumB
  exact le_of_mul_le_mul_left hnorm (by exact_mod_cast Fintype.card_pos)
end
end PetrowYoungField
#print axioms PetrowYoungField.from_twist_count