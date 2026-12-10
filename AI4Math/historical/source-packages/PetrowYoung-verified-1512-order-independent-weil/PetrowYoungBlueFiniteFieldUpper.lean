import PetrowYoungBlueKummerTwist
open Finset Polynomial
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 950000
variable {F X:Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype X]
theorem unit_character_norm (χ:MulChar F ℂ) (u:Fˣ):‖χ (u:F)‖=1:=by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.card_pos (α:=Fˣ)).ne').mp ?_
  rw [←norm_pow,←map_pow,←Units.val_pow_eq_pow_val,pow_card_eq_one',Units.val_one,map_one,norm_one]
theorem unit_twist_identity (m:ℕ) (g:X→F) (χ:MulChar F ℂ) (hm:∀y:Fˣ,χ ((y:F)^m)=1):
    (∑ c:Fˣ,χ (c:F)*(twistCount m g c:ℂ))=(Fintype.card Fˣ:ℂ)*(∑ x:X,χ (g x)):=by
  classical
  rw [←twist_identity m g χ hm]
  let e:Fˣ≃{c:F//c∈univ.erase 0}:={
    toFun:=fun c=>⟨c,mem_erase.mpr ⟨c.ne_zero,mem_univ _⟩⟩,
    invFun:=fun c=>Units.mk0 c.val (mem_erase.mp c.prop).1,
    left_inv:=fun _=>Units.ext rfl,right_inv:=fun _=>Subtype.ext rfl}
  let f (c:F):=χ c*(twistCount m g c:ℂ)
  have hh:(∑ c:Fˣ,f (c:F))=∑ c:{c:F//c∈univ.erase 0},f c.val:=e.sum_comp (fun c=>f c.val)
  change (∑ c:Fˣ,f (c:F))=∑ c:F,f c
  rw [hh,sum_coe_sort];apply sum_subset (erase_subset ..)
  intro c _ hc;have h:c=0:=by simpa using hc
  subst c;simp only [f,χ.map_nonunit (not_isUnit_zero:¬IsUnit (0:F)),zero_mul]

/-- An *upper* bound for every twist is all that is required: center by
that upper bound (the nontrivial character has mean zero), so its
L¹ cost is exactly the known total defect, not the maximum lower error. -/
theorem from_upper_twists (m:ℕ) (g:X→F) (χ:MulChar F ℂ) (hχ:χ≠1)
    (hm:∀y:Fˣ,χ ((y:F)^m)=1) (U:ℝ) (hU:∀c:Fˣ,(twistCount m g c:ℝ)≤U):
    ‖∑ x:X,χ (g x)‖≤U-((univ.filter (fun x:X=>g x≠0)).card:ℝ):=by
  classical
  let t (c:Fˣ):ℝ:=twistCount m g c
  let N:ℕ:=(univ.filter (fun x:X=>g x≠0)).card
  have bz:=unit_twist_identity m g χ hm
  have tr:=unit_twist_identity m g (1:MulChar F ℂ) (fun y=>by simp [MulChar.one_apply,pow_ne_zero _ y.ne_zero])
  have h1 (c:Fˣ):(1:MulChar F ℂ) (c:F)=1:=by simp [MulChar.one_apply,c.isUnit]
  have h2 (x:X):(1:MulChar F ℂ) (g x)=if g x≠0 then 1 else 0:=by
    by_cases h:g x=0
    · rw [if_neg (not_not.mpr h),h];exact (1:MulChar F ℂ).map_nonunit (by simp)
    · rw [if_pos h];exact MulChar.one_apply (isUnit_iff_ne_zero.mpr h)
  simp_rw [h1,one_mul,h2,←sum_filter] at tr
  have T:(∑ c:Fˣ,t c)=(Fintype.card Fˣ:ℝ)*N:=by
    change (∑ c:Fˣ,(twistCount m g c:ℝ))=_
    exact_mod_cast (by simpa [N] using tr : (∑ c:Fˣ,(twistCount m g c:ℂ))=(Fintype.card Fˣ:ℂ)*N)
  have zmean:(∑ c:Fˣ,χ (c:F))=0:=by
    obtain ⟨u,hu⟩:=MulChar.ne_one_iff.mp hχ
    apply eq_zero_of_mul_eq_self_left hu
    simp only [mul_sum,←map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft u) (fun y:Fˣ=>χ (y:F))
  have e:(∑ c:Fˣ,χ (c:F)*((t c:ℂ)-U))=(Fintype.card Fˣ:ℂ)*(∑ x:X,χ (g x)):=by
    simp_rw [mul_sub];rw [sum_sub_distrib,←sum_mul,zmean,zero_mul,sub_zero];exact bz
  have hh (c:Fˣ):‖χ (c:F)*((t c:ℂ)-U)‖=U-t c:=by
    rw [norm_mul,unit_character_norm,one_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hU c))];ring
  have hb:(Fintype.card Fˣ:ℝ)*‖∑ x:X,χ (g x)‖≤(Fintype.card Fˣ:ℝ)*(U-N):=by
    calc
      _ = ‖(Fintype.card Fˣ:ℂ)*(∑ x:X,χ (g x))‖:=by simp
      _ = _:=congrArg norm e.symm
      _ ≤ _:=norm_sum_le _ _
      _ = _:=by simp_rw [hh];rw [sum_sub_distrib,T];simp [mul_sub,nsmul_eq_mul]
  exact le_of_mul_le_mul_left hb (by exact_mod_cast Fintype.card_pos)
end
end PetrowYoungField
#print axioms PetrowYoungField.from_upper_twists