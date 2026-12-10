import PetrowYoungBlueFiniteFieldRank
open Finset
open scoped Classical
namespace PetrowYoungField
noncomputable section
set_option maxHeartbeats 800000

lemma spectral_radius {a R C:ℝ} (hR:0<R) (h:∀ n:ℕ,a^n≤C*R^n):a≤R:=by
  by_contra! hz
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt C ((one_lt_div hR).mpr hz)
  rw [div_pow,lt_div_iff₀ (pow_pos hR _)] at hn
  exact (not_lt_of_ge (h n)) hn

/-- Two characteristic values may have arbitrary relative phase.  Adjacent
power sums separate unequal roots without any Diophantine approximation. -/
theorem two_roots (a b:ℂ) (R C:ℝ) (hR:0<R) (hC:0≤C)
    (h:∀ n:ℕ,‖a^n+b^n‖≤C*R^n):‖a‖≤R ∧ ‖b‖≤R:=by
  have one (u v:ℂ) (H:∀ n:ℕ,‖u^n+v^n‖≤C*R^n):‖u‖≤R:=by
    by_cases e:u=v
    · subst v;apply spectral_radius (C:=C/2) hR;intro n
      have hh:=H n
      rw [←two_mul,norm_mul,norm_pow] at hh
      norm_num at hh;linarith only [hh]
    · have hu:0<‖u-v‖:=norm_pos_iff.mpr (sub_ne_zero.mpr e)
      apply spectral_radius (C:=C*(R+‖v‖)/‖u-v‖) hR;intro n
      have id:(u-v)*u^n=(u^(n+1)+v^(n+1))-v*(u^n+v^n):=by simp only [pow_succ];ring
      have h1:‖u-v‖*‖u‖^n≤C*(R+‖v‖)*R^n:=by
        calc
          _ = ‖(u-v)*u^n‖:=by rw [norm_mul,norm_pow]
          _ = _:=congrArg norm id
          _ ≤ _:=norm_sub_le _ _
          _ ≤ C*R^(n+1)+‖v‖*(C*R^n):=by rw [norm_mul];exact add_le_add (H _) (mul_le_mul_of_nonneg_left (H _) (norm_nonneg _))
          _ = _:=by rw [pow_succ];ring
      apply (mul_le_mul_iff_right₀ hu).mp
      calc
        _ = ‖u-v‖*‖u‖^n:=by ring
        _ ≤ _:=h1
        _ = _:=by field_simp
  exact ⟨one a b h,one b a (by intro n;simpa only [add_comm] using h n)⟩

theorem ranktwo_trace_bound (a b:ℂ) {R C:ℝ} (hR:0<R) (hC:0≤C)
    (h:∀ n:ℕ,‖a^n+b^n‖≤C*R^n):‖a+b‖≤2*R:=by
  obtain ⟨ha,hb⟩:=two_roots a b R C hR hC h
  exact (norm_add_le _ _).trans (by linarith)
end
end PetrowYoungField
#print axioms PetrowYoungField.ranktwo_trace_bound