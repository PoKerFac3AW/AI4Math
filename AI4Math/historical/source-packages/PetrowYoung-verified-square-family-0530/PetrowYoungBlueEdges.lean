import PetrowYoungBlueOptimize
open Finset PetrowYoungOptimize PetrowYoungInterval PetrowYoungParameters
open scoped Classical
namespace PetrowYoungEdges
noncomputable section

private lemma win_trivial {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (N:ZMod q) (H:ℕ) :
    ‖win χ N H‖≤H := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range H, (1:ℝ) := sum_le_sum fun i _ => χ.norm_le_one _
    _ = _ := by simp

theorem small {p H r:ℕ} [Fact p.Prime] [NeZero (p^2)] (hr:1≤r) (ε:ℝ) (he:0<ε)
    (χ:DirichletCharacter ℂ (p^2)) (N:ZMod (p^2)) (hh:H<64*Blen p r) :
    ‖win χ N H‖ ≤ 64*(H:ℝ)^(alpha r)*(p:ℝ)^(gamma r ε) := by
  have hp : p.Prime := Fact.out
  have p1 : (1:ℝ)≤p := by exact_mod_cast hp.one_le
  have rr : (1:ℝ)≤r := by exact_mod_cast hr
  have rpos := zero_lt_one.trans_le rr
  by_cases H0 : H=0
  · subst H;simp [win];positivity
  have hpos : 0<(H:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero H0
  have hB : (Blen p r:ℝ) ≤ (p:ℝ)^(1/(r:ℝ)) := Nat.floor_le (by positivity)
  have h' : (H:ℝ)≤64*(p:ℝ)^(1/(r:ℝ)) :=
    (show (H:ℝ)≤64*(Blen p r:ℝ) by exact_mod_cast hh.le).trans (mul_le_mul_of_nonneg_left hB (by norm_num))
  have hpow := Real.rpow_le_rpow hpos.le h' (by positivity: 0≤1/(r:ℝ))
  rw [Real.mul_rpow (by norm_num) (by positivity), ←Real.rpow_mul (Nat.cast_nonneg p)] at hpow
  have e : (1/(r:ℝ))*(1/r)≤gamma r ε := by
    dsimp [gamma];field_simp; nlinarith [mul_nonneg he.le (sq_nonneg (r:ℝ))]
  have h64 : (64:ℝ)^(1/(r:ℝ))≤64 := by
    conv_rhs => rw [←Real.rpow_one (64:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one rpos).mpr rr)
  have hQ := Real.rpow_le_rpow_of_exponent_le p1 e
  have hhpow := hpow.trans (mul_le_mul h64 hQ (by positivity) (by norm_num))
  apply (win_trivial χ N H).trans
  calc
    (H:ℝ) = (H:ℝ)^(alpha r)*(H:ℝ)^(1/(r:ℝ)) := by
      rw [← Real.rpow_add hpos,show alpha r+1/(r:ℝ)=1 by dsimp [alpha];ring,Real.rpow_one]
    _ ≤ (H:ℝ)^(alpha r)*(64*(p:ℝ)^(gamma r ε)) := mul_le_mul_of_nonneg_left hhpow (by positivity)
    _ = _ := by ring

theorem long {p H r:ℕ} [Fact p.Prime] [NeZero (p^2)] (hr:1≤r) (ε:ℝ) (he:0<ε)
    (χ:DirichletCharacter ℂ (p^2)) (hc:χ.IsPrimitive) (N:ZMod (p^2))
    (hh:(p:ℝ)^(1+1/(2*(r:ℝ))) ≤ H) :
    ‖win χ N H‖ ≤ (1+ε⁻¹)*(H:ℝ)^(alpha r)*(p:ℝ)^(gamma r ε) := by
  have hp : p.Prime := Fact.out
  have p1 : (1:ℝ)≤p := by exact_mod_cast hp.one_le
  have ppos := zero_lt_one.trans_le p1
  have rr : (1:ℝ)≤r := by exact_mod_cast hr
  have rpos := zero_lt_one.trans_le rr
  have hα : 0≤alpha r := by dsimp [alpha]; rw [sub_nonneg,div_le_iff₀ rpos];linarith
  have hhα := Real.rpow_le_rpow (Real.rpow_nonneg ppos.le _) hh hα
  rw [←Real.rpow_mul ppos.le] at hhα
  have e : (1+1/(2*(r:ℝ)))*alpha r+gamma r ε=1+2*ε := by
    dsimp [alpha,gamma];field_simp <;> ring
  have hlog : 1+Real.log ((p:ℝ)^2) ≤ (1+ε⁻¹)*(p:ℝ)^(2*ε) := by
    have hh₁ := Real.log_natCast_le_rpow_div p (show 0<2*ε by positivity)
    have hh₂ := Real.one_le_rpow p1 (show 0≤2*ε by positivity)
    rw [Real.log_pow,add_mul,one_mul];push_cast
    field_simp at hh₁ ⊢; nlinarith
  have hq : 1<p^2 := by have := hp.two_le;nlinarith
  have hPV := PetrowYoungPV.primitive_polya_vinogradov hq χ hc N H
  rw [Nat.cast_pow,Real.sqrt_sq ppos.le] at hPV
  apply hPV.trans
  calc
    _ ≤ (p:ℝ)*((1+ε⁻¹)*(p:ℝ)^(2*ε)) := mul_le_mul_of_nonneg_left hlog ppos.le
    _ = (1+ε⁻¹)*(p:ℝ)^((1+1/(2*(r:ℝ)))*alpha r)*(p:ℝ)^(gamma r ε) := by
      rw [mul_assoc,←Real.rpow_add ppos,e,Real.rpow_add ppos,Real.rpow_one];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhα (by positivity)) (by positivity)

end
end PetrowYoungEdges
#print axioms PetrowYoungEdges.long

