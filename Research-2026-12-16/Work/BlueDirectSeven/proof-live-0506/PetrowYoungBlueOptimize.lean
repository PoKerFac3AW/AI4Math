import PetrowYoungBlueParameters
open Finset
open scoped Classical
namespace PetrowYoungOptimize
noncomputable section

/-- Normalization of the 2r-th-powered Burgess amplifier. Exponents are
written with s=r-1 to avoid truncated-natural-power cancellation. -/
theorem normalize (s:ℕ) {X U H B C:ℝ} (hu:0<U) (hH:0≤H) (hb:0<B) (hc:0≤C)
    (h : X^(2*(s+1)) ≤ (U*H)^(2*s)*(H*U)*C*B^(s+1))
    (hU : H≤256*B*U) :
    X^(2*(s+1))*B^s ≤ (U*B)^(2*(s+1)) * (256*H^(2*s)*C) := by
  calc
    _ ≤ ((U*H)^(2*s)*(H*U)*C*B^(s+1))*B^s := mul_le_mul_of_nonneg_right h (pow_nonneg hb.le _)
    _ = ((U*H)^(2*s)*U*C*B^(s+1)*B^s)*H := by ring
    _ ≤ ((U*H)^(2*s)*U*C*B^(s+1)*B^s)*(256*B*U) := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = _ := by simp only [Nat.mul_add,Nat.mul_one,pow_add,mul_pow,pow_succ];ring

def alpha (r:ℕ) : ℝ := 1-1/(r:ℝ)
def gamma (r:ℕ) (ε:ℝ) : ℝ := ((r:ℝ)+1)/(2*(r:ℝ)^2)+2*ε

/-- Extract the *exact* Burgess exponents on H and p from the powered estimate.
There is no loss from the large shifts or from integer rounding in the exponent. -/
theorem extract (s:ℕ) {p H B U X D:ℝ} (hp:0<p) (hH:0<H) (hB:0<B) (hU:0<U) (hX:0≤X)
    (hD:0<D) (ε:ℝ)
    (hfloor:p^(1/((s+1:ℕ):ℝ))≤2*B)
    (hh : X^(2*(s+1))*B^s ≤ (U*B)^(2*(s+1)) *
      (D*H^(2*s)*p^(2+4*((s+1:ℕ):ℝ)*ε))) :
    X ≤ U*B*(max 1 (D*2^s)*H^(alpha (s+1))*p^(gamma (s+1) ε)) := by
  let r:ℝ := s+1
  let K := max 1 (D*2^s)
  have rpos : 0<r := by dsimp [r];positivity
  have kr : 0<2*(s+1) := by omega
  have k1 : (1:ℝ)≤K := le_max_left ..
  have kpos : 0<K := zero_lt_one.trans_le k1
  have hf := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hfloor s
  have hpow : p^((s:ℝ)/r) ≤ 2^s*B^s := by
    rw [←Real.rpow_natCast (p ^ (1/((s+1:ℕ):ℝ))) s, ←Real.rpow_mul hp.le,mul_pow] at hf
    convert hf using 2 <;> push_cast <;> dsimp [r] <;> ring
  have hα : (H^(alpha (s+1)))^(2*(s+1))=H^(2*s) := by
    rw [←Real.rpow_natCast (H^(alpha (s+1))) _,←Real.rpow_mul hH.le,←Real.rpow_natCast H (2*s)]
    congr 1
    simp only [alpha,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    field_simp <;> ring
  have hγ : (p^(gamma (s+1) ε))^(2*(s+1))=p^((r+1)/r+4*r*ε) := by
    rw [←Real.rpow_natCast (p^(gamma (s+1) ε)) _,←Real.rpow_mul hp.le]
    congr 1
    dsimp [gamma,r];push_cast;field_simp <;> ring
  have hsplit : (p^(2+4*((s+1:ℕ):ℝ)*ε))=p^((s:ℝ)/r)*p^((r+1)/r+4*r*ε) := by
    rw [←Real.rpow_add hp];congr 1;dsimp [r];push_cast;field_simp <;> ring
  have hK : D*2^s ≤ K^(2*(s+1)) := (le_max_right ..).trans
    (le_self_pow₀ k1 (by omega))
  have hmain : D*H^(2*s)*p^(2+4*((s+1:ℕ):ℝ)*ε)
       ≤ B^s*(K*H^(alpha (s+1))*p^(gamma (s+1) ε))^(2*(s+1)) := by
    rw [hsplit]
    calc
      _ ≤ D*H^(2*s)*((2^s*B^s)*p^((r+1)/r+4*r*ε)) := by gcongr
      _ = (D*2^s)*(B^s*H^(2*s)*p^((r+1)/r+4*r*ε)) := by ring
      _ ≤ K^(2*(s+1))*(B^s*H^(2*s)*p^((r+1)/r+4*r*ε)) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by simp only [mul_pow,hα,hγ];ring
  have he := hh.trans (mul_le_mul_of_nonneg_left hmain (pow_nonneg (mul_pos hU hB).le _))
  have hcancel : X^(2*(s+1))≤(U*B*(K*H^(alpha (s+1))*p^(gamma (s+1) ε)))^(2*(s+1)) := by
    apply (mul_le_mul_iff_left₀ (pow_pos hB s)).mp
    simpa only [mul_pow,mul_left_comm,mul_comm,mul_assoc] using he
  exact (pow_le_pow_iff_left₀ hX (by positivity) kr.ne').mp hcancel

end
end PetrowYoungOptimize
#print axioms PetrowYoungOptimize.extract

