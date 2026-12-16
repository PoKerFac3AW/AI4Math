import PetrowYoungBlueFiniteFieldPowers
import PetrowYoungBlueFiniteFieldTraceRatio
open Finset Polynomial PetrowYoungField PetrowYoungStepanov
open scoped Classical
namespace PetrowYoungWeil
noncomputable section
set_option maxHeartbeats 1100000

theorem extension_bound {p n:ℕ} [Fact p.Prime] (hp:3≤p) (hn:0<n) (a b c d:ZMod p)
    (hab:b≠a) (hac:c≠a) (had:d≠a) (χ:MulChar (ZMod p) ℂ) (hχ:χ≠1):
    ‖logCoeff (quadNodes a b c d) (quadChars χ) (2*n)‖≤(4+128*((p-1:ℕ):ℝ)^3)*(p:ℝ)^n:=by
  classical
  let F:=GaloisField p (2*n)
  letI:Fintype F:= Fintype.ofFinite F
  have e:2*n≠0:=by omega
  have hr:Module.finrank (ZMod p) F=2*n:=GaloisField.finrank p e
  have hc:Fintype.card F=p^(2*n):=by rw [←Nat.card_eq_fintype_card];exact GaloisField.card p _ e
  have hmap (x y:ZMod p) (h:x≠y):algebraMap (ZMod p) F (x-y)≠0:=(_root_.map_ne_zero _).mpr (sub_ne_zero.mpr h)
  have h:=lift_character_sqrt (j:=n) hp hc (hmap b a hab) (hmap c a hac) (hmap d a had) χ hχ
  have t:=trace_ratio (F:=F) a b c d χ
  rw [hr] at t;rw [t]
  exact_mod_cast h

/-- The order-independent genuine Weil bound on the complete four-point
rational character sum over the prime field. -/
theorem quartic_prime {p:ℕ} [Fact p.Prime] (hp:3≤p) (a b c d:ZMod p)
    (hz:Function.Injective (quadNodes a b c d)) (χ:MulChar (ZMod p) ℂ) (hχ:χ≠1):
    ‖∑ x:ZMod p,χ (PetrowYoungBalancedDigit.quad a b x)/χ (PetrowYoungBalancedDigit.quad c d x)‖≤1+2*Real.sqrt p:=by
  obtain ⟨u,v,hev,ht⟩:=quartic_euler hz χ hχ
  have hab:b≠a:=by simpa [quadNodes] using (hz.ne (by decide:(1:Fin 4)≠0))
  have hac:c≠a:=by simpa [quadNodes] using (hz.ne (by decide:(2:Fin 4)≠0))
  have had:d≠a:=by simpa [quadNodes] using (hz.ne (by decide:(3:Fin 4)≠0))
  let C:ℝ:=5+128*((p-1:ℕ):ℝ)^3
  have hp':(1:ℝ)≤p:=by exact_mod_cast (show 1≤p by omega)
  have hpow:∀n:ℕ,‖(u^2)^n+(v^2)^n‖≤ C*(p:ℝ)^n:=by
    intro n;cases n with
    | zero=>
      simp only [pow_zero,mul_one];have hh:=norm_add_le (1:ℂ) 1
      rw [norm_one] at hh;dsimp [C];nlinarith only [hh,show 0≤((p-1:ℕ):ℝ)^3 by positivity]
    | succ n=>
      have ext:=extension_bound hp (Nat.succ_pos n) a b c d hab hac had χ hχ
      rw [ht _ (by omega),norm_neg] at ext
      rw [←pow_mul,←pow_mul]
      have h:‖u^(2*(n+1))+v^(2*(n+1))‖≤‖1+u^(2*(n+1))+v^(2*(n+1))‖+1:=by
        calc
          _ = ‖(1+u^(2*(n+1))+v^(2*(n+1)))-1‖:=by congr 1;ring
          _ ≤ _:=by simpa using norm_sub_le (1+u^(2*(n+1))+v^(2*(n+1))) 1
      have pm:(1:ℝ)≤(p:ℝ)^(n+1):=one_le_pow₀ hp'
      change ‖1+u^(2*(n+1))+v^(2*(n+1))‖≤(4+128*((p-1:ℕ):ℝ)^3)*(p:ℝ)^(n+1) at ext
      calc
        _ ≤ ((4+128*((p-1:ℕ):ℝ)^3)*(p:ℝ)^(n+1))+1:=h.trans (add_le_add ext le_rfl)
        _ ≤ ((4+128*((p-1:ℕ):ℝ)^3)*(p:ℝ)^(n+1))+(p:ℝ)^(n+1):=add_le_add le_rfl pm
        _ = _:=by dsimp only [C];ring
  obtain ⟨hu,hv⟩:=two_roots (u^2) (v^2) p C (by positivity) (by dsimp [C];positivity) hpow
  rw [norm_pow] at hu hv
  have hu':‖u‖≤Real.sqrt p:=by nlinarith only [hu,Real.sq_sqrt (Nat.cast_nonneg p),Real.sqrt_nonneg (p:ℝ),norm_nonneg u]
  have hv':‖v‖≤Real.sqrt p:=by nlinarith only [hv,Real.sq_sqrt (Nat.cast_nonneg p),Real.sqrt_nonneg (p:ℝ),norm_nonneg v]
  rw [hev,norm_neg]
  calc
    _ ≤ ‖1+u‖+‖v‖:=norm_add_le _ _
    _ ≤ _:=by have :=norm_add_le (1:ℂ) u;rw [norm_one] at this;linarith
end
end PetrowYoungWeil
#print axioms PetrowYoungWeil.quartic_prime