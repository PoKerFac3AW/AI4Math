import PetrowYoungBlueHighHasseSpecialize
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
open Finset Polynomial
open scoped Classical
open PetrowYoungStepanov (Bi symbols)
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 1100000
variable {r:ℕ} {F:Type*} [Field F] [Fintype F]

/-- The formal Hasse-linear constraints imply an actual D-fold zero of the
nonzero univariate auxiliary polynomial at each point of the twist.  Work
directly in F[X]/(X−x)^D, valid even when D ≥ characteristic. -/
theorem multiplicity {p n Q L D A B m:ℕ} [Fact p.Prime] [CharP F p]
    (eQ:Q=p^n) (hD:D≤Q) (a b:Fin r→F) (i:Fin r) (hi:a i=0) (θ x:F) (coeffs:symbols A B m→F) (hx:x^Q=x)
    (hTw:(block a).eval x^L=θ*((block b).eval x)^L) (hd:(tot a b).eval x≠0)
    (ha:∀j<D,(con L a b θ coeffs).coeff j=0):
    (X-C x)^D∣auxPoly Q L a b i coeffs:=by
  let V:F[X]:=(X-C x)^D
  let S:=AdjoinRoot V
  let ρ:F[X]→+*S:=AdjoinRoot.mk V
  let ι:F→+*S:=AdjoinRoot.of V
  let u:S:=AdjoinRoot.root V
  let H:=(tot a b).eval x
  let t:S:=(u-ι x)*ι H⁻¹
  have xmap:ρ X=u:=rfl
  have cmap (z:F):ρ (C z)=ι z:=rfl
  have base:(u-ι x)^D=0:=by
    have hh:ρ ((X-C x)^D)=0:=AdjoinRoot.mk_self (f:=V)
    simpa only [map_pow,map_sub,xmap,cmap] using hh
  have ht:t^D=0:=by rw [show t=(u-ι x)*ι H⁻¹ from rfl,mul_pow,base,zero_mul]
  have eu:ι x+ι H*t=u:=by
    have hh:ι H*ι H⁻¹=1:=by rw [←map_mul,mul_inv_cancel₀ hd,map_one]
    dsimp only [t];linear_combination (u-ι x)*hh
  have hq:(u-ι x)^Q=0:=by
    rw [show Q=D+(Q-D) by omega,pow_add,base,zero_mul]
  have hqn:(X-C x:F[X])^Q=X^Q-C (x^Q):=by
    rw [eQ,sub_pow_char_pow];simp only [map_pow]
  have he:=congrArg ρ hqn
  change ρ ((X-C x)^Q)=ρ (X^Q-C (x^Q)) at he
  simp only [map_sub,map_pow,xmap,cmap] at he
  rw [←map_pow, hx] at he
  change (u-ι x)^Q=u^Q-ι x at he
  rw [hq] at he
  have hu2:u^Q=ι x:=sub_eq_zero.mp he.symm
  have su:=specialize Q L a b i hi θ x coeffs ι t hTw (by change (ι x+ι H*t)^Q=ι x;rw [eu,hu2])
  let φ:Bi F→+*S:=eval₂RingHom (ι.comp (evalRingHom x)) t
  change (auxPoly Q L a b i coeffs).eval₂ ι (ι x+ι H*t)=_*φ _ at su
  obtain ⟨q,hq'⟩:=X_pow_dvd_iff.mpr ha
  have zh:φ (con L a b θ coeffs)=0:=by
    rw [hq',map_mul,map_pow,show φ X=t by simp [φ],ht,zero_mul]
  rw [zh,mul_zero,eu] at su
  apply (AdjoinRoot.mk_eq_zero (f:=V)).mp
  rw [←AdjoinRoot.aeval_eq]
  exact su
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.multiplicity