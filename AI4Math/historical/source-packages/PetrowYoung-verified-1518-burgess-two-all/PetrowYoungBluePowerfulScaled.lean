import PetrowYoungBluePowerfulMoments
import PetrowYoungBlueOddPowerMoment
open Finset PetrowYoungMoment PetrowYoungWeights PetrowYoungGeneral PetrowYoungParameters PetrowYoungInterval PetrowYoungCoalesced
open scoped Classical
namespace PetrowYoungCRT
noncomputable section
set_option maxHeartbeats 900000
theorem powerful_M {q:ℕ} [NeZero q] (hq:1<q) (hw:powerful q)
    (χ:DirichletCharacter ℂ q) (hc:χ.IsPrimitive):
    let B:=Blen q 4
    (∑ x:ZMod q,‖∑ j:Fin B,χ (x-sh (p:=q) j)‖^4)≤48*(q.divisors.card:ℝ)^9*(q:ℝ)*(B:ℝ)^2:=by
  let B:=Blen q 4
  let τ:ℝ:=q.divisors.card
  have hτ:1≤τ:=by
    dsimp [τ];exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne q⟩⟩:1≤q.divisors.card)
  have ha:2^q.primeFactors.card≤q.divisors.card:=by
    rw [Nat.card_divisors (NeZero.ne q),←Finset.prod_const]
    apply prod_le_prod';intro p hp
    have h:q.factorization p≠0:=Finsupp.mem_support_iff.mp hp;omega
  have h48:(48:ℝ)^q.primeFactors.card≤τ^6:=by
    have hN:(48:ℕ)^q.primeFactors.card≤q.divisors.card^6:=by
      calc
        _ ≤ (2^6)^q.primeFactors.card:=Nat.pow_le_pow_left (by decide) _
        _ = (2^q.primeFactors.card)^6:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := Nat.pow_le_pow_left ha _
    dsimp [τ];exact_mod_cast hN
  have b4:= (B_props (p:=q) (NeZero.pos q) (by decide:1≤4)).2.2.1
  have hb:(B:ℝ)^2≤Real.sqrt (q:ℝ):=Real.le_sqrt_of_sq_le (by simpa only [←pow_mul,show 2*2=4 by decide] using b4)
  have hh:=mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (q:ℝ))
  rw [←sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  have h1:=mul_le_mul_of_nonneg_right (mul_le_mul h48 hh (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (pow_nonneg (by positivity:0≤τ) 6)) (mul_nonneg (pow_nonneg (by positivity:0≤τ) 3) (sq_nonneg (B:ℝ)))
  have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=9) hτ) (Nat.cast_nonneg q)) (sq_nonneg (B:ℝ))
  have h:=weighted_moment (B:=B) χ (48^q.primeFactors.card*Real.sqrt (q:ℝ)) (by positivity) (good_powerful q hq hw B χ hc)
  apply h.trans
  change 48^q.primeFactors.card*Real.sqrt (q:ℝ)*32*τ^3*(B:ℝ)^4+16*(B:ℝ)^2*q≤48*τ^9*q*(B:ℝ)^2
  nlinarith only [h1,h2]

theorem params_powerful {q H:ℕ} [NeZero q]
    (hlo:64*Blen q 4≤H) (hhi:(H:ℝ)≤(q:ℝ)^(5/8:ℝ)):
    let B:=Blen q 4
    let A:=H/(64*B)
    1≤A ∧ A≤H ∧ 64*(A*B)≤H ∧ A*H≤q ∧ H≤256*B*q.divisors.card^2*(unitsU q A).card:=by
  let B:=Blen q 4
  let A:=H/(64*B)
  obtain ⟨ha,hh,hb,hq,_⟩:=paramsQ Nat.prime_two (NeZero.pos q) hlo hhi
  change 1≤A at ha
  refine ⟨ha,hh,hb,hq,?_⟩
  have b1:= (B_props (p:=q) (NeZero.pos q) (by decide:1≤4)).1
  have ht:H<(A+1)*(64*B):=(Nat.div_lt_iff_lt_mul (by dsimp [B];omega)).mp (Nat.lt_succ_self A)
  change H≤256*B*q.divisors.card^2*(unitsU q A).card
  have hU:A≤2*q.divisors.card^2*(unitsU q A).card:=PetrowYoungDensity.density_units (m:=q) (NeZero.ne q) ha
  exact (ht.le.trans (Nat.mul_le_mul_right _ (show A+1≤2*A by omega))).trans (by nlinarith [Nat.mul_le_mul_left (128*B) hU])
end
end PetrowYoungCRT
#print axioms PetrowYoungCRT.powerful_M