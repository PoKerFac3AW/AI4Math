import PetrowYoungBluePrimeGoodAll
open Finset Polynomial PetrowYoungCRT PetrowYoungAll PetrowYoungMoment PetrowYoungWeights PetrowYoungGeneral PetrowYoungParameters PetrowYoungInterval PetrowYoungCoalesced
open scoped Classical
namespace PetrowYoungAll
noncomputable section
set_option maxHeartbeats 1000000
theorem general_good (q:ℕ) [NeZero q] (hq:1<q):Good q 2 (48^q.primeFactors.card:ℝ):=by
  have aux (t:ℕ):∀ [NeZero t],1<t→Good t 2 (48^t.primeFactors.card:ℝ):=by
    induction t using Nat.recOnPrimeCoprime with
    | zero=>intro _ ht;omega
    | prime_pow p a pp=>
      intro _ ht
      have ha:a≠0:=by intro e;simp [e] at ht
      have hpf:=Nat.primeFactors_prime_pow ha pp
      letI:Fact p.Prime:=⟨pp⟩
      rw [hpf,card_singleton,pow_one]
      by_cases hz:2≤a
      · exact good_prime_power hz
      · have he:a=1:=by omega
        subst a;simpa only [pow_one] using (prime_good (p:=p))
    | coprime a b ha hb ab ia ib=>
      intro _ _
      letI:NeZero a:=⟨by omega⟩
      letI:NeZero b:=⟨by omega⟩
      have hset:(a*b).primeFactors=a.primeFactors∪b.primeFactors:=Nat.primeFactors_mul (NeZero.ne _) (NeZero.ne _)
      have hd:Disjoint a.primeFactors b.primeFactors:=by
        refine disjoint_left.mpr ?_;intro p hp hq
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (by rw [←ab];exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq))
      rw [hset,card_union_of_disjoint hd,pow_add]
      exact good_mul ab (by positivity) (by positivity) (ia ha) (ib hb)
  exact aux q hq

theorem general_M {q:ℕ} [NeZero q] (hq:1<q)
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
  have h:=weighted_moment (B:=B) χ (48^q.primeFactors.card*Real.sqrt (q:ℝ)) (by positivity) (general_good q hq B χ hc)
  apply h.trans
  change 48^q.primeFactors.card*Real.sqrt (q:ℝ)*32*τ^3*(B:ℝ)^4+16*(B:ℝ)^2*q≤48*τ^9*q*(B:ℝ)^2
  nlinarith only [h1,h2]

end
end PetrowYoungAll
#print axioms PetrowYoungAll.general_M