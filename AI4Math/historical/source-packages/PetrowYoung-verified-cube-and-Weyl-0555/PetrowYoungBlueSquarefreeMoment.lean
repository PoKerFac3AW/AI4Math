import PetrowYoungBlueMarked
open Finset PetrowYoungMoment PetrowYoungMarked PetrowYoungWeights
open scoped Classical
namespace PetrowYoungSquarefreeMoment
noncomputable section
set_option maxHeartbeats 720000

/-- Crude but epsilon-absorbable bound for the product of local degree
constants at the prime divisors of an arbitrary integer. -/
theorem prime_degree_cost {m:ℕ} (hm:m≠0) (k:ℕ) :
    k^m.primeFactors.card ≤ m.divisors.card^k := by
  have hτ : 2^m.primeFactors.card≤m.divisors.card := by
    rw [Nat.card_divisors hm,← Finset.prod_const]
    apply prod_le_prod';intro p hp
    have h : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    omega
  calc
    _ ≤ (2^k)^m.primeFactors.card := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self ..)) _
    _ = (2^m.primeFactors.card)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hτ k

/-- Complete Burgess short-sum moment for any *squarefree m*, modulus m².
All real degeneracies at all primes divide the explicit divisor cost; there
are no hidden coprimality assumptions on the shifts. -/
theorem powerful_cubefree_moment {m r B:ℕ} [NeZero m] [NeZero (m^2)] (hm:1<m) (hs:Squarefree m)
    (hr:0<r) (χ:DirichletCharacter ℂ (m^2)) (hc:χ.IsPrimitive) :
    (∑ x:ZMod (m^2), ‖∑ j:Fin B, χ (x-shift (p:=m) j)‖^(2*r)) ≤
    ((m*(2*r)*2^(2*r)*m.divisors.card^(4*r)*B^(2*r) +
       r^(2*r)*B^r*m^2:ℕ):ℝ) := by
  classical
  let k:=2*r
  let L:=m*(2*r)^m.primeFactors.card
  let J (v:Positions r→Fin B) (i:Positions r) := ∏ j∈univ.erase i,w m (v i) (v j)
  let E:=(univ:Finset (Positions r→Fin B)).filter exceptional
  let W (v:Positions r→Fin B) := L*(∑ i, J v i)+(if exceptional v then m^2 else 0)
  have hab (v) : ‖corr χ v‖≤(W v:ℝ) := by
    by_cases h:exceptional v
    · have h₁:=trivial_est χ v
      have h₂:m^2≤W v := by simp [W,h]
      exact h₁.trans (by exact_mod_cast h₂)
    · unfold exceptional at h
      push_neg at h
      obtain ⟨i,hi⟩:=h
      have hsol j (hj:j≠i) : v j≠v i := (hi j (Ne.symm hj)).symm
      have h0:=marked_correlation hm hs hr χ hc v i hsol
      have t : L*J v i ≤ W v := by
        apply le_trans _ (Nat.le_add_right ..)
        exact Nat.mul_le_mul_left L (single_le_sum (f:=J v) (by simp) (mem_univ i))
      apply h0.trans;exact_mod_cast t
  have hJ : (∑ v:Positions r→Fin B, ∑ i, J v i) ≤ k*B*(2*B*m.divisors.card)^(k-1) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _i:Positions r,B*(2*B*m.divisors.card)^(k-1) := by
        apply sum_le_sum;intro i _
        simpa only [Positions,Fintype.card_sum,Fintype.card_fin,←two_mul,k,J] using
          (marked_sum (B:=B) (NeZero.ne m) i)
      _ = _ := by simp [Positions,k,two_mul];ring
  have hE : (∑ v:Positions r→Fin B, if exceptional v then m^2 else 0)=E.card*m^2 := by
    rw [←sum_filter];simp [E]
  have hcount : E.card≤r^k*B^r := exceptional_count r B hr
  have hτ : 1≤m.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne m⟩⟩
  have hk : 0<k := by dsimp [k];omega
  have hjcost : k*B*(2*B*m.divisors.card)^(k-1) ≤
      k*2^k*m.divisors.card^k*B^k := by
    have he : (k-1)+1=k := by omega
    calc
      _ = k*((2*m.divisors.card)^(k-1))*(B^k) := by
        rw [show 2*B*m.divisors.card=2*m.divisors.card*B by ring,mul_pow]
        rw [show B^k = B^(k-1)*B from by rw [←pow_succ,he]]
        ring
      _ ≤ k*(2*m.divisors.card)^k*B^k := by gcongr <;> omega
      _ = _ := by rw [mul_pow];ring
  apply (moment_le_corr χ).trans (le_trans (sum_le_sum fun v _ => hab v) ?_)
  exact_mod_cast (show (∑ v, W v) ≤ _ from by
    simp only [W,sum_add_distrib,←mul_sum,hE]
    apply Nat.add_le_add _ (Nat.mul_le_mul_right _ hcount)
    calc
      _ ≤ L*(k*2^k*m.divisors.card^k*B^k) := Nat.mul_le_mul_left _ (hJ.trans hjcost)
      _ ≤ (m*m.divisors.card^k)*(k*2^k*m.divisors.card^k*B^k) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m (prime_degree_cost (NeZero.ne m) k))
      _ = _ := by dsimp [k];rw [show 4*r=2*r+2*r by omega,pow_add];ring)
end
end PetrowYoungSquarefreeMoment
#print axioms PetrowYoungSquarefreeMoment.powerful_cubefree_moment

