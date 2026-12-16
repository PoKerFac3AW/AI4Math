import PetrowYoungBlueOddCutApply
import PetrowYoungBlueOddMoment
open PetrowYoungBalancedDigit PetrowYoungOddComplete PetrowYoungContent
open Finset Polynomial
open scoped Classical
namespace PetrowYoungCoalesced
noncomputable section
set_option maxHeartbeats 850000
/-- All primes, all odd depths ≥3, all shifts including coalescence.
The real gcd g divides both signed coefficient differences. -/
theorem odd_content {p k:ℕ} [hp:Fact p.Prime] (hk:0<k)
    [NeZero (p^k)] [NeZero (p^k*p)] [NeZero ((p^k)^2*p)]
    (χ:DirichletCharacter ℂ ((p^k)^2*p)) (hc:χ.IsPrimitive) (a b c d:ℤ):
    let Q:=(p^k)^2*p
    ∃ g:ℕ,g∣Q ∧ (g:ℤ)∣c+d-a-b ∧ (g:ℤ)∣a*b-c*d ∧
      ‖∑ x:ZMod Q,χ (quad (a:ZMod Q) b x)/χ (quad (c:ZMod Q) d x)‖≤
        48*Real.sqrt (Q:ℝ)*g:=by
  let s:=p^k
  let Q:=s^2*p
  have eQ:Q=p^(2*k+1):=by dsimp [Q,s];rw [←pow_mul,show k*2=2*k by omega];exact (pow_succ p (2*k)).symm
  have ps:p∣s:=dvd_pow_self p hk.ne'
  have hs:0<s:=pow_pos hp.out.pos _
  have hsq:(s:ℝ)≤Real.sqrt (Q:ℝ):=by
    apply Real.le_sqrt_of_sq_le
    change (s:ℝ)^2≤((s^2*p:ℕ):ℝ)
    push_cast;exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast hp.out.one_le)
  have hfc:s.primeFactors.card=1:=by dsimp [s];rw [Nat.primeFactors_prime_pow hk.ne' hp.out];simp
  have hfc':(s*p).primeFactors.card=1:=by rw [show s*p=p^(k+1) from (pow_succ _ _).symm,Nat.primeFactors_prime_pow (by omega) hp.out];simp
  by_cases ep:p=2
  · obtain ⟨g,hg,hA,hB,h⟩:=crude hp.out hs ps (by omega:0<2*k+1) eQ χ hc a b c d
    have hd:s∣Q:=⟨s*p,by dsimp [Q];ring⟩
    refine ⟨g,hg.trans hd,hA,hB,h.trans ?_⟩
    change (((8*3^s.primeFactors.card)*g*(s*p):ℕ):ℝ)≤48*Real.sqrt (Q:ℝ)*g
    rw [hfc];push_cast;rw [ep];norm_num; nlinarith only [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg g)]
  by_cases eq:((a:ZMod p)+b=c+d) ∧ ((a:ZMod p)*b=c*d)
  · obtain ⟨g,hg,hA,hB,h⟩:=coalesced hp.out hs ps (by omega:0<2*k+1) eQ χ hc a b c d eq.1 eq.2
    have hd:s*p∣Q:=⟨s,by dsimp [Q];ring⟩
    refine ⟨g,hg.trans hd,hA,hB,h.trans ?_⟩
    change (((8*3^(s*p).primeFactors.card)*g*s:ℕ):ℝ)≤48*Real.sqrt (Q:ℝ)*g
    rw [hfc'];push_cast;norm_num
    nlinarith only [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg g),mul_nonneg (Real.sqrt_nonneg (Q:ℝ)) (Nat.cast_nonneg g)]
  · have h2:(2:ZMod p)≠0:=by
      change ((2:ℕ):ZMod p)≠0;rw [ne_eq,ZMod.natCast_eq_zero_iff];intro hd
      have :=Nat.le_of_dvd (by decide:0<2) hd;have :=hp.out.two_le;omega
    have h:=complete hk h2 χ hc (a:ZMod Q) b c d (by
      simp only [map_add,map_mul,map_intCast]
      push_neg at eq; exact or_iff_not_imp_left.mpr (fun h=>eq (not_ne_iff.mp h)))
    refine ⟨1,one_dvd _,one_dvd _,one_dvd _,h.trans ?_⟩
    change 2*Real.sqrt (Q:ℝ)≤48*Real.sqrt (Q:ℝ)*(1:ℕ);norm_num;linarith [Real.sqrt_nonneg (Q:ℝ)]
end
end PetrowYoungCoalesced
#print axioms PetrowYoungCoalesced.odd_content