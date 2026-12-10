import PetrowYoungBlueOddPowerBurgess
import PetrowYoungBlueSquareConductor
open Finset
open scoped Classical
namespace PetrowYoungCoalesced
noncomputable section
/-- Every higher prime-power conductor (all p, all exponents at least two),
irrespective of the level of the induced character. -/
theorem higher_power_induced {ε:ℝ} (hε:0<ε) : ∃ C:ℝ,0<C ∧
    ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1 →
    (∃ p a:ℕ,p.Prime ∧ 2≤a ∧ χ.conductor=p^a) → ∀ N H:ℕ,
    ‖∑ k∈Ioc N (N+H),χ k‖≤C*(H:ℝ)^(1/2:ℝ)*(q:ℝ)^(3/16+ε):=by
  obtain ⟨C,hC,h⟩:=odd_induced hε
  obtain ⟨D,hD,h'⟩:=PetrowYoungAllSquare.square_induced hε
  refine ⟨max C D,hC.trans_le (le_max_left ..),?_⟩
  intro q _ χ hn hp N H
  obtain ⟨p,a,pp,ha,eq⟩:=hp
  by_cases e:a%2=0
  · have hsplit:a=a/2*2:=by omega
    have h1:1<p^(a/2):=Nat.one_lt_pow (by omega) pp.one_lt
    have hq:χ.conductor=(p^(a/2))^2:=by rw [←pow_mul,←hsplit];exact eq
    exact (h' q χ hn ⟨_,h1,hq⟩ N H).trans (by gcongr;exact le_max_right ..)
  · have hq:χ.conductor=p^(2*(a/2)+1):=by rw [←show a=2*(a/2)+1 by omega];exact eq
    exact (h q χ hn ⟨p,a/2,pp,by omega,hq⟩ N H).trans (by gcongr;exact le_max_left ..)
end
end PetrowYoungCoalesced
#print axioms PetrowYoungCoalesced.higher_power_induced