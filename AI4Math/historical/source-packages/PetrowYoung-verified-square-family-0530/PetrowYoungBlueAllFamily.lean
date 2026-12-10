import PetrowYoungBlueAllWeights
import PetrowYoungBlueSquarefreeMoment
import PetrowYoungBlueBridgeWindow
open Finset PetrowYoungMoment PetrowYoungWeights PetrowYoungSquarefreeMoment PetrowYoungBridge PetrowYoungParameters PetrowYoungOptimize PetrowYoungInterval PetrowYoungBlue
open scoped Classical
namespace PetrowYoungAllSquare
noncomputable section
set_option maxHeartbeats 850000
theorem aggregate_coefficient {m r B:ℕ} [NeZero m] [NeZero (m^2)] (hm:1<m) 
    (K:ℕ) (hK:K≤m.divisors.card^(2*r)) (hr:0<r) (χ:DirichletCharacter ℂ (m^2)) (hmark:∀ (v:Positions r→Fin B) (i:Positions r), (∀j,j≠i→v j≠v i) →
    ‖corr χ v‖ ≤ (m:ℝ)*K*(∏ j∈univ.erase i,w m (v i) (v j):ℕ)) :
    (∑ x:ZMod (m^2), ‖∑ j:Fin B, χ (x-shift (p:=m) j)‖^(2*r)) ≤
    ((m*(2*r)*2^(2*r)*m.divisors.card^(4*r)*B^(2*r) +
       r^(2*r)*B^r*m^2:ℕ):ℝ) := by
  classical
  let k:=2*r
  let L:=m*K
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
      have h0:=hmark v i hsol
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
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m hK)
      _ = _ := by dsimp [k];rw [show 4*r=2*r+2*r by omega,pow_add];ring)
theorem all_moment {m:ℕ} [NeZero m] [NeZero (m^2)] (hm:1<m)
    (χ:DirichletCharacter ℂ (m^2)) (hc:χ.IsPrimitive): momentOK m 2 χ := by
  by_cases hs:Squarefree m
  · exact powerful_cubefree_moment hm hs (by decide) χ hc
  let τ:=m.divisors.card
  have hτ:2^m.primeFactors.card≤τ:=by
    dsimp [τ];rw [Nat.card_divisors (NeZero.ne m),←Finset.prod_const]
    apply prod_le_prod';intro q hq
    have h:m.factorization q≠0:=Finsupp.mem_support_iff.mp hq
    omega
  have hn:¬m.Prime := fun hp=>hs hp.squarefree
  let q:=m.minFac
  have hq:q.Prime:=Nat.minFac_prime (by omega)
  have hqm:q≠m:=by intro e;exact hn (e ▸ hq)
  have hq1:q≠1:=hq.ne_one
  have hsub:({1,q,m}:Finset ℕ)⊆m.divisors:=by
    intro z hz;simp only [mem_insert,mem_singleton] at hz
    apply Nat.mem_divisors.mpr;refine ⟨?_,NeZero.ne m⟩
    rcases hz with rfl|rfl|rfl
    · exact one_dvd _
    · exact Nat.minFac_dvd _
    · exact dvd_refl _
  have hτ3:3≤τ:=by
    have h:=card_le_card hsub
    simpa [τ,Ne.symm hq1,show (1:ℕ)≠m by omega,hqm] using h
  have hcst:8*3^m.primeFactors.card ≤ τ^(2*2):=by
    have hs3:3^m.primeFactors.card≤τ^2:=by
      calc
        _ ≤ (2^2)^m.primeFactors.card := Nat.pow_le_pow_left (by decide) _
        _ = (2^m.primeFactors.card)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := Nat.pow_le_pow_left hτ _
    have hn8:8≤τ^2 :=by nlinarith
    calc
      _ ≤ τ^2*τ^2 := Nat.mul_le_mul hn8 hs3
      _ = _ := by ring
  apply aggregate_coefficient hm (8*3^m.primeFactors.card) hcst (by decide) χ
  intro v i hi
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using marked_all hm χ hc v i hi
/-- Frozen r=2 Burgess exponents for every square level, with arbitrary
prime multiplicities, every interval and every primitive character. -/
theorem square_burgess {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ,0<C ∧ ∀ (m:ℕ) [NeZero m] [NeZero (m^2)],1<m →
      ∀ χ:DirichletCharacter ℂ (m^2),χ.IsPrimitive → ∀ (H:ℕ) (N:ZMod (m^2)),
      ‖win χ N H‖≤C*(H:ℝ)^(1/2:ℝ)*((m^2:ℕ):ℝ)^(3/16+ε) := by
  obtain ⟨C,hC,h⟩:=burgess_from_moment (r:=2) (by decide) (fun _=>True) (fun m _ _ hm _ χ hc=>all_moment hm χ hc) hε
  refine ⟨C,hC,?_⟩
  intro m _ _ hm χ hc H N
  have ht:=h m hm trivial χ hc H N
  have ha:alpha 2=(1/2:ℝ) := by norm_num [alpha]
  have eg:((m^2:ℕ):ℝ)^(3/16+ε)=(m:ℝ)^(gamma 2 ε) := by
    rw [Nat.cast_pow,←Real.rpow_two (m:ℝ),←Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1;norm_num [gamma];ring
  rw [eg,←ha];exact ht
end
end PetrowYoungAllSquare
#print axioms PetrowYoungAllSquare.square_burgess