import PetrowYoungBlueOddWeights
import PetrowYoungBlueSquarefreeMoment
import PetrowYoungBlueBridgeWindow
open Finset PetrowYoungMoment PetrowYoungWeights PetrowYoungSquarefreeMoment PetrowYoungBridge PetrowYoungParameters PetrowYoungOptimize PetrowYoungInterval PetrowYoungBlue
open scoped Classical
namespace PetrowYoungOddSquare
noncomputable section
set_option maxHeartbeats 850000
theorem aggregate_marked {m r B:ℕ} [NeZero m] [NeZero (m^2)] (hm:1<m) 
    (hr:0<r) (χ:DirichletCharacter ℂ (m^2)) (hmark:∀ (v:Positions r→Fin B) (i:Positions r), (∀j,j≠i→v j≠v i) →
    ‖corr χ v‖ ≤ (m:ℝ)*(2*r:ℕ)^m.primeFactors.card*(∏ j∈univ.erase i,w m (v i) (v j):ℕ)) :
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
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m (prime_degree_cost (NeZero.ne m) k))
      _ = _ := by dsimp [k];rw [show 4*r=2*r+2*r by omega,pow_add];ring)
theorem odd_moment {m:ℕ} [NeZero m] [NeZero (m^2)] (hm:1<m) (ho:¬2∣m)
    (χ:DirichletCharacter ℂ (m^2)) (hc:χ.IsPrimitive): momentOK m 2 χ := by
  apply aggregate_marked hm (by decide) χ
  intro v i hi
  apply (marked_odd hm ho χ hc v i hi).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (by norm_num);norm_num

/-- Frozen r=2 Burgess exponents for every odd square level, with arbitrary
prime multiplicities, every interval and every primitive character. -/
theorem odd_burgess {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ,0<C ∧ ∀ (m:ℕ) [NeZero m] [NeZero (m^2)],1<m → ¬2∣m →
      ∀ χ:DirichletCharacter ℂ (m^2),χ.IsPrimitive → ∀ (H:ℕ) (N:ZMod (m^2)),
      ‖win χ N H‖≤C*(H:ℝ)^(1/2:ℝ)*((m^2:ℕ):ℝ)^(3/16+ε) := by
  obtain ⟨C,hC,h⟩:=burgess_from_moment (r:=2) (by decide) (fun m=>¬2∣m) (fun m _ _ hm ho χ hc=>odd_moment hm ho χ hc) hε
  refine ⟨C,hC,?_⟩
  intro m _ _ hm ho χ hc H N
  have ht:=h m hm ho χ hc H N
  have ha:alpha 2=(1/2:ℝ) := by norm_num [alpha]
  have eg:((m^2:ℕ):ℝ)^(3/16+ε)=(m:ℝ)^(gamma 2 ε) := by
    rw [Nat.cast_pow,←Real.rpow_two (m:ℝ),←Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1;norm_num [gamma];ring
  rw [eg,←ha];exact ht
end
end PetrowYoungOddSquare
#print axioms PetrowYoungOddSquare.odd_burgess
