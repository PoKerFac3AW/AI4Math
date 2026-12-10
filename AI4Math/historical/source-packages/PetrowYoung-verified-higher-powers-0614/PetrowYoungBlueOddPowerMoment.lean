import PetrowYoungBlueOddPowerWeights
import PetrowYoungBlueCubeAverage
open Finset PetrowYoungMoment PetrowYoungWeights PetrowYoungGeneral PetrowYoungParameters PetrowYoungInterval
open scoped Classical
namespace PetrowYoungCoalesced
noncomputable section
set_option maxHeartbeats 850000
theorem weighted_moment {q B:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (L:ℝ) (hL:0≤L)
    (hmark:∀ v:Positions 2→Fin B,∀ i,(∀ j,j≠i→v j≠v i)→
      ‖corrQ χ v‖≤L*(∏ j∈univ.erase i,w q (v i) (v j):ℕ)):
    (∑ x:ZMod q,‖∑ j:Fin B,χ (x-sh (p:=q) j)‖^4) ≤
       L*32*(q.divisors.card:ℝ)^3*(B:ℝ)^4+16*(B:ℝ)^2*q:=by
  let J (v:Positions 2→Fin B) (i:Positions 2):=∏ j∈univ.erase i,w q (v i) (v j)
  let E:=(univ:Finset (Positions 2→Fin B)).filter exceptional
  have hE:(∑ v:Positions 2→Fin B,if exceptional v then (q:ℝ) else 0)=(E.card:ℝ)*q:=by rw [←sum_filter];simp [E]
  have hcard:(E.card:ℝ)≤16*(B:ℝ)^2:=by exact_mod_cast exceptional_count 2 B (by decide)
  have bound (v:Positions 2→Fin B):‖corrQ χ v‖≤L*((∑ i,J v i:ℕ):ℝ)+(if exceptional v then (q:ℝ) else 0):=by
    by_cases hv:exceptional v
    · rw [if_pos hv];exact (trivialQ χ v).trans (le_add_of_nonneg_left (mul_nonneg hL (Nat.cast_nonneg _)))
    · rw [if_neg hv,add_zero];unfold exceptional at hv;push_neg at hv
      obtain ⟨i,hi⟩:=hv
      exact (hmark v i (fun j hj=>(hi j (Ne.symm hj)).symm)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast single_le_sum (f:=J v) (by simp) (mem_univ i)) hL)
  have hJ:(∑ v:Positions 2→Fin B,∑ i,J v i)≤32*q.divisors.card^3*B^4:=by
    rw [sum_comm];calc
      _ ≤ ∑ _i:Positions 2,B*(2*B*q.divisors.card)^3:=by
        apply sum_le_sum;intro i _;simpa [Positions,J] using marked_sum (B:=B) (NeZero.ne q) i
      _ = _:=by simp [Positions];ring
  have hh:(∑ v:Positions 2→Fin B,((∑ i,J v i:ℕ):ℝ))≤32*(q.divisors.card:ℝ)^3*(B:ℝ)^4:=by exact_mod_cast hJ
  apply (momentQ (r:=2) χ).trans ((sum_le_sum fun v _=>bound v).trans ?_)
  rw [sum_add_distrib,←mul_sum,hE]
  exact add_le_add (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hL) (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg q))

theorem odd_M {p k:ℕ} [hp:Fact p.Prime] (hk:0<k)
    [NeZero (p^k)] [NeZero (p^k*p)] [NeZero ((p^k)^2*p)]
    (χ:DirichletCharacter ℂ ((p^k)^2*p)) (hc:χ.IsPrimitive):
    let q:=(p^k)^2*p
    let B:=Blen q 4
    (∑ x:ZMod q,‖∑ j:Fin B,χ (x-sh (p:=q) j)‖^4)≤1552*(q.divisors.card:ℝ)^3*(q:ℝ)*(B:ℝ)^2:=by
  let q:=(p^k)^2*p
  let B:=Blen q 4
  let τ:ℝ:=q.divisors.card
  have hτ:1≤τ:=by
    dsimp [τ];exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne q⟩⟩:1≤q.divisors.card)
  have hτ3:1≤τ^3:=one_le_pow₀ hτ
  have b4:= (B_props (p:=q) (NeZero.pos q) (by decide:1≤4)).2.2.1
  have hb:(B:ℝ)^2≤Real.sqrt (q:ℝ):=Real.le_sqrt_of_sq_le (by simpa only [←pow_mul,show 2*2=4 by decide] using b4)
  have hh:=mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (q:ℝ))
  rw [←sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (show 0≤τ^3 by positivity)) (sq_nonneg (B:ℝ))
  have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ3 (Nat.cast_nonneg q)) (sq_nonneg (B:ℝ))
  have h:=weighted_moment (B:=B) χ (48*Real.sqrt (q:ℝ)) (by positivity) (marked_odd hk χ hc)
  apply h.trans
  change 48*Real.sqrt (q:ℝ)*32*τ^3*(B:ℝ)^4+16*(B:ℝ)^2*q≤1552*τ^3*q*(B:ℝ)^2
  nlinarith only [h1,h2]
end
end PetrowYoungCoalesced
#print axioms PetrowYoungCoalesced.odd_M