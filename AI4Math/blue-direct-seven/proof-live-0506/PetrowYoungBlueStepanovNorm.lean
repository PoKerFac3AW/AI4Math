import PetrowYoungBlueStepanovCharacter
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Ring.GeomSum
open Finset Polynomial PetrowYoungField
open scoped Classical
namespace PetrowYoungStepanov
noncomputable section
set_option maxHeartbeats 900000
variable {K F:Type*} [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F] [FiniteDimensional K F]
def normLift (χ:MulChar K ℂ):MulChar F ℂ where
  toFun:=fun x=>χ (Algebra.norm K x)
  map_one':=by simp
  map_mul':=fun _ _=>by simp
  map_nonunit':=by
    intro x h
    have hx:x=0:=by simpa [isUnit_iff_ne_zero] using h
    subst x
    rw [Algebra.norm_zero];exact χ.map_nonunit (by simp)

theorem lift_nontrivial (χ:MulChar K ℂ) (h:χ≠1):normLift (F:=F) χ≠1:=by
  obtain ⟨u,hu⟩:=MulChar.ne_one_iff.mp h
  obtain ⟨v,hv⟩:=FiniteField.unitsMap_norm_surjective K F u
  apply MulChar.ne_one_iff.mpr
  refine ⟨v,?_⟩
  have hv':Algebra.norm K (v:F)=(u:K):=congrArg Units.val hv
  change χ (Algebra.norm K (v:F))≠1
  rwa [hv']

theorem lift_order (χ:MulChar K ℂ) (y:Fˣ):normLift χ ((y:F)^(Fintype.card K-1))=1:=by
  change χ (Algebra.norm K ((y:F)^_))=1
  rw [map_pow,FiniteField.pow_card_sub_one_eq_one,map_one]
  exact Units.ne_zero (Units.map (Algebra.norm K) y)

theorem lift_character_sqrt {p j:ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F]
    (hp:3≤p) (hcard:Fintype.card F=p^(2*j)) [DecidableEq F]
    {b c d:F} (hb:b≠0) (hc:c≠0) (hd:d≠0) (χ:MulChar (ZMod p) ℂ) (hn:χ≠1):
    ‖∑ x:F,χ (Algebra.norm (ZMod p) (ratio b c d x))‖≤(4+128*((p-1:ℕ):ℝ)^3)*(p^j:ℕ):=by
  have eq:(p^j)^2=p^(2*j):=by rw [←pow_mul,Nat.mul_comm]
  obtain ⟨L,hL⟩:p-1∣p^(2*j)-1:=Nat.sub_one_dvd_pow_sub_one p _
  have he:(p^j)^2=(p-1)*L+1:=by
    rw [eq];have hpos:0<p^(2*j):=pow_pos (by omega) _;omega
  apply character_sqrt (hcard.trans eq.symm) eq he (by omega) hb hc hd (normLift χ) (lift_nontrivial χ hn)
  intro y
  simpa only [ZMod.card] using lift_order χ y
end
end PetrowYoungStepanov
#print axioms PetrowYoungStepanov.lift_character_sqrt