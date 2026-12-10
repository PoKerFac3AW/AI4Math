import PetrowYoungBlueStationary
import PetrowYoungBlueMoment
open Finset Polynomial PetrowYoungLocal PetrowYoungStationary
open scoped Classical
namespace PetrowYoungHensel
noncomputable section
set_option maxHeartbeats 650000

abbrev down (p k:ℕ) (hk:0<k) : ZMod (p^k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hk.ne') _

lemma unit_of_reduction {p k:ℕ} [Fact p.Prime] [NeZero (p^k)] (hk:0<k) (x:ZMod (p^k))
    (hx:down p k hk x≠0) : IsUnit x := by
  rw [←ZMod.natCast_zmod_val x]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out hk).mpr
  intro hd;apply hx;rw [←ZMod.natCast_zmod_val x,map_natCast]
  exact (ZMod.natCast_eq_zero_iff ..).mpr hd

/-- Two roots modulo *any* prime power with a common simple reduction mod p
are equal. Direct quadratic Taylor remainder; no repeated induction on k. -/
theorem uniqueness {p k:ℕ} [Fact p.Prime] [NeZero (p^k)] (hk:0<k)
    (P:(ZMod (p^k))[X]) (x y:ZMod (p^k))
    (hx:P.eval x=0) (hy:P.eval y=0) (hxy:down p k hk x=down p k hk y)
    (hD:down p k hk (P.derivative.eval y)≠0) : x=y := by
  let d:=x-y
  have hred : down p k hk d=0 := by dsimp only [d];rw [map_sub,hxy,sub_self]
  obtain ⟨c,he⟩:=P.exists_mul_sq_add_linear_part_eq_eval_add y d
  have hyd : y+d=x := by dsimp [d];ring
  rw [hyd,hx,hy,add_zero] at he
  have hunit : IsUnit (c*d+P.derivative.eval y) := unit_of_reduction hk _ (by rw [map_add,map_mul,hred,mul_zero,zero_add];exact hD)
  have hz : (c*d+P.derivative.eval y)*d=0 := by linear_combination he
  have hdz : d=0 := hunit.mul_right_injective (by simpa using hz)
  exact sub_eq_zero.mp hdz

/-- Counting only active roots of an arbitrary local polynomial.
The singular/zero specializations cannot affect this bound if activation
forces a nonzero derivative. -/
theorem active_count {p k:ℕ} [Fact p.Prime] [NeZero (p^k)] (hk:0<k)
    (P:(ZMod (p^k))[X]) (T:Finset (ZMod (p^k)))
    (ht:∀ x∈T, P.eval x=0 ∧ down p k hk (P.derivative.eval x)≠0) :
    T.card ≤ (P.map (down p k hk)).natDegree := by
  let R:=P.map (down p k hk)
  by_cases hR:R=0
  · have hT:T=∅ := Finset.eq_empty_iff_forall_notMem.mpr <| by
      intro x hx;apply (ht x hx).2
      rw [← Polynomial.eval_map_apply,← Polynomial.derivative_map]
      change R.derivative.eval _=0;rw [hR];simp
    simp [hT]
  · calc
      _ ≤ R.roots.toFinset.card := by
        apply card_le_card_of_injOn (down p k hk)
        · intro x hx
          change down p k hk x ∈ R.roots.toFinset
          rw [Multiset.mem_toFinset,mem_roots hR]
          change R.eval (down p k hk x)=0
          dsimp only [R];rw [Polynomial.eval_map_apply,(ht x hx).1,map_zero]
        · intro x hx y hy hh
          exact uniqueness hk P x y (ht x hx).1 (ht y hy).1 hh (ht y hy).2
      _ ≤ _ := (Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R)

section quadratic
variable {K:Type*} [Field K]
def quadratic (a b:K) : K[X] := (X-C a)*(X-C b)
def wr (F G:K[X]) := F.derivative*G-F*G.derivative

/-- A mixed quartic ratio is unusually favorable: at a unit critical point,
a repeated stationary root already forces the two *monic quadratics to be
identical*. This works at all odd residue characteristics, with no nonsingular
discriminant assumption on the fixed shifts. -/
theorem quadratic_rigidity {a b c d x:K} (h2:(2:K)≠0)
    (hF:(quadratic a b).eval x≠0)
    (hW:(wr (quadratic a b) (quadratic c d)).eval x=0)
    (hD:(wr (quadratic a b) (quadratic c d)).derivative.eval x=0) :
    quadratic a b=quadratic c d := by
  let f:=(x-a)*(x-b)
  let g:=(x-c)*(x-d)
  have hD' : 2*g-2*f=0 := by
    dsimp [f,g]
    simp [wr,quadratic,Polynomial.derivative_mul] at hD
    linear_combination hD
  have hfg:g=f := sub_eq_zero.mp ((mul_eq_zero.mp (show (2:K)*(g-f)=0 by linear_combination hD')).resolve_left h2)
  have he : (2*x-a-b)*g-f*(2*x-c-d)=0 := by
    dsimp [f,g];simp [wr,quadratic,Polynomial.derivative_mul] at hW
    linear_combination hW
  have hf:f≠0 := by simpa [quadratic,f] using hF
  rw [hfg] at he
  have hadd : a+b=c+d := sub_eq_zero.mp <|
    (mul_eq_zero.mp (show (a+b-(c+d))*f=0 by linear_combination -he)).resolve_right hf
  have hmul:a*b=c*d := by dsimp [f,g] at hfg;linear_combination -hfg+x*hadd
  have ha := congrArg (fun z:K=>C z) hadd
  have hb := congrArg (fun z:K=>C z) hmul
  simp only [map_add,map_mul] at ha hb
  unfold quadratic
  linear_combination -(X:K[X])*ha+hb
end quadratic
end
end PetrowYoungHensel
#print axioms PetrowYoungHensel.active_count
#print axioms PetrowYoungHensel.quadratic_rigidity
