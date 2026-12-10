import PetrowYoungBlueHighSquareEstimate
import PetrowYoungBlueStepanovNorm
import PetrowYoungBlueFiniteFieldTraceLog
open Finset Polynomial PetrowYoungField
open PetrowYoungStepanov (normLift lift_nontrivial lift_order)
open scoped Classical
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 1150000
set_option linter.unusedSectionVars false
variable {r:ℕ} {K F:Type*} [Field K] [Fintype K] [DecidableEq K] [Field F] [Fintype F] [Algebra K F] [FiniteDimensional K F]
def nodes (a b:Fin r→K):Fin (r+r)→K:=Fin.addCases (fun j=> -a j) (fun j=> -b j)
def chars (χ:MulChar K ℂ):Fin (r+r)→MulChar K ℂ:=Fin.addCases (fun _=>χ) (fun _=>χ⁻¹)
theorem trace_ratio (a b:Fin r→K) (χ:MulChar K ℂ):
    logCoeff (nodes a b) (chars χ) (Module.finrank K F)=
      ∑ y:F,normLift χ (ratio (fun j=>algebraMap K F (a j)) (fun j=>algebraMap K F (b j)) y):=by
  classical
  rw [←trace_logCoeff (L:=F)]
  apply sum_congr rfl;intro y _
  let h: F→*₀ℂ:=(normLift (F:=F) χ).toMonoidWithZeroHom
  let e (w:Fin r→K) (j:Fin r):=algebraMap K F (-w j)-y
  let A:=fun j=>algebraMap K F (a j)
  let B:=fun j=>algebraMap K F (b j)
  have hh (w:Fin r→K): (∏j,e w j)=(-1:F)^r*(block (fun j=>algebraMap K F (w j))).eval y:=by
    rw [block,eval_prod,show (-1:F)^r=∏_j:Fin r,(-1:F) by simp]
    rw [←prod_mul_distrib];apply prod_congr rfl;intro j _
    simp [line,e];ring
  rw [Fin.prod_univ_add]
  simp only [chars,nodes,Fin.addCases_left,Fin.addCases_right,MulChar.inv_apply_eq_inv']
  change (∏j,h (e a j))*(∏j,(h (e b j))⁻¹)=h (ratio A B y)
  rw [Finset.prod_inv_distrib,←div_eq_mul_inv,←map_prod,←map_prod,←map_div₀,hh,hh]
  exact congrArg h (mul_div_mul_left _ _ (pow_ne_zero _ (show (-1:F)≠0 by simp)))
theorem extension_bound {p n:ℕ} [Fact p.Prime] (hp:3≤p) (hn:0<n) (a b:Fin r→ZMod p)
    (i:Fin r) (hi:a i=0) (ha:∀j,j≠i→a j≠0) (hb:∀j,b j≠0) (χ:MulChar (ZMod p) ℂ) (hχ:χ≠1):
    ‖logCoeff (nodes a b) (chars χ) (2*n)‖≤(2*(r:ℝ)+loss r (p-1))*(p:ℝ)^n:=by
  classical
  let E:=GaloisField p (2*n)
  letI:Fintype E:=Fintype.ofFinite E
  have en:2*n≠0:=by omega
  have hr:Module.finrank (ZMod p) E=2*n:=GaloisField.finrank p en
  have hc:Fintype.card E=p^(2*n):=by rw [←Nat.card_eq_fintype_card];exact GaloisField.card p _ en
  have eq:(p^n)^2=p^(2*n):=by rw [←pow_mul,Nat.mul_comm]
  obtain ⟨L,hL⟩:p-1∣p^(2*n)-1:=Nat.sub_one_dvd_pow_sub_one p _
  have he:(p^n)^2=(p-1)*L+1:=by rw [eq];have hpos:0<p^(2*n):=pow_pos (by omega) _;omega
  let A:=fun j=>algebraMap (ZMod p) E (a j)
  let B:=fun j=>algebraMap (ZMod p) E (b j)
  have HA:A i=0:=by simp [A,hi]
  have H1 j hj:A j≠0:=(_root_.map_ne_zero _).mpr (ha j hj)
  have H2 j:B j≠0:=(_root_.map_ne_zero _).mpr (hb j)
  have H:=char_bound (F:=E) (hc.trans eq.symm) eq he (by omega:2≤p-1) A B i HA H1 H2 (normLift χ) (lift_nontrivial χ hχ) (fun y=>by simpa only [ZMod.card] using lift_order χ y)
  have t:=trace_ratio (F:=E) a b χ
  rw [hr] at t;rw [t]
  exact_mod_cast H
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.extension_bound