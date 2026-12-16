import PetrowYoungBlueCRT
import PetrowYoungBlueWeights
import PetrowYoungBlueMoment
import Mathlib.Data.Nat.Factorization.Basic

open Finset Polynomial PetrowYoungMoment PetrowYoungLocal PetrowYoungWeights PetrowYoungStationary PetrowYoungCRT
open scoped Classical
namespace PetrowYoungMarked
noncomputable section
set_option maxHeartbeats 650000

private lemma component_product (m W D:ℕ) (hW:0<W) :
    (∏ p:m.primeFactors, D*(if (p:ℕ)∣W then (p:ℕ) else 1))≤
      D^m.primeFactors.card*W := by
  classical
  rw [Finset.prod_coe_sort m.primeFactors (fun p:ℕ => D*(if p∣W then p else 1)),prod_mul_distrib,prod_const]
  apply Nat.mul_le_mul_left
  rw [←prod_filter]
  have hsub : m.primeFactors.filter (· ∣ W) ⊆ W.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2,hW.ne'⟩
  apply Nat.le_of_dvd hW
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd W)

private def mgap {B r:ℕ} (m:ℕ) (v:Positions r→Fin B) (i:Positions r) :=
  ∏ j ∈ univ.erase i, w m (v i) (v j)

private lemma collide_dvd {p m B r:ℕ} (hpm:p∣m) (v:Positions r→Fin B) (i j:Positions r)
    (hne:j≠i) (hsol:∀ a,a≠i→v a≠v i)
    (he:((v j).val:ZMod p)=((v i).val:ZMod p)) : p ∣ mgap m v i := by
  have hcast := (ZMod.natCast_eq_natCast_iff ..).mp he
  have hd : p ∣ Nat.dist (v i).val (v j).val := by
    by_cases h:(v i).val≤(v j).val
    · rw [Nat.dist_eq_sub_of_le h]
      exact (Nat.modEq_iff_dvd' h).mp hcast.symm
    · rw [Nat.dist_eq_sub_of_le_right (by omega)]
      exact (Nat.modEq_iff_dvd' (by omega)).mp hcast
  have hw : p ∣ w m (v i) (v j) := by
    rw [w,if_neg (hsol j hne)]
    exact Nat.dvd_gcd hpm hd
  exact hw.trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne,mem_univ _⟩))

theorem marked_correlation {m r B:ℕ} [NeZero m] [NeZero (m^2)] (hm:1<m) (hs:Squarefree m) (hr:0<r)
    (χ:DirichletCharacter ℂ (m^2)) (hc:χ.IsPrimitive) (v:Positions r→Fin B)
    (i:Positions r) (hsol:∀ a,a≠i→v a≠v i) :
    ‖corr χ v‖≤(m:ℝ)*(2*r:ℕ)^m.primeFactors.card*(∏ j∈univ.erase i, w m (v i) (v j):ℕ) := by
  let F := shiftedProd (fun a:Fin r => shift (p:=m) (v (.inl a)))
  let G := shiftedProd (fun a:Fin r => shift (p:=m) (v (.inr a)))
  let W := (F.derivative*G-F*G.derivative).map (red m)
  let A (p:ℕ) (j:Fin r) : ZMod p := (v (.inl j)).val
  let B' (p:ℕ) (j:Fin r) : ZMod p := (v (.inr j)).val
  have localW (p:m.primeFactors) : W.map (component p)=
      (shiftedProd (A p)).derivative*shiftedProd (B' p)-
      shiftedProd (A p)*(shiftedProd (B' p)).derivative := by
    simp only [W,F,G,Polynomial.map_sub,Polynomial.map_mul,←Polynomial.derivative_map,
      mapped_shiftedProd,shift,map_natCast,A,B']
  have deg (p:m.primeFactors) : (W.map (component p)).natDegree≤2*r := by
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.prop⟩
    rw [localW]
    let f:=shiftedProd (A p)
    let g:=shiftedProd (B' p)
    have h₁:f.natDegree≤r := by simpa [f] using shiftedProd_degree (A p)
    have h₂:g.natDegree≤r := by simpa [g] using shiftedProd_degree (B' p)
    have h₃ := natDegree_derivative_le f
    have h₄ := natDegree_derivative_le g
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_mul_le (p:=f.derivative) (q:=g)).trans (by omega))
      ((natDegree_mul_le (p:=f) (q:=g.derivative)).trans (by omega)))
  have hzero (p:m.primeFactors) (hz:W.map (component p)=0) : (p:ℕ) ∣ mgap m v i := by
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.prop⟩
    by_contra hd
    have ha (j) (hj:j≠i) : ((v j).val:ZMod p.val)≠((v i).val:ZMod p.val) :=
      fun h => hd (collide_dvd (Nat.dvd_of_mem_primeFactors p.prop) v i j hj hsol h)
    rw [localW] at hz
    cases i with
    | inl i =>
      apply wronskian_of_solitary (A p) (B' p) i _ _ hz
      · intro j hj;exact ha (.inl j) (fun h => hj (Sum.inl.inj h))
      · intro j;exact ha (.inr j) (by simp)
    | inr i =>
      have hne := wronskian_of_solitary (B' p) (A p) i
        (fun j hj=>ha (.inr j) (fun h=>hj (Sum.inr.inj h))) (fun j=>ha (.inl j) (by simp))
      apply hne
      linear_combination -hz
  have hWpos : 0<mgap m v i := by
    apply Finset.prod_pos
    intro j hj
    rw [w,if_neg (hsol j (mem_erase.mp hj).1)]
    exact Nat.gcd_pos_of_pos_left _ (NeZero.pos m)
  have hroot := crt_roots_degenerate hs W (2*r) deg
  have hh : (zeros W).card≤(2*r)^m.primeFactors.card * mgap m v i := by
    apply hroot.trans
    apply le_trans _ (component_product m (mgap m v i) (2*r) hWpos)
    apply prod_le_prod';intro p _
    by_cases hz:W.map (component p)=0
    · rw [if_pos hz,if_pos (hzero p hz)];nlinarith [Nat.mul_le_mul_right (p:ℕ) (by omega:1≤2*r)]
    · rw [if_neg hz];split_ifs <;> try simp
      exact Nat.le_mul_of_pos_right _ (Nat.prime_of_mem_primeFactors p.prop).pos
  have hbound := complete_square_root_budget hm χ hc F G
  change ‖corr χ v‖≤((zeros W).card:ℝ)*m at hbound
  apply hbound.trans
  have hu' := mul_le_mul_of_nonneg_right (show ((zeros W).card:ℝ) ≤ ((2*r:ℕ):ℝ)^m.primeFactors.card*(mgap m v i:ℝ) by exact_mod_cast hh) (Nat.cast_nonneg m : (0:ℝ)≤m)
  simpa only [mgap,mul_assoc,mul_comm,mul_left_comm] using hu'
end
end PetrowYoungMarked
#print axioms PetrowYoungMarked.marked_correlation

