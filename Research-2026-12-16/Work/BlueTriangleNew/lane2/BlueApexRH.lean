import BlueApexCost
open Finset TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

lemma half_limits (N : ℕ) (hn : 16 ≤ N) :
    wideQ N ≤ N/2 ∧ Nat.nthRoot 3 (N^2) ≤ N/2 := by
  have n : (16:ℝ) ≤ N := by exact_mod_cast hn
  have x := Real.log_le_sub_one_of_pos (show 0 < (N:ℝ)/16 by positivity)
  rw [Real.log_div (by positivity) (by norm_num),show (16:ℝ) = 2^4 by norm_num,
    Real.log_pow] at x
  push_cast at x
  have y : 1 + Real.log N ≤ N/4 := by linarith [Real.log_two_lt_d9]
  have r := (wideQ_spec N (by omega)).2
  have z : 2*(wideQ N:ℝ) ≤ N := by
    nlinarith [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) N)]
  have v : 2*wideQ N ≤ N := by exact_mod_cast z
  have t : (Nat.nthRoot 3 (N^2))^3 ≤ N^2 := (Nat.le_nthRoot_iff (by decide : 3≠0)).mp le_rfl
  have u : 2*Nat.nthRoot 3 (N^2) ≤ N := by
    by_contra! bad
    have a := Nat.pow_lt_pow_left bad (by decide : 3≠0)
    linarith [Nat.mul_le_mul_right (N^2) (show 8 ≤ N by omega)]
  omega

def restBand (N X h P Q T G : ℕ) : ℝ :=
  (11*restCross N X N h P Q T G + 8*restCross N X (N-h) h P Q T G +
    2*restCross N X (N-2*h) h P Q T G)/(12*h)

def edgeBand (N X h P Q T G : ℕ) : ℝ :=
  if 16 ≤ N ∧ h^2 ≤ N then restBand N X h P Q T G else prunedBand N X h P Q T G

def interiorCross (N L : ℕ) :=
  ∑ k ∈ range L, edgeBand N (cutoffH L) (2^k) (edgeCut N k)
    (wideQ N) (Nat.nthRoot 3 (N^2)) (sharedCut N (2^k))

lemma edge_band (N X h P G : ℕ) (C E : ℝ) (hn : 3 ≤ N) (hp : 1 ≤ P)
    (hph : P ≤ h) (hx : 2*h+1 ≤ X) (hc : 0 ≤ C) (s : SelbergInput C)
    (he0 : 0 ≤ E) (he : HasNon E) :
    |prunedBand N X h P (wideQ N) (Nat.nthRoot 3 (N^2)) G -
      edgeBand N X h P (wideQ N) (Nat.nthRoot 3 (N^2)) G| ≤
      2*apexCost C E*N*Real.log N := by
  have hl : 0 < Real.log N := by linarith [log_lower N (by omega)]
  unfold edgeBand
  split
  · rename_i ht
    obtain ⟨a,b⟩ := half_limits N ht.1
    have f (M : ℕ) (hm : M ≤ N) := abs_le.mp
      (apex_cost N X M h P _ _ G C E ht.1 ht.2 hp hph a b hm hx hc s he)
    have v := f N le_rfl
    have w := f (N-h) (by omega)
    have z := f (N-2*h) (by omega)
    have hh : 0 < h := by omega
    unfold prunedBand restBand
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),
      div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith
  · rw [sub_self,abs_zero]; unfold apexCost;positivity

theorem interior_compare (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
      |tri N raw raw - interiorCross N L| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hk,v⟩ := core_compare rh
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨E,he,b⟩ := nonprime_top_cost
  refine ⟨K+12*apexCost C E,by unfold apexCost;positivity,?_⟩
  intro N L hn a
  have ln : 0 ≤ Real.log N := by linarith [log_lower N (by omega)]
  apply (abs_sub_le _ (coreCross N L) _).trans
  have y : |coreCross N L - interiorCross N L| ≤ L*(2*apexCost C E*N*Real.log N) := by
    unfold coreCross interiorCross
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range L, 2*apexCost C E*N*Real.log N := by
        refine sum_le_sum fun k hk => ?_
        have hl := mem_range.mp hk
        have hx : 2*2^k+1 ≤ cutoffH L := by
          rw [cutoffH,ite_eq_right (by omega : L ≠ 0)]
          have v := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
          omega
        have hp : 1 ≤ edgeCut N k := by
          refine le_min (Nat.one_le_iff_ne_zero.mpr (by positivity)) ?_
          rw [Nat.le_nthRoot_iff (by decide : 3 ≠ 0),one_pow]
          exact Nat.one_le_iff_ne_zero.mpr (by positivity)
        exact edge_band _ _ _ _ _ C E hn hp (min_le_left _ _) hx hc.le s he b
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  linarith [v N L hn a,mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ 6*Real.log N by linarith)
    (show 0 ≤ 2*apexCost C E*N*Real.log N by unfold apexCost;positivity)]

def InteriorBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
    |interiorCross N L| ≤ K*N*(Real.log N)^2

theorem rh_interior_iff :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → InteriorBound) := by
  change (RiemannHypothesis → SharpBound) ↔ _
  constructor
  · intro h rh
    obtain ⟨K,hk,c⟩ := interior_compare rh
    obtain ⟨B,hb,b⟩ := h rh
    refine ⟨B+K,by positivity,?_⟩
    intro N L hn a
    have e := abs_le.mp (c N L hn a)
    have d := abs_le.mp (b N (by omega))
    rw [abs_le];constructor <;> linarith
  · intro h rh
    obtain ⟨K,hk,c⟩ := interior_compare rh
    obtain ⟨B,hb,b⟩ := h rh
    refine ⟨B+K+2,by positivity,?_⟩
    intro N hn
    by_cases n : N = 2
    · subst N
      have e : tri 2 raw raw = 1 := by
        norm_num [tri,show Icc 1 2 = ({1,2}:Finset ℕ) by decide,raw]
      rw [e,abs_one]
      have l : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      nlinarith [mul_nonneg (add_nonneg hb.le hk.le) (sq_nonneg (Real.log 2))]
    have n3 : 3 ≤ N := by omega
    obtain ⟨L,a⟩ := choose_hscale N hn
    have e := abs_le.mp (c N L n3 a)
    have d := abs_le.mp (b N L n3 a)
    have z : 0 ≤ (N:ℝ)*(Real.log N)^2 := by positivity
    rw [abs_le]; constructor <;> linarith

end
end TriangleSpectrum
#print axioms TriangleSpectrum.interior_compare
#print axioms TriangleSpectrum.rh_interior_iff
