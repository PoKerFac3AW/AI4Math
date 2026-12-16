import BluePrune
import BlueDeep
open Finset TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def bigCut (N h : ℕ) := max (Nat.nthRoot 2 N + 1) (Nat.nthRoot 3 (N^2*h) + 1)

def prunedBand (N X h P Q T G : ℕ) : ℝ :=
  (11*pruned N X N h P Q T G + 8*pruned N X (N-h) h P Q T G +
    2*pruned N X (N-2*h) h P Q T G)/(12*h)

def lastCross (N L : ℕ) :=
  ∑ k ∈ range L, prunedBand N (cutoffH L) (2^k) (edgeCut N k)
    (wideQ N) (Nat.nthRoot 3 (N^2)) (bigCut N (2^k))

theorem pruned_band (N X h P Q T : ℕ) (hh : 0 < h) (hx : 2*h+1 ≤ X) (hn : X ≤ N) :
    |survivorBand N X h P Q T - prunedBand N X h P Q T (bigCut N h)| ≤
      7840*Real.exp 6*N*(1+Real.log N) := by
  have hg : N < (bigCut N h)^2 :=
    (Nat.lt_pow_nthRoot_add_one (by decide : 2 ≠ 0) N).trans_le
      (Nat.pow_le_pow_left (le_max_left _ _) 2)
  have hs : N^2*h ≤ (bigCut N h)^3 :=
    (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) (N^2*h)).le.trans
      (Nat.pow_le_pow_left (le_max_right _ _) 3)
  have a := abs_le.mp (prune_cost N X N h P Q T _ hg hs hh (by omega) le_rfl (by omega))
  have b := abs_le.mp (prune_cost N X (N-h) h P Q T _ hg hs hh (by omega) (by omega) (by omega))
  have c := abs_le.mp (prune_cost N X (N-2*h) h P Q T _ hg hs hh (by omega) (by omega) (by omega))
  unfold survivorBand prunedBand
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith

theorem last_compare (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
      |tri N raw raw - lastCross N L| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hk,v⟩ := deep_compare rh
  refine ⟨K+141120*Real.exp 6,by positivity,?_⟩
  intro N L hn a
  have ln : 0 ≤ Real.log N := by linarith [log_lower N (by omega)]
  have cu : cutoffH L ≤ N := by
    have e : (1:ℝ) ≤ (1+Real.log N)^2 := by nlinarith
    have x := (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (cutoffH L)) e).trans a.1
    exact_mod_cast x
  apply (abs_sub_le _ (deepCross N L) _).trans
  have y : |deepCross N L - lastCross N L| ≤ L*(7840*Real.exp 6*N*(1+Real.log N)) := by
    unfold deepCross survivorTotal lastCross
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range L, 7840*Real.exp 6*N*(1+Real.log N) := by
        refine sum_le_sum fun k hk => ?_
        have hl := mem_range.mp hk
        have hx : 2*2^k+1 ≤ cutoffH L := by
          rw [cutoffH,ite_eq_right (by omega : L ≠ 0)]
          have v := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
          omega
        exact pruned_band _ _ _ _ _ _ (by positivity) hx cu
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  have z := mul_le_mul (show (L:ℝ) ≤ 6*Real.log N by linarith)
    (show 1+Real.log N ≤ 3*Real.log N by linarith [log_lower N (by omega)]) (by positivity) (by positivity)
  linarith [v N L hn a,mul_le_mul_of_nonneg_right z (show 0 ≤ 7840*Real.exp 6*N by positivity)]

def PrunedBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
    |lastCross N L| ≤ K*N*(Real.log N)^2

theorem rh_pruned_iff :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → PrunedBound) := by
  change (RiemannHypothesis → SharpBound) ↔ _
  constructor
  · intro h rh
    obtain ⟨K,hk,c⟩ := last_compare rh
    obtain ⟨B,hb,b⟩ := h rh
    refine ⟨B+K,by positivity,?_⟩
    intro N L hn a
    have e := abs_le.mp (c N L hn a)
    have d := abs_le.mp (b N (by omega))
    rw [abs_le];constructor <;> linarith
  · intro h rh
    obtain ⟨K,hk,c⟩ := last_compare rh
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
#print axioms TriangleSpectrum.last_compare
#print axioms TriangleSpectrum.rh_pruned_iff
