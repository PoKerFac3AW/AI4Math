import BluePruneRH
import BlueMask
open Finset TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def sharedCut (N h : ℕ) := max (Nat.nthRoot 2 N + 1) (max (wideQ N + 1) (2*h))

def coreCross (N L : ℕ) :=
  ∑ k ∈ range L, prunedBand N (cutoffH L) (2^k) (edgeCut N k)
    (wideQ N) (Nat.nthRoot 3 (N^2)) (sharedCut N (2^k))

lemma shared_band (N X h P Q T G : ℕ) (hn : 3 ≤ N) (hh : 0 < h) (hx : 2*h+1 ≤ X)
    (hg : N < G^2) (hp : P < G) (hq : Q < G) (ht : T ≤ N) (he : 2*h ≤ G) :
    |survivorBand N X h P Q T - prunedBand N X h P Q T G| ≤
      2*bulkK*N*Real.log N := by
  have f (M : ℕ) (hm : M ≤ N) :
      |survivor N X M h P Q T - pruned N X M h P Q T G| ≤ bulkK*N*h*Real.log N := by
    rw [bulk_split _ _ _ _ _ _ _ _ hg hp hq ht]
    exact bulk_cost N X M h G hn hg he (by omega) hm
  have a := abs_le.mp (f N le_rfl)
  have b := abs_le.mp (f (N-h) (by omega))
  have c := abs_le.mp (f (N-2*h) (by omega))
  unfold survivorBand prunedBand
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<12*h),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith

theorem core_compare (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
      |tri N raw raw - coreCross N L| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hk,v⟩ := deep_compare rh
  refine ⟨K+12*bulkK,by unfold bulkK;positivity,?_⟩
  intro N L hn a
  have ln : 0 ≤ Real.log N := by linarith [log_lower N (by omega)]
  apply (abs_sub_le _ (deepCross N L) _).trans
  have y : |deepCross N L - coreCross N L| ≤ L*(2*bulkK*N*Real.log N) := by
    unfold deepCross survivorTotal coreCross
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range L, 2*bulkK*N*Real.log N := by
        refine sum_le_sum fun k hk => ?_
        have hl := mem_range.mp hk
        have hx : 2*2^k+1 ≤ cutoffH L := by
          rw [cutoffH,ite_eq_right (by omega : L ≠ 0)]
          have v := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
          omega
        have ht : Nat.nthRoot 3 (N^2) ≤ N := by
          have e : (Nat.nthRoot 3 (N^2))^3 ≤ N^2 :=
            (Nat.le_nthRoot_iff (by decide : 3≠0)).mp le_rfl
          by_contra! t
          have z := Nat.pow_lt_pow_left t (by decide : 3≠0)
          have l : N^2 ≤ N^3 := Nat.pow_le_pow_right (by omega) (by decide)
          omega
        have z : 0 < (2:ℕ)^k := by positivity
        apply shared_band _ _ _ _ _ _ _ hn z hx _ _ _ ht _
        · exact (Nat.lt_pow_nthRoot_add_one (by decide : 2≠0) N).trans_le
            (Nat.pow_le_pow_left (le_max_left _ _) 2)
        · unfold sharedCut edgeCut; omega
        · unfold sharedCut;omega
        · unfold sharedCut;omega
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have hl : (L:ℝ)+1 ≤ 6*Real.log N :=
    (add_le_add_left (Nat.cast_le.mpr a.2.2) 1).trans (layers N (by omega))
  linarith [v N L hn a,mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ 6*Real.log N by linarith)
    (show 0 ≤ 2*bulkK*N*Real.log N by unfold bulkK;positivity)]

def CoreBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
    |coreCross N L| ≤ K*N*(Real.log N)^2

theorem rh_core_iff :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → CoreBound) := by
  change (RiemannHypothesis → SharpBound) ↔ _
  constructor
  · intro h rh
    obtain ⟨K,hk,c⟩ := core_compare rh
    obtain ⟨B,hb,b⟩ := h rh
    refine ⟨B+K,by positivity,?_⟩
    intro N L hn a
    have e := abs_le.mp (c N L hn a)
    have d := abs_le.mp (b N (by omega))
    rw [abs_le];constructor <;> linarith
  · intro h rh
    obtain ⟨K,hk,c⟩ := core_compare rh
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
#print axioms TriangleSpectrum.core_compare
#print axioms TriangleSpectrum.rh_core_iff
