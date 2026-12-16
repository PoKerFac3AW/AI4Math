import BlueUnionTarget
import RHFar
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
open Finset TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def edgeCut (N k : ℕ) := min (2^k) (Nat.nthRoot 3 (N*2^k))
def finalCross (N L : ℕ) :=
  survivorTotal N L (edgeCut N) (Nat.nthRoot 2 N) (Nat.nthRoot 3 (N^2))

theorem final_compare (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
      |tri N raw raw - finalCross N L| ≤ K*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  refine ⟨24+21888*C+12*unionCost C, by unfold unionCost; positivity, ?_⟩
  intro N L hn a
  apply triangle_survivor _ _ _ _ _ C hn a hc.le s
  · intro k _
    unfold edgeCut
    refine ⟨le_min (Nat.one_le_iff_ne_zero.mpr (by positivity)) ?_,min_le_left _ _,?_⟩
    · rw [Nat.le_nthRoot_iff (by decide : 3 ≠ 0),one_pow]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · exact (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp (min_le_right _ _)
  · exact (Nat.le_nthRoot_iff (by decide : 2 ≠ 0)).mp le_rfl
  · exact (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp le_rfl

def SurvivorBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N L : ℕ, 3 ≤ N → admissible N L →
    |finalCross N L| ≤ K*N*(Real.log N)^2

theorem rh_survivor_iff :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → SurvivorBound) := by
  change (RiemannHypothesis → SharpBound) ↔ _
  constructor
  · intro h rh
    obtain ⟨K,hk,c⟩ := final_compare rh
    obtain ⟨B,hb,b⟩ := h rh
    refine ⟨B+K,by positivity,?_⟩
    intro N L hn a
    have e := abs_le.mp (c N L hn a)
    have d := abs_le.mp (b N (by omega))
    rw [abs_le];constructor <;> linarith
  · intro h rh
    obtain ⟨K,hk,c⟩ := final_compare rh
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
#print axioms TriangleSpectrum.final_compare
#print axioms TriangleSpectrum.rh_survivor_iff
