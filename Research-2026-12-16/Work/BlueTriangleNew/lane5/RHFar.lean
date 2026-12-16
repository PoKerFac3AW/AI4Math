import GlobalAdd
import TriangleHaarFar
open Finset
namespace TriangleSharp

theorem RH_selbergInput (rh : RiemannHypothesis) : ∃ K : ℝ, 0 < K ∧ SelbergInput K := by
  obtain ⟨K,hk,allD⟩ := BlueGrid.RH_all_D rh
  refine ⟨K,hk,?_⟩
  intro M h hh hm
  rw [integral_J]
  have k := allD M h hh hm
  simp only [BlueGrid.D_eq] at k
  exact k


theorem RH_far_exact :
    (RiemannHypothesis → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - (1:ℝ)) * (ArithmeticFunction.vonMangoldt b - (1:ℝ))|
        ≤ K*N*(Real.log N)^2) ↔ (RiemannHypothesis → DistinctHaarBound) := by
  apply rh_far_iff
  intro rh
  obtain ⟨K,hk,g⟩ := RH_selbergInput rh
  exact ⟨K,hk.le,g⟩
end TriangleSharp
#print axioms TriangleSharp.RH_far_exact
