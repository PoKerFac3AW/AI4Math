import BlueTriangleDensity
import BlueRealLocal
open Finset Filter MGWLS BlueTriangleAssembly
open scoped Topology
namespace BlueRHTriangle
noncomputable section

theorem local_estimate (hRH : RHyp) : Arithmetic := BlueMainBlock.physical hRH

theorem uniform_of_central (hRH : RHyp) (hm : Central) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
        (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| ≤
        C*N*(Real.log N)^2 :=
  pointwise hRH (local_estimate hRH) hm

theorem maximal_average (hRH : RHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, ∑ k ∈ range J, peak k ≤ C*J :=
  average hRH (local_estimate hRH)

theorem rare (hRH : RHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, ∀ u : ℝ, 0 < u → ((bad J u).card:ℝ) ≤ C*J/u := by
  obtain ⟨C,hc,h⟩ := maximal_average hRH
  exact ⟨C,hc,fun J u hu => (le_div_iff₀ hu).mpr ((count J u).trans (h J))⟩

theorem density (hRH : RHyp) (u : ℕ → ℝ) (hu : Tendsto u atTop atTop) :
    Tendsto (fun J => ((exceptions u J).card:ℝ)/J) atTop (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := maximal_average hRH
  exact thin C hc h u hu

#print axioms local_estimate
#print axioms uniform_of_central
#print axioms maximal_average
#print axioms rare
#print axioms density
end
end BlueRHTriangle
