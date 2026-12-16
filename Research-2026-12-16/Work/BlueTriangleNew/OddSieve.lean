import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
open Finset
namespace OddSieve
variable {ι κ : Type*}

theorem diagonalize (s : Finset ι) (D : Finset κ) (a : ι → ℝ)
    (c : κ → ℝ) (u : κ → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, a i * a j * (∑ d ∈ D, c d * u d i * u d j)) =
      ∑ d ∈ D, c d * (∑ i ∈ s, a i * u d i)^2 := by
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem centered (D : Finset κ) (c w r : κ → ℝ) (x : ℝ) :
    (∑ d ∈ D, c d * (r d * x + w d)^2) -
       (∑ d ∈ D, c d * (r d)^2) * x^2 =
      ∑ d ∈ D, c d * w d * (2 * r d * x + w d) := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun d _ => by ring)
#print axioms diagonalize
#print axioms centered
end OddSieve

