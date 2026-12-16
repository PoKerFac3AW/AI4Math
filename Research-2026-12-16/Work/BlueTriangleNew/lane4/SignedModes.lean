import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/- Finite real algebra only: no zero-density, RH or Fourier truncation hypotheses. -/
namespace TriangleSignedModes
open Finset
noncomputable section
variable {I K : Type*}

def coord (J : Finset I) (a : I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i ∈ J, x i * a i

def kernel (S : Finset K) (A B : K → I → ℝ) (i j : I) : ℝ :=
  ∑ k ∈ S, (A k i * A k j - B k i * B k j)

private theorem factor (J : Finset I) (S : Finset K) (A B : K → I → ℝ) (x y : I → ℝ) :
    (∑ i ∈ J, ∑ j ∈ J, x i * y j * kernel S A B i j) =
      ∑ k ∈ S, (coord J (A k) x * coord J (A k) y -
        coord J (B k) x * coord J (B k) y) := by
  unfold kernel
  simp only [Finset.mul_sum]
  calc
    _ = ∑ i ∈ J, ∑ k ∈ S, ∑ j ∈ J,
        x i * y j * (A k i * A k j - B k i * B k j) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      unfold coord
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

/-- The retained real signature, even after arbitrary invisible perturbations
on either input. Indices in J can represent different copies of a repeated zero. -/
theorem signed_mixed_vanishing (J : Finset I) (S : Finset K) (A B : K → I → ℝ)
    (x y d f : I → ℝ)
    (hd : ∀ k ∈ S, coord J (A k) d = 0 ∧ coord J (B k) d = 0)
    (hf : ∀ k ∈ S, coord J (A k) f = 0 ∧ coord J (B k) f = 0) :
    (∑ i ∈ J, ∑ j ∈ J, (x i + d i) * (y j + f j) * kernel S A B i j) =
      ∑ k ∈ S, (coord J (A k) x * coord J (A k) y -
        coord J (B k) x * coord J (B k) y) := by
  rw [factor J S A B (fun i => x i + d i) (fun j => y j + f j)]
  apply sum_congr rfl
  intro k hk
  have add (a v w : I → ℝ) :
      coord J a (fun i => v i + w i) = coord J a v + coord J a w := by
    simp only [coord, add_mul, sum_add_distrib]
  rw [add, add, add, add, (hd k hk).1, (hd k hk).2, (hf k hk).1, (hf k hk).2]
  ring

#print axioms signed_mixed_vanishing
end
end TriangleSignedModes

