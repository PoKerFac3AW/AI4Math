import BlueThreePhases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
namespace BlueOddPhase
noncomputable section
set_option maxHeartbeats 600000

def walk (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, |Real.cos (x (j+1)-x j)|

theorem walk_succ (x : ℕ → ℝ) (n : ℕ) :
    walk x (n+1) = walk x n + |Real.cos (x (n+1)-x n)| := by
  unfold walk
  rw [sum_range_succ]

theorem sin_step (a b : ℝ) : |Real.sin (a+b)| ≤ |Real.cos a| + |Real.cos b| := by
  rw [Real.sin_add, add_comm (|Real.cos a|)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

theorem cos_step (a b : ℝ) : |Real.cos (a+b)| ≤ |Real.sin a| + |Real.cos b| := by
  rw [Real.cos_add, add_comm (|Real.sin a|)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

theorem even_walk (x : ℕ → ℝ) (k : ℕ) :
    |Real.sin (x (2*k)-x 0)| ≤ walk x (2*k) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, walk_succ, walk_succ]
    have h1 := cos_step (x (2*k)-x 0) (x (2*k+1)-x (2*k))
    rw [show x (2*k)-x 0+(x (2*k+1)-x (2*k))=x (2*k+1)-x 0 by ring] at h1
    have h2 := sin_step (x (2*k+1)-x 0) (x (2*k+1+1)-x (2*k+1))
    rw [show x (2*k+1)-x 0+(x (2*k+1+1)-x (2*k+1))=x (2*k+1+1)-x 0 by ring] at h2
    linarith

theorem odd_cycle (x : ℕ → ℝ) (k : ℕ) (h : x (2*k+1) = x 0) :
    1 ≤ ∑ j ∈ range (2*k+1), |Real.cos (x (j+1)-x j)| := by
  change 1 ≤ walk x (2*k+1)
  rw [walk_succ]
  have h1 := cos_step (x (2*k)-x 0) (x (2*k+1)-x (2*k))
  rw [show x (2*k)-x 0+(x (2*k+1)-x (2*k))=x (2*k+1)-x 0 by ring,
      h, sub_self, Real.cos_zero, abs_one] at h1
  rw [h]
  exact h1.trans (add_le_add (even_walk x k) le_rfl)

#print axioms even_walk
#print axioms odd_cycle
end
end BlueOddPhase

