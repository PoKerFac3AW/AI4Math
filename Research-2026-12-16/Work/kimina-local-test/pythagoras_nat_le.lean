import Mathlib
namespace Benchmark
theorem goal : ∀ n : ℕ, n ≤ n + 1 := by
  intro n
  have h : n ≤ n + 1 := by
    -- Use the fact that adding a natural number to itself is non-negative
    have h₁ : n + 1 ≥ n := by
      -- Prove that n + 1 is greater than or equal to n
      omega
    -- Use the fact that n + 1 ≥ n to conclude n ≤ n + 1
    omega
  exact h
end Benchmark

#print axioms Benchmark.goal
