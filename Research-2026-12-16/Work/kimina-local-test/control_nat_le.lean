import Mathlib
namespace Benchmark
theorem goal : ∀ n : ℕ, n ≤ n + 1 := by
  intro n
  omega
end Benchmark

#print axioms Benchmark.goal
