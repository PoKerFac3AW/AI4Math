import Mathlib
namespace Benchmark
theorem goal : ∀ x y : ℤ, (x + y)^2 = x^2 + 2*x*y + y^2 := by
  intro x y
  have h₁ : (x + y)^2 = x^2 + 2*x*y + y^2 := by
    ring
  exact h₁
end Benchmark

#print axioms Benchmark.goal
