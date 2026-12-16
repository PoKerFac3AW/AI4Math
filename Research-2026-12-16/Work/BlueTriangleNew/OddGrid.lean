import Mathlib.Tactic
open Finset
namespace OddGrid

theorem cell_budget {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (d : ℝ)
    (hc : ∀ i ∈ s, |c i| ≤ d * (a i * b i)) :
    (∑ i ∈ s, |c i|)^2 ≤ d^2 * ((∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, b i ^ 2) := by
  have h : ∑ i ∈ s, |c i| ≤ d * ∑ i ∈ s, a i * b i := by
    rw [mul_sum]
    exact sum_le_sum hc
  calc
    _ ≤ (d * ∑ i ∈ s, a i * b i)^2 := pow_le_pow_left₀ (by positivity) h 2
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq s a b) (sq_nonneg d)

theorem curvature (a b c u v w : ℝ) :
    c*w - 2*b*v + a*u = (c-2*b+a)*w + 2*(b-a)*(w-v) + a*(w-2*v+u) := by ring

theorem grid_error (d : ℕ) (v : ℕ → ℝ) :
    (∑ j ∈ range d, (v (j+2) - 2*v (j+1) + v j) * (j:ℝ) * ((d:ℝ)-j)) =
    (d:ℝ) * (v 1 + v (d+1)) - 2 * (∑ j ∈ range d, v (j+1)) + v 1 - v (d+1) := by
  have aux (k : ℕ) :
      (∑ j ∈ range k, (v (j+2) - 2*v (j+1) + v j) * (j:ℝ)) =
      (k:ℝ) * (v (k+1) - v k) - v (k+1) + v 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, sum_range_succ]
    push_cast
    have h : (∑ j ∈ range d, (v (j+2)-2*v (j+1)+v j)*(j:ℝ)*((d:ℝ)+1-j)) =
        (∑ j ∈ range d, (v (j+2)-2*v (j+1)+v j)*(j:ℝ)*((d:ℝ)-j)) +
        ∑ j ∈ range d, (v (j+2)-2*v (j+1)+v j)*(j:ℝ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h, ih, aux]
    ring

#print axioms cell_budget
#print axioms curvature
#print axioms grid_error
end OddGrid
