import TrianglePulseSpec
open Finset AnalyticNumberTheory.SieveMethods
namespace TriangleSpectrum
noncomputable section

theorem block_double (θ : ℝ) (h : ℕ) :
    block θ (2*h) = block θ h * (1 + e (θ*h)) := by
  rw [two_mul, block, sum_range_add]
  simp only [Nat.cast_add, mul_add, e_add]
  rw [← mul_sum, block, mul_one, mul_comm (e _)]

theorem response_double (θ : ℝ) (h : ℕ) :
    ‖response θ h‖^2 = 4 * ‖block θ h‖^2 - ‖block θ (2*h)‖^2 := by
  rw [response, norm_star, block_double, norm_mul, norm_mul, mul_pow, mul_pow]
  have z := parallelogram_law_with_norm ℝ (1:ℂ) (e (θ*h))
  rw [norm_one, norm_e] at z
  linear_combination ‖block θ h‖^2 * z

theorem residual_exact (q h : ℕ) (hq : 0 < q) :
    (∑ r ∈ range q, ‖block (r/q:ℝ) (h%q)‖^2) = (q:ℝ) * (h%q:ℕ) := by
  let b := fun t : ℕ => if t < h%q then (1:ℂ) else 0
  have eq (r : ℕ) : block (r/q:ℝ) (h%q) =
      ∑ t ∈ range q, b t * e ((r:ℝ)*t/q) := by
    unfold block b
    simp only [ite_mul,one_mul,zero_mul,← sum_filter]
    rw [show (range q).filter (fun t => t < h%q) = range (h%q) by
      ext t; simp only [mem_filter,mem_range]; have := Nat.mod_lt h hq; omega]
    simp_rw [div_mul_eq_mul_div]
  simp_rw [eq]
  rw [← parseval_mod_prime q hq]
  have sqb (i : ℕ) : ‖b i‖^2 = if i < h%q then (1:ℝ) else 0 := by
    unfold b; split <;> simp
  simp_rw [sqb]
  rw [← sum_filter, show (range q).filter (fun t => t < h%q) = range (h%q) by
      ext t; simp only [mem_filter,mem_range]; have := Nat.mod_lt h hq; omega]
  simp

theorem nonzero_power (q h : ℕ) (hq : 0 < q) :
    (∑ r ∈ (range q).erase 0, ‖block (r/q:ℝ) h‖^2) =
      (q:ℝ) * (h%q:ℕ) - ((h%q:ℕ):ℝ)^2 := by
  have eq : (∑ r ∈ (range q).erase 0, ‖block (r/q:ℝ) h‖^2) =
      ∑ r ∈ (range q).erase 0, ‖block (r/q:ℝ) (h%q)‖^2 := by
    refine sum_congr rfl fun r hr => ?_
    rw [reduce_block q r h (Nat.pos_of_ne_zero (mem_erase.mp hr).1)
      (mem_range.mp (mem_erase.mp hr).2)]
  rw [eq, ← residual_exact q h hq, ← sum_erase_add _ _ (mem_range.mpr hq : 0 ∈ range q)]
  simp [block, e_zero]

theorem exact_response_power (q h : ℕ) (hq : 0 < q) :
    (∑ r ∈ range q, ‖response (r/q:ℝ) h‖^2) =
      2 * (q:ℝ) * (min (h%q) (q - h%q) : ℕ) := by
  rw [← sum_erase_add _ _ (mem_range.mpr hq : 0 ∈ range q)]
  have z : ‖response ((0:ℕ)/q:ℝ) h‖^2 = 0 := by simp [response]
  rw [z,add_zero]
  simp_rw [response_double]
  rw [sum_sub_distrib, ← mul_sum, nonzero_power _ _ hq, nonzero_power _ _ hq]
  have lt := Nat.mod_lt h hq
  have eq : 2*h%q = 2*(h%q)%q := by simp [Nat.mul_mod]
  by_cases le : 2*(h%q) < q
  · rw [eq, Nat.mod_eq_of_lt le, min_eq_left (by omega : h%q ≤ q-h%q)]
    push_cast
    ring
  · rw [eq, Nat.mod_eq_sub_mod (by omega : q ≤ 2*(h%q)),
        Nat.mod_eq_of_lt (show 2*(h%q)-q < q by omega),
        min_eq_right (by omega : q-h%q ≤ h%q),
        Nat.cast_sub (by omega : q ≤ 2*(h%q)), Nat.cast_sub lt.le]
    push_cast
    ring
end
end TriangleSpectrum
#print axioms TriangleSpectrum.exact_response_power
