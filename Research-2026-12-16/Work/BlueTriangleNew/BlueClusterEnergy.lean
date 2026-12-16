import BlueResonance

set_option maxHeartbeats 800000
open Finset
namespace BlueClusterEnergy
noncomputable section

/-- A summable difference kernel is controlled by the squared masses of the bins. -/
theorem difference_kernel_bound (s : Finset ℤ) (c : ℤ → ℝ) (K : ℤ → ℝ)
    (hK : Summable K) (hpos : ∀ n, 0 ≤ K n) :
    (∑ m ∈ s, ∑ n ∈ s, K (m-n) * c m * c n) ≤
      (∑' z, K z) * ∑ m ∈ s, (c m)^2 := by
  let C := ∑' z, K z
  have hr (m : ℤ) : (∑ n ∈ s, K (m-n)) ≤ C :=
    BlueResonance.sampled_sum_le s (fun n => m-n) K hK hpos
      (by intro i hi j hj he; dsimp at he; omega)
  have hc (n : ℤ) : (∑ m ∈ s, K (m-n)) ≤ C :=
    BlueResonance.sampled_sum_le s (fun m => m-n) K hK hpos
      (by intro i hi j hj he; dsimp at he; omega)
  have he : 2 * (∑ m ∈ s, ∑ n ∈ s, K (m-n) * c m * c n) ≤
      (∑ m ∈ s, ∑ n ∈ s, K (m-n) * (c m)^2) +
      (∑ m ∈ s, ∑ n ∈ s, K (m-n) * (c n)^2) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro m hm
    apply sum_le_sum
    intro n hn
    have h := mul_nonneg (hpos (m-n)) (sq_nonneg (c m-c n))
    nlinarith
  have hleft : (∑ m ∈ s, ∑ n ∈ s, K (m-n) * (c m)^2) ≤
      C * ∑ m ∈ s, (c m)^2 := by
    simp_rw [← sum_mul]
    rw [mul_sum]
    exact sum_le_sum fun m hm => by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hr m) (sq_nonneg (c m))
  have hright : (∑ m ∈ s, ∑ n ∈ s, K (m-n) * (c n)^2) ≤
      C * ∑ n ∈ s, (c n)^2 := by
    rw [sum_comm]
    simp_rw [← sum_mul]
    rw [mul_sum]
    exact sum_le_sum fun n hn => by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hc n) (sq_nonneg (c n))
  dsimp [C] at *
  linarith

/-- Geometric damping therefore needs no minimum gap between the original points. -/
theorem geometric_bound (s : Finset ℤ) (c : ℤ → ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hql : q < 1) :
    (∑ m ∈ s, ∑ n ∈ s, q ^ (m-n).natAbs * c m * c n) ≤
      (∑' z : ℤ, q ^ z.natAbs) * ∑ m ∈ s, (c m)^2 :=
  difference_kernel_bound s c (fun z : ℤ => q ^ z.natAbs)
    (BlueResonance.geometric_moments hq hql).1 (fun z : ℤ => pow_nonneg hq z.natAbs)

end
end BlueClusterEnergy
#print axioms BlueClusterEnergy.difference_kernel_bound
#print axioms BlueClusterEnergy.geometric_bound


