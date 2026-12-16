import Mathlib
open Finset
namespace BlueWeightedOverlap
noncomputable section

theorem weighted_square {ι : Type*} (s : Finset ι) (f a : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i * a i)^2 ≤ (∑ i ∈ s, f i)*(∑ i ∈ s, f i * a i^2) := by
  let u := fun i => Real.sqrt (f i)
  have hu (i) (hi : i ∈ s) : u i ^ 2 = f i := Real.sq_sqrt (hf i hi)
  have h := Finset.sum_mul_sq_le_sq_mul_sq s u (fun i => u i*a i)
  have e : ∑ i ∈ s, u i*(u i*a i) = ∑ i ∈ s, f i*a i := by
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc,← sq,hu i hi]
  have d : ∑ i ∈ s, (u i*a i)^2 = ∑ i ∈ s, f i*a i^2 := by
    refine sum_congr rfl fun i hi => ?_
    rw [mul_pow,hu i hi]
  rwa [e,d,sum_congr rfl hu] at h

theorem kernel_energy {ι Ω : Type*} (s : Finset ι) (t : Finset Ω)
    (w : Ω → ℝ) (f : Ω → ι → ℝ) (a : ι → ℝ) (B : ℝ)
    (hw : ∀ x ∈ t, 0 ≤ w x) (hf : ∀ x ∈ t, ∀ i ∈ s, 0 ≤ f x i)
    (overlap : ∀ x ∈ t, ∑ i ∈ s, f x i ≤ B) :
    (∑ x ∈ t, w x * (∑ i ∈ s, f x i*a i)^2) ≤
      B * ∑ i ∈ s, a i^2 * ∑ x ∈ t, w x * f x i := by
  calc
    _ ≤ ∑ x ∈ t, w x * (B * ∑ i ∈ s, f x i * a i^2) := by
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw x hx)
      exact (weighted_square s (f x) a (hf x hx)).trans
        (mul_le_mul_of_nonneg_right (overlap x hx) (sum_nonneg fun i hi => mul_nonneg (hf x hx i hi) (sq_nonneg _)))
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => sum_congr rfl fun x hx => ?_
      ring

theorem block_square (M G L r U V : ℝ) (hm : 0 < M) (hg : 0 < G) (hl : 0 ≤ L)
    (hr : 0 ≤ r) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (sparse : U ≤ (1+G*r)*L/(M*G)) (dense : V ≤ M*L^3) :
    U*V ≤ L^4 * (1/G+r) := by
  apply (mul_le_mul sparse dense hv (by positivity)).trans
  exact le_of_eq (by field_simp)

theorem geom_product (A B K : ℝ) (ha : 0 ≤ A) (hab : A ≤ B) (hk : 0 < K) :
    (A/Real.sqrt K)^2 ≤ A*B/K := by
  rw [div_pow,Real.sq_sqrt hk.le,sq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab ha) hk.le

end
end BlueWeightedOverlap
#print axioms BlueWeightedOverlap.kernel_energy
#print axioms BlueWeightedOverlap.block_square
#print axioms BlueWeightedOverlap.geom_product


