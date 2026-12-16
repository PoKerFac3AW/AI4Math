import BlueWeightedOverlap
open MeasureTheory Finset
namespace BlueWeightedOverlap
noncomputable section

theorem continuous_kernel {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (w : Ω → ℝ) (f : ι → Ω → ℝ) (a : ι → ℝ) (B : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (overlap : ∀ x, ∑ i ∈ s, f i x ≤ B)
    (hi : ∀ i ∈ s, Integrable (fun x => w x * f i x) μ)
    (hj : Integrable (fun x => w x * (∑ i ∈ s, f i x * a i)^2) μ) :
    (∫ x, w x * (∑ i ∈ s, f i x*a i)^2 ∂μ) ≤
      B * ∑ i ∈ s, a i^2 * (∫ x, w x * f i x ∂μ) := by
  let g := fun i x => a i^2 * (w x * f i x)
  have ig : ∀ i ∈ s, Integrable (g i) μ := fun i h => (hi i h).const_mul _
  have p (x : Ω) : w x*(∑ i ∈ s, f i x*a i)^2 ≤ B*(∑ i ∈ s, g i x) := by
    have t := weighted_square s (fun i => f i x) a (fun i hi => hf i hi x)
    apply (mul_le_mul_of_nonneg_left t (hw x)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (overlap x)
      (sum_nonneg (fun i h => mul_nonneg (hf i h x) (sq_nonneg (a i))))) (hw x)).trans
    simp only [g,mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => by ring)
  have q := integral_mono hj ((integrable_finsetSum s ig).const_mul B) p
  rw [integral_const_mul,integral_finsetSum s ig] at q
  simpa only [g,integral_const_mul] using q

end
end BlueWeightedOverlap
#print axioms BlueWeightedOverlap.continuous_kernel
