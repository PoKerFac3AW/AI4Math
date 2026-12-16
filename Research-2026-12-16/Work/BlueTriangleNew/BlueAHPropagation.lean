import BlueAHProbe

open Finset
namespace BlueAHPropagation
noncomputable section

/-- Integer dilation of a sine has at most linear growth in absolute value. -/
theorem abs_sin_nat_mul (k : ℕ) (x : ℝ) :
    |Real.sin ((k : ℝ) * x)| ≤ (k : ℝ) * |Real.sin x| := by
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (Real.abs_sin_sum_le (range k) (fun _ => x))

def phaseMoment {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (a : ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i j * Real.sin (a * (x i - x j))^2

/-- The phase error grows at most quadratically under integer shifts. -/
theorem phaseMoment_nat_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (k : ℕ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) :
    phaseMoment s x w k ≤ (k : ℝ)^2 * BlueAHProbe.defect s x w := by
  unfold phaseMoment BlueAHProbe.defect
  simp only [mul_sum]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  have h := abs_sin_nat_mul k (x i - x j)
  have hs : Real.sin ((k : ℝ) * (x i - x j))^2 ≤
      (k : ℝ)^2 * Real.sin (x i - x j)^2 := by
    nlinarith [sq_abs (Real.sin ((k : ℝ) * (x i - x j))),
      sq_abs (Real.sin (x i - x j)), abs_nonneg (Real.sin ((k : ℝ) * (x i - x j))),
      abs_nonneg (Real.sin (x i - x j)), Nat.cast_nonneg (α := ℝ) k]
  have hm := mul_le_mul_of_nonneg_left hs (hw i hi j hj)
  nlinarith

/-- Symmetric frequencies remove the total-weight factor from propagation. -/
theorem symmetric_form_bound {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (t a : ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) :
    BlueMicroPairs.form s x w (t + 2*a) + BlueMicroPairs.form s x w (t - 2*a) ≤
      2 * BlueMicroPairs.form s x w t + 4 * phaseMoment s x w a := by
  have hpoint (d : ℝ) :
      Real.cos ((t + 2*a)*d) + Real.cos ((t - 2*a)*d) ≤
        2 * Real.cos (t*d) + 4 * Real.sin (a*d)^2 := by
    have hp : (t + 2*a)*d = t*d + 2*(a*d) := by ring
    have hm : (t - 2*a)*d = t*d - 2*(a*d) := by ring
    rw [hp, hm, Real.cos_add, Real.cos_sub, Real.cos_two_mul_eq_one_sub]
    have hn : 0 ≤ (Real.cos (t*d) + 1) * Real.sin (a*d)^2 :=
      mul_nonneg (by linarith [Real.neg_one_le_cos (t*d)]) (sq_nonneg _)
    nlinarith
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, w i j *
        (Real.cos ((t + 2*a)*(x i-x j)) + Real.cos ((t - 2*a)*(x i-x j))) := by
      simp only [BlueMicroPairs.form, mul_add, sum_add_distrib]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, w i j *
        (2 * Real.cos (t*(x i-x j)) + 4 * Real.sin (a*(x i-x j))^2) := by
      apply sum_le_sum
      intro i hi
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hpoint _) (hw i hi j hj)
    _ = _ := by
      simp only [BlueMicroPairs.form, phaseMoment, mul_add, mul_sum, sum_add_distrib]
      congr 1 <;> apply sum_congr rfl <;> intro i hi <;>
        apply sum_congr rfl <;> intro j hj <;> ring

/-- Positivity at the reflected frequency turns the symmetric estimate into an upper bound. -/
theorem frequency_upper_nat {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (w : ι → ι → ℝ) (t : ℝ) (k : ℕ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hpos : 0 ≤ BlueMicroPairs.form s x w (t - 2*k)) :
    BlueMicroPairs.form s x w (t + 2*k) ≤
      2 * BlueMicroPairs.form s x w t + 4 * (k : ℝ)^2 * BlueAHProbe.defect s x w := by
  have h := symmetric_form_bound s x w t k hw
  have hd := phaseMoment_nat_le s x w k hw
  linarith

end
end BlueAHPropagation
#print axioms BlueAHPropagation.frequency_upper_nat
