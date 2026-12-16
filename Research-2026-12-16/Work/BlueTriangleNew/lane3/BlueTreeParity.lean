import BlueReflectArea
open Finset
namespace TriangleReflection
noncomputable section

/-! The even tent used in ActualPeakTree (8) has the opposite parity law
to the signed band of triangle_band. -/
theorem mixed_zero (a c : ℤ) (X : ℤ → ℝ) :
    ∑ i ∈ Icc a (c-a), evenPart X c i * oddPart X c i = 0 := by
  have e := reverse_sum a c (fun i => evenPart X c i * oddPart X c i)
  have k (i : ℤ) : evenPart X c (c-i) * oddPart X c (c-i) =
      -(evenPart X c i * oddPart X c i) := by
    unfold evenPart oddPart
    rw [show c-(c-i)=i by omega]
    ring
  simp only [k, sum_neg_distrib] at e
  linarith

theorem tree_tent (a d : ℤ) (X : ℤ → ℝ) :
    ∑ i ∈ Icc 1 (a+2*d-2), X i * X (a+2*d-1-i) =
    (∑ i ∈ Icc 1 (a+2*d-2), evenPart X (a+2*d-1) i ^ 2) -
    (∑ i ∈ Icc 1 (a+2*d-2), oddPart X (a+2*d-1) i ^ 2) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold evenPart oddPart
  ring

#print axioms mixed_zero
#print axioms tree_tent
end
end TriangleReflection