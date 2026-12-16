import TriangleSignedInterior
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def err (i : ℕ) := Chebyshev.psi i - (i:ℝ)

lemma err_sum (i : ℕ) : err i = ∑ a ∈ Ioc 0 i, raw a := by
  simp [err,Chebyshev.psi,raw,sum_sub_distrib]

lemma win_err (M t i : ℕ) (hi : i ≤ M) :
    win raw M t i = err i - err (i-min t M) := by
  have e : (Icc 1 M).filter (fun a => a ≤ i ∧ i < a+t) = Ioc (i-min t M) i := by
    ext; simp; omega
  rw [win,← sum_filter,e,err_sum,err_sum,eq_sub_iff_add_eq',sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.sub_le _ _)]

theorem discrete_identity (M t : ℕ) :
    energy raw M t = (∑ i ∈ range (min t M), err i ^ 2) +
      ∑ j ∈ range (M+1-min t M), (err (j+min t M) - err j)^2 := by
  unfold energy
  rw [← sum_range_add_sum_Ico _ (show min t M ≤ M+1 by omega)]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [win_err M t i (by omega),show i-min t M=0 by omega,show err 0 = 0 by simp [err_sum],sub_zero]
  · apply sum_bij (fun i _ => i-min t M)
    · intro i hi; simp only [mem_Ico,mem_range] at *; omega
    · intro i hi j hj eq; simp only [mem_Ico] at *; omega
    · intro j hj; refine ⟨j+min t M,?_,?_⟩ <;> simp only [mem_Ico,mem_range] at * <;> omega
    · intro i hi
      have := mem_Ico.mp hi
      rw [win_err M t i (by omega),Nat.sub_add_cancel this.1]

theorem discrete_selberg (M : ℕ) (A B : ℝ) (ha : 0 ≤ A)
    (cramer : ∀ h ≤ M, (∑ i ∈ range h, err i^2) ≤ A*h^2)
    (selberg : ∀ h ≤ M, (∑ j ∈ range (M+1-h), (err (j+h)-err j)^2) ≤ B*M*h) :
    windowBound M (A+B) := by
  intro t
  rw [discrete_identity]
  have hm := min_le_right t M
  apply (add_le_add (cramer _ hm) (selberg _ hm)).trans
  have a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : ((min t M:ℕ):ℝ) ≤ M)
    (show 0 ≤ A*(min t M:ℕ) by positivity)
  linarith
end
end TriangleSharp
#print axioms TriangleSharp.discrete_selberg
#print TriangleSharp.primeInterior
#print TriangleSharp.signedInterior
#check TriangleSharp.signed_interior
#print axioms TriangleSharp.signed_interior
