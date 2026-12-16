import GridBridge
open Finset
namespace BlueGrid
noncomputable section
def localJ (M h : ℕ) : ℝ := ∑ i ∈ Ico M (3*M), D i h

lemma pair (M h t : ℕ) (hm : h ≤ M) :
    (∑ i ∈ Ico M (2*M), D i h) ≤ 2*localJ M t + 2*localJ M (h+t) := by
  have sh : (∑ i ∈ Ico M (2*M), D (i+h) t) ≤ localJ M t := by
    have e : (∑ i ∈ Ico M (2*M), D (i+h) t) =
        ∑ j ∈ Ico (M+h) (2*M+h), D j t := by
      refine sum_bij (fun i _ => i+h) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi; simp only [mem_Ico] at *; omega
      · intro i hi j hj he; omega
      · intro i hi; simp only [mem_Ico] at hi
        exact ⟨i-h, mem_Ico.mpr (by omega), by omega⟩
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg (by intro i hi; simp only [mem_Ico] at *; omega)
      (fun _ _ _ => sq_nonneg _)
  have dir : (∑ i ∈ Ico M (2*M), D i (h+t)) ≤ localJ M (h+t) :=
    sum_le_sum_of_subset_of_nonneg (by intro i hi; simp only [mem_Ico] at *; omega)
      (fun _ _ _ => sq_nonneg _)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left sh (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left dir (by norm_num : (0:ℝ) ≤ 2)))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold D
  rw [← Nat.add_assoc,Nat.cast_add h t]
  nlinarith [sq_nonneg (2*Chebyshev.psi ↑(i+h+t:ℕ)-Chebyshev.psi ↑(i+h:ℕ)-Chebyshev.psi i-h-2*t)]

theorem RH_add_local (rh : RiemannHypothesis) (M h : ℕ)
    (large : 1100000000000000000 ≤ M) (hh : 0 < h)
    (small : 100000000000000*h ≤ M) :
    (∑ i ∈ Ico M (2*M), D i h) ≤
      122000000000*M*(h:ℝ)*(1+Real.log ((M:ℝ)/h))^2 := by
  have b := sum_le_sum (s:=Ico (2*h) (3*h)) (fun t _ => pair M h t (by omega))
  rw [sum_const, Nat.card_Ico, show 3*h-2*h=h by omega, nsmul_eq_mul,
    sum_add_distrib,←mul_sum,←mul_sum] at b
  have shift : (∑ t ∈ Ico (2*h) (3*h), localJ M (h+t)) =
      ∑ t ∈ Ico (3*h) (4*h), localJ M t := by
    refine sum_bij (fun t _ => h+t) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht; simp only [mem_Ico] at *; omega
    · intro i hi j hj e; omega
    · intro i hi; simp only [mem_Ico] at hi
      exact ⟨i-h, mem_Ico.mpr (by omega), by omega⟩
  rw [shift, ←mul_add, sum_Ico_consecutive _ (by omega : 2*h ≤ 3*h) (by omega : 3*h ≤ 4*h)] at b
  unfold localJ at b
  rw [sum_comm] at b
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (h:ℝ))
  apply b.trans
  exact (mul_le_mul_of_nonneg_left (RH_octave_local rh M h large hh small) (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_of_eq (by ring))
end
end BlueGrid
#print axioms BlueGrid.RH_add_local
