import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem bluePrimeIncidence (m : ℕ) (hm : 0 < m) (Q : Finset ℕ) (hp : ∀ q ∈ Q, Nat.Prime q) :
    (∑ q ∈ Q, if q ∣ m then Real.log (q:ℝ) else 0) ≤ Real.log (m:ℝ) := by
  rw [← Finset.sum_filter]
  have hsub : Q.filter (fun q => q ∣ m) ⊆ m.divisors := by
    intro q hq
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2,hm.ne'⟩
  rw [← ArithmeticFunction.vonMangoldt_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
    (f := ArithmeticFunction.vonMangoldt) hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
  intro q hq
  exact (ArithmeticFunction.vonMangoldt_apply_prime (hp q (Finset.mem_filter.mp hq).1)).symm

theorem blueLogDiff (n : ℕ) (hn : 0 < n) :
    Real.log (Real.sqrt ((n^2+2*n:ℕ):ℝ)) - Real.log (n:ℝ) ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hm : 0 < Real.sqrt ((n^2+2*n:ℕ):ℝ) := by positivity
  have hs : Real.sqrt ((n^2+2*n:ℕ):ℝ) ≤ (n:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    push_cast
    nlinarith
  rw [← Real.log_div hm.ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hm hp)).trans ?_
  rw [sub_le_iff_le_add]
  field_simp
  linarith
#print axioms bluePrimeIncidence
#print axioms blueLogDiff