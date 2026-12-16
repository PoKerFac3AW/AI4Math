import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
theorem blue856_inv : ∀ N : ℕ, (∑ a ∈ Finset.Icc 1 N, ((a:ℝ)^2)⁻¹) ≤ 2 := by
  intro N
  have H : ∀ n : ℕ, (∑ a ∈ Finset.Icc 1 n, ((a:ℝ)^2)⁻¹) ≤ 2 - (n:ℝ)⁻¹ := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have he : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [he, Finset.sum_insert (by simp)]
      by_cases h : n = 0
      · subst n
        norm_num
      have hp : (0:ℝ) < (n:ℝ) := by positivity
      have hh : (((n:ℝ)+1)^2)⁻¹ ≤ (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ := by
        field_simp
        nlinarith
      push_cast
      linarith
  exact (H N).trans (sub_le_self _ (by positivity))
#print axioms blue856_inv