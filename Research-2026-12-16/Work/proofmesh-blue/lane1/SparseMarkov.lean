import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem blue856_sparse_markov : ∀ (N : ℕ) (s : Finset ℕ), 4 ≤ N → (∀ n ∈ s, 0 < n) →
  (∑ n ∈ s, Real.log (n:ℝ)*(n:ℝ)⁻¹) ≤
    (∑ n ∈ s, (n:ℝ)⁻¹)*(2*Real.log (N:ℝ)) →
  (∑ n ∈ s, (n:ℝ)⁻¹) ≤ 2*(1+4*Real.log (N:ℝ)) := by
  intro N s hN hs havg
  have hn : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hl := Real.log_pos hn
  let t := s.filter (fun n => n ≤ N^4)
  have ht : (∑ n ∈ t, (n:ℝ)⁻¹) ≤ 1 + 4*Real.log (N:ℝ) := by
    have h := harmonic_le_one_add_log (N^4)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_pow,
      Real.log_pow] at h
    norm_num at h
    refine le_trans ?_ h
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro n hmem
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hmem
    exact Finset.mem_Icc.mpr ⟨hs n h₁, h₂⟩
  have he : (4*Real.log (N:ℝ))*(∑ n ∈ s, (n:ℝ)⁻¹) ≤
      (4*Real.log (N:ℝ))*(∑ n ∈ t, (n:ℝ)⁻¹) + ∑ n ∈ s, Real.log (n:ℝ)*(n:ℝ)⁻¹ := by
    unfold t
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn' => ?_
    split
    next h =>
      have h₀ := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hs n hn')
      exact le_add_of_nonneg_right (by positivity)
    next h =>
      rw [mul_zero, zero_add]
      have ha : (N:ℝ)^4 ≤ n := by exact_mod_cast le_of_not_ge h
      have hb := Real.log_le_log (by positivity : (0:ℝ)<(N:ℝ)^4) ha
      rw [Real.log_pow] at hb
      norm_num at hb
      exact mul_le_mul_of_nonneg_right hb (by positivity)
  apply le_of_mul_le_mul_left _ hl
  linarith only [he,havg,mul_le_mul_of_nonneg_left ht hl.le]
#print axioms blue856_sparse_markov
