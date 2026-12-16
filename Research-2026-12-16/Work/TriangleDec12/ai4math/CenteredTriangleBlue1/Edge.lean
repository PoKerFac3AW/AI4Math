import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset ArithmeticFunction
noncomputable section
namespace BlueSaw
def edge (N : ℕ) (z : ℕ → ℂ) :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a+b=N then z a*z b else 0
theorem edge_bound {N : ℕ} (hN : 2 ≤ N) (z : ℕ → ℂ)
    (hz : ∀ a ∈ Icc 1 N, ‖z a‖ ≤ vonMangoldt a + 1) :
    ‖edge N z‖ ≤ (Real.log 4 + 5) * N * (Real.log N + 1) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog := Real.log_nonneg hn
  have hs : ∑ a ∈ Icc 1 N, vonMangoldt a ≤ (Real.log 4 + 4) * (N:ℝ) := by
    have hh := Chebyshev.psi_le_const_mul_self (show (0:ℝ) ≤ N by positivity)
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at hh
    exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
      (fun _ _ _ => vonMangoldt_nonneg)).trans hh
  unfold edge
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (vonMangoldt a + 1) * (Real.log N + 1) := by
      refine sum_le_sum fun a ha => ?_
      by_cases h : N-a = 0
      · rw [sum_eq_zero (by intro b hb; have := (mem_Icc.mp hb).1; rw [ite_eq_right (by omega)]), norm_zero]; positivity
      rw [sum_eq_single_of_mem (N-a) (mem_Icc.mpr (by omega))]
      · split
        · rename_i he
          rw [norm_mul]
          have hb : N-a ∈ Icc 1 N := mem_Icc.mpr (by omega)
          refine mul_le_mul (hz a ha) ((hz _ hb).trans (add_le_add ?_ le_rfl)) (norm_nonneg _) (by positivity)
          exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast Nat.sub_le N a))
        · rw [norm_zero]; positivity
      · intro b hb ne; rw [ite_eq_right (by omega)]

    _ ≤ _ := by
      rw [←sum_mul, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
theorem edge_vonMangoldt {N : ℕ} (hN : 2 ≤ N) :
    ‖edge N (fun a => ((vonMangoldt a - 1 : ℝ) : ℂ))‖ ≤
      (Real.log 4 + 5) * N * (Real.log N + 1) := by
  apply edge_bound hN
  intro a _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [vonMangoldt_nonneg (n := a)]
#print axioms edge_vonMangoldt
end BlueSaw
end
