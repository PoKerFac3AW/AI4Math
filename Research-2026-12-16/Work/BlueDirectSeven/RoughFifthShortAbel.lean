import RoughFifthShortWeights

open Finset

namespace RoughFifthSwitch

/-- Discrete summation by parts on a common interval of prefix sums. -/
theorem central_prefix_parts (L U : ℕ) (hLU : L < U) (g E : ℕ → ℝ) :
    (∑ p ∈ Ioc L U, g p * (E p-E (p-1))) =
      g U * E U - g (L+1) * E L +
        ∑ p ∈ Ico (L+1) U, (g p-g (p+1))*E p := by
  have h : L+1 ≤ U := hLU
  induction U, h using Nat.le_induction with
  | base =>
      simp
      ring
  | succ U h ih =>
      rw [sum_Ioc_succ_top (show L ≤ U by omega), sum_Ico_succ_top h, ih (by omega)]
      simp only [Nat.succ_sub_one]
      ring

/-- Sum the weighted errors with one bound on the sum of the unweighted
prefix errors at each point, without taking a maximum per progression. -/
theorem sum_abs_weighted_prefix_errors {ι : Type*} (S : Finset ι) (L U : ℕ) (hLU : L < U)
    (G E : ι → ℕ → ℝ) (A V B : ℝ) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hG : ∀ s ∈ S, ∀ p ∈ Ioc L U, 0 ≤ G s p ∧ G s p ≤ A)
    (hDiff : ∀ s ∈ S, ∀ p ∈ Ico (L+1) U,
      0 ≤ G s p-G s (p+1) ∧ G s p-G s (p+1) ≤ V)
    (hE : ∀ p ∈ Icc L U, (∑ s ∈ S, |E s p|) ≤ B) :
    (∑ s ∈ S, |∑ p ∈ Ioc L U, G s p * (E s p-E s (p-1))|) ≤
      (2*A + V*(U-(L+1) : ℕ)) * B := by
  have hL1 : L+1 ∈ Ioc L U := mem_Ioc.mpr ⟨by omega, by omega⟩
  have hU : U ∈ Ioc L U := mem_Ioc.mpr ⟨hLU, le_rfl⟩
  have hRow (s : ι) (hs : s ∈ S) :
      |∑ p ∈ Ioc L U, G s p * (E s p-E s (p-1))| ≤
        A*|E s U| + A*|E s L| + ∑ p ∈ Ico (L+1) U, V*|E s p| := by
    rw [central_prefix_parts L U hLU (G s) (E s)]
    calc
      _ ≤ |G s U*E s U-G s (L+1)*E s L| +
          |∑ p ∈ Ico (L+1) U, (G s p-G s (p+1))*E s p| := abs_add_le _ _
      _ ≤ (|G s U*E s U|+|G s (L+1)*E s L|) +
          ∑ p ∈ Ico (L+1) U, |(G s p-G s (p+1))*E s p| :=
        add_le_add (abs_sub _ _) (abs_sum_le_sum_abs _ _)
      _ ≤ _ := by
        apply add_le_add
        · apply add_le_add
          · rw [abs_mul, abs_of_nonneg (hG s hs U hU).1]
            exact mul_le_mul_of_nonneg_right (hG s hs U hU).2 (abs_nonneg _)
          · rw [abs_mul, abs_of_nonneg (hG s hs (L+1) hL1).1]
            exact mul_le_mul_of_nonneg_right (hG s hs (L+1) hL1).2 (abs_nonneg _)
        · apply sum_le_sum
          intro p hp
          rw [abs_mul, abs_of_nonneg (hDiff s hs p hp).1]
          exact mul_le_mul_of_nonneg_right (hDiff s hs p hp).2 (abs_nonneg _)
  calc
    _ ≤ ∑ s ∈ S, (A*|E s U| + A*|E s L| + ∑ p ∈ Ico (L+1) U, V*|E s p|) :=
      sum_le_sum hRow
    _ = A*(∑ s ∈ S, |E s U|) + A*(∑ s ∈ S, |E s L|) +
        ∑ p ∈ Ico (L+1) U, V*(∑ s ∈ S, |E s p|) := by
      simp only [sum_add_distrib, mul_sum]
      rw [sum_comm (s := S) (t := Ico (L+1) U)]
    _ ≤ A*B + A*B + ∑ _ ∈ Ico (L+1) U, V*B := by
      apply add_le_add
      · exact add_le_add
          (mul_le_mul_of_nonneg_left (hE U (mem_Icc.mpr ⟨hLU.le, le_rfl⟩)) hA)
          (mul_le_mul_of_nonneg_left (hE L (mem_Icc.mpr ⟨le_rfl, hLU.le⟩)) hA)
      · apply sum_le_sum
        intro p hp
        obtain ⟨hl, hu⟩ := mem_Ico.mp hp
        exact mul_le_mul_of_nonneg_left (hE p (mem_Icc.mpr ⟨by omega, hu.le⟩)) hV
    _ = _ := by simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring

#print axioms central_prefix_parts
#print axioms sum_abs_weighted_prefix_errors

end RoughFifthSwitch
