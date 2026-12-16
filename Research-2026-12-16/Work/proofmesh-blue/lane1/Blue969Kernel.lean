import Mathlib
theorem blue969_kernel_curvature : (let sig (t : ℕ) : ℝ := if t % 8 = 1 ∨ t % 8 = 3 then 1 else if t % 8 = 4 ∨ t % 8 = 6 then -1 else 0
let D (f : ℕ → ℝ) (j : ℕ) := f j - 2 * f (j+1) + f (j+2)
let B (f : ℕ → ℝ) (k : ℕ) := D f (8*k) + D f (8*k+1) + 2 * D f (8*k+2) + D f (8*k+3) + D f (8*k+4)
∀ (f : ℕ → ℝ) (J : ℕ), (∀ j, J ≤ j → f j = 0) →
  (∑ j ∈ Finset.range J, (sig (j+1) - sig j) * f j) = ∑ k ∈ Finset.range J, B f k) := by
  have blocks (f : ℕ → ℝ) (J : ℕ) (hz : ∀ j, J ≤ j → f j = 0) :
      ∑ j ∈ Finset.range J, f j = ∑ k ∈ Finset.range J, (f (8*k) + f (8*k+1) + f (8*k+2) + f (8*k+3) + f (8*k+4) + f (8*k+5) + f (8*k+6) + f (8*k+7)) := by
    trans ∑ j ∈ Finset.range (8*J), f j
    · refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j _ hj
      exact hz j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))
    · clear hz
      induction J with
      | zero => simp
      | succ J ih =>
        rw [Finset.sum_range_succ _ J, Nat.mul_succ]
        rw [Finset.sum_range_succ _ (8*J+7), Finset.sum_range_succ _ (8*J+6),
            Finset.sum_range_succ _ (8*J+5), Finset.sum_range_succ _ (8*J+4),
            Finset.sum_range_succ _ (8*J+3), Finset.sum_range_succ _ (8*J+2),
            Finset.sum_range_succ _ (8*J+1), Finset.sum_range_succ _ (8*J), ih]
        simp only [add_assoc]
  intro sig D B f J hz
  rw [blocks (fun j => (sig (j+1) - sig j) * f j) J (by intro j hj; rw [hz j hj, mul_zero])]
  refine Finset.sum_congr rfl ?_
  intro k _
  have h0 : 8*k % 8 = 0 := by omega
  have h1 : (8*k+1) % 8 = 1 := by omega
  have h2 : (8*k+2) % 8 = 2 := by omega
  have h3 : (8*k+3) % 8 = 3 := by omega
  have h4 : (8*k+4) % 8 = 4 := by omega
  have h5 : (8*k+5) % 8 = 5 := by omega
  have h6 : (8*k+6) % 8 = 6 := by omega
  have h7 : (8*k+7) % 8 = 7 := by omega
  have h8 : (8*k+8) % 8 = 0 := by omega
  norm_num [B, D, sig, Nat.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  ring
