  have asym : ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      ((⌊Real.log (n:ℝ) / Real.log 2⌋₊ : ℝ) * (8 / (n:ℝ)^(1/4:ℝ))) * (9 * (n:ℝ) * Real.log (n:ℝ)) ≤ (1 / 256 : ℝ) * (n:ℝ) := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlim := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/4 by norm_num)).bound
      (show (0:ℝ) < Real.log 2 / 18432 by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlim)
    refine ⟨max 3 N, le_max_left _ _, ?_⟩
    intro n hn
    have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnlog := Real.log_natCast_nonneg n
    have hsmall : Real.log (n:ℝ) ^ 2 ≤ Real.log 2 / 18432 * (n:ℝ) ^ (1/4:ℝ) := by
      have h := hN n ((le_max_right _ _).trans hn)
      rw [Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hpos.le _)] at h
      exact h
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.floor_le (show 0 ≤ Real.log (n:ℝ) / Real.log 2 by positivity))
      (show 0 ≤ 8 / (n:ℝ)^(1/4:ℝ) by positivity))
      (show 0 ≤ 9 * (n:ℝ) * Real.log (n:ℝ) by positivity)) ?_
    have hh : 0 < (n:ℝ)^(1/4:ℝ) := by positivity
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (mul_pos h2 hh)]
    linarith only [mul_le_mul_of_nonneg_left hsmall hpos.le]