  have asym : ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      ((⌊3 * (n:ℝ) ^ (3/4:ℝ)⌋₊ * ⌊3 * Real.log (n:ℝ) / Real.log 2⌋₊ * 2 : ℕ) : ℝ) *
      (3 * Real.log (n:ℝ)) ≤ (1 / 128 : ℝ) * (n:ℝ) := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlim := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/4 by norm_num)).bound
      (show (0:ℝ) < Real.log 2 / 6912 by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlim)
    refine ⟨max 3 N, le_max_left _ _, ?_⟩
    intro n hn
    have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnlog := Real.log_natCast_nonneg n
    have hsmall : Real.log (n:ℝ) ^ 2 ≤ Real.log 2 / 6912 * (n:ℝ) ^ (1/4:ℝ) := by
      have h := hN n ((le_max_right _ _).trans hn)
      rw [Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hpos.le _)] at h
      exact h
    have hpow : (n:ℝ) ^ (3/4:ℝ) * (n:ℝ) ^ (1/4:ℝ) = n := by
      rw [← Real.rpow_add hpos, show (3/4:ℝ)+1/4 = 1 by norm_num, Real.rpow_one]
    have haux := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hpos.le (3/4:ℝ))
    rw [mul_left_comm _ (Real.log 2 / 6912), hpow] at haux
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
       (mul_le_mul (Nat.floor_le (show 0 ≤ 3 * (n:ℝ) ^ (3/4:ℝ) by positivity))
         (Nat.floor_le (show 0 ≤ 3 * Real.log (n:ℝ) / Real.log 2 by positivity))
         (Nat.cast_nonneg _) (by positivity)) (by norm_num)) (by positivity)) ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h2]
    linarith only [haux]