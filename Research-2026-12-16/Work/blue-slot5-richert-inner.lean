  have inner : ∀ n q : ℕ, 3 ≤ n → 0 < q →
      (∑ p ∈ Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), ArithmeticFunction.vonMangoldt p) -
      (∑ p ∈ (Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) ≤
      (3 * Real.log (n : ℝ) / Real.log 2) * (3 * Real.log (n : ℝ)) := by
    intro n q hn hq
    classical
    let I := Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)
    let U := I.filter (fun p => ¬Nat.Prime p)
    let S := U.filter (fun p => ArithmeticFunction.vonMangoldt p ≠ 0)
    let L := 3 * Real.log (n : ℝ)
    have hL : 0 ≤ L := mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have mem : ∀ p ∈ S, n^2/q < p ∧ p ≤ (n^2+2*n)/q := by
      intro p hp
      exact Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hsize : ∀ p ∈ S, p ≤ n^3 := by
      intro p hp
      refine (mem p hp).2.trans ((Nat.div_le_self _ _).trans ?_)
      nlinarith [Nat.mul_le_mul_right (n^2) hn, Nat.mul_le_mul_right n hn]
    have hex : ∀ p : ℕ, ∃ a k : ℕ, p ∈ S → 2 ≤ a ∧ 2 ≤ k ∧ a^k = p := by
      intro p
      by_cases hp : p ∈ S
      · obtain ⟨a,k,ha,hk,he⟩ := (isPrimePow_nat_iff p).mp
          (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (Finset.mem_filter.mp hp).2)
        refine ⟨a,k,fun _ => ⟨ha.two_le, ?_, he⟩⟩
        by_contra! hk'
        have hk1 : k = 1 := by omega
        rw [hk1,pow_one] at he
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 (he ▸ ha)
      · exact ⟨0,0,fun h => (hp h).elim⟩
    choose a k hak using hex
    have maps : Set.MapsTo k (↑S : Set ℕ) ↑(Finset.Icc 1 ⌊L / Real.log 2⌋₊) := by
      intro p hp
      obtain ⟨ha,hk,he⟩ := hak p hp
      refine Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ((le_div_iff₀ h2).mpr ?_)⟩
      have hh : (2:ℕ)^(k p) ≤ n^3 := (Nat.pow_le_pow_left ha _).trans (he.symm ▸ hsize p hp)
      have hl := Real.log_le_log (x := (2:ℝ)^(k p)) (y := (n:ℝ)^3) (by positivity) (by exact_mod_cast hh)
      rw [Real.log_pow, Real.log_pow] at hl
      simpa [L] using hl
    have inj : Set.InjOn k (↑S : Set ℕ) := by
      intro p hp r hr hkr
      obtain ⟨_,hk,he⟩ := hak p hp
      obtain ⟨_,_,he'⟩ := hak r hr
      rw [← hkr] at he'
      rcases lt_trichotomy (a p) (a r) with h|h|h
      · have H := hA n q (k p) (a p) (a r) hq hk h (he.symm ▸ (mem p hp).1)
        rw [he'] at H
        exact (not_lt_of_ge (mem r hr).2 H).elim
      · exact he.symm.trans ((congrArg (fun t => t ^ k p) h).trans he')
      · have H := hA n q (k p) (a r) (a p) hq hk h (he'.symm ▸ (mem r hr).1)
        rw [he] at H
        exact (not_lt_of_ge (mem p hp).2 H).elim
    have hc : (S.card : ℝ) ≤ L / Real.log 2 := by
      have hc' := Finset.card_le_card_of_injOn k maps inj
      rw [Nat.card_Icc] at hc'
      simp only [Nat.add_sub_cancel] at hc'
      exact (Nat.cast_le.mpr hc').trans (Nat.floor_le (div_nonneg hL h2.le))
    have hsum : (∑ p ∈ S, ArithmeticFunction.vonMangoldt p) =
        ∑ p ∈ U, ArithmeticFunction.vonMangoldt p := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro p hp hps
      by_contra h
      exact hps (Finset.mem_filter.mpr ⟨hp,h⟩)
    rw [← Finset.sum_filter_add_sum_filter_not I Nat.Prime ArithmeticFunction.vonMangoldt,
        add_sub_cancel_left, ← hsum]
    refine (Finset.sum_le_card_nsmul S _ L ?_).trans ?_
    · intro p hp
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      have hpos : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (mem p hp).1
      have hl := Real.log_le_log (x := (p:ℝ)) (y := (n:ℝ)^3) (by positivity) (by exact_mod_cast hsize p hp)
      rw [Real.log_pow] at hl
      simpa [L] using hl
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hL