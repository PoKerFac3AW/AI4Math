import Mathlib

theorem blue878_spaced_harmonic : ∀ (s : Finset ℕ) (p A x : ℕ), 0 < p → 0 < A → A ≤ x →
  (∀ n ∈ s, A ≤ n ∧ n ≤ x ∧ p ∣ n) →
  (∑ n ∈ s, (A:ℝ)/(n:ℝ)) ≤ 1 + (A:ℝ)/p * (Real.log (x:ℝ) - Real.log (A:ℝ)) := by
  classical
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro p A x hp hA hAx hs
    have ha : 0 < (A:ℝ) := by exact_mod_cast hA
    have hpr : 0 < (p:ℝ) := by exact_mod_cast hp
    have hdx := Real.log_le_log ha (show (A:ℝ) ≤ x by exact_mod_cast hAx)
    have hpos := mul_nonneg (div_nonneg ha.le hpr.le) (sub_nonneg.mpr hdx)
    by_cases h : s.Nonempty
    · let b := s.max' h
      have hb : b ∈ s := Finset.max'_mem _ h
      obtain ⟨hab,hbx,hpb⟩ := hs b hb
      have hb0 : 0 < (b:ℝ) := by exact_mod_cast hA.trans_le hab
      rw [← Finset.sum_erase_add _ _ hb]
      by_cases he : (s.erase b).Nonempty
      · let c := (s.erase b).max' he
        have hc : c ∈ s.erase b := Finset.max'_mem _ he
        obtain ⟨hcb,hcs⟩ := Finset.mem_erase.mp hc
        obtain ⟨hac,_,hpc⟩ := hs c hcs
        have hc0 : 0 < (c:ℝ) := by exact_mod_cast hA.trans_le hac
        have hlt : c < b := lt_of_le_of_ne (Finset.le_max' _ _ hcs) hcb
        have hgap : (p:ℝ)+(c:ℝ) ≤ b := by
          have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hpb hpc)
          exact_mod_cast (show p+c ≤ b by omega)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hc0 hb0)
        rw [Real.log_div hc0.ne' hb0.ne'] at hlog
        have hstep : (A:ℝ)/b ≤ (A:ℝ)/p * (Real.log (b:ℝ) - Real.log (c:ℝ)) := by
          have hh : (p:ℝ) ≤ (b:ℝ) * (Real.log (b:ℝ) - Real.log (c:ℝ)) := by
            have hu := mul_le_mul_of_nonneg_right hlog hb0.le
            rw [sub_mul,sub_mul,div_mul_cancel₀ _ hb0.ne'] at hu
            linarith
          field_simp
          linarith [mul_le_mul_of_nonneg_left hh ha.le]
        have hi := ih (s.erase b) (Finset.erase_ssubset hb) p A c hp hA hac (by
          intro i hi
          obtain ⟨hli,_,hdi⟩ := hs i (Finset.mem_of_mem_erase hi)
          exact ⟨hli,Finset.le_max' _ _ hi,hdi⟩)
        have hmono := mul_le_mul_of_nonneg_left (Real.log_le_log hb0 (show (b:ℝ) ≤ x by exact_mod_cast hbx)) (div_nonneg ha.le hpr.le)
        linarith only [hi,hmono,hstep]
      · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty,zero_add]
        exact (div_le_one_of_le₀ (by exact_mod_cast hab) hb0.le).trans (le_add_of_nonneg_right hpos)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
      positivity
