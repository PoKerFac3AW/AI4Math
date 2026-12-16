import Mathlib

theorem blue_rh_signed_layers : ∀ (s : Finset ℂ) (w f : ℂ → ℝ) (M C : ℝ), 0 ≤ M → 0 ≤ C →
  (∀ z ∈ s, 0 ≤ w z ∧ w z ≤ M) →
  (∀ t : ℝ, 0 < t → (∑ z ∈ s.filter (fun z => t ≤ w z), f z) ≤ C) →
  (∑ z ∈ s, w z * f z) ≤ M * C := by
  classical
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro w f M C hM hC hw h
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s w hs
      have mind := (hw a ha).1
      have low : w a * (∑ z ∈ s, f z) ≤ w a * C := by
        by_cases he : w a = 0
        · simp [he]
        have eq : s.filter (fun z => w a ≤ w z) = s := Finset.filter_true_of_mem hmin
        have hc := h (w a) (lt_of_le_of_ne mind (Ne.symm he))
        rw [eq] at hc
        exact mul_le_mul_of_nonneg_left hc mind
      have tail := ih (s.erase a) (Finset.erase_ssubset ha) (fun z => w z - w a) f
        (M - w a) C (sub_nonneg.mpr (hw a ha).2) hC (by
          intro z hz
          have hzs := Finset.mem_of_mem_erase hz
          exact ⟨sub_nonneg.mpr (hmin z hzs), by have := (hw z hzs).2; linarith⟩) (by
          intro t ht
          have ee : (s.erase a).filter (fun z => t ≤ w z - w a) =
              s.filter (fun z => t + w a ≤ w z) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_erase, le_sub_iff_add_le]
            constructor
            · rintro ⟨⟨_,hz⟩,hzz⟩
              exact ⟨hz,hzz⟩
            · rintro ⟨hz,hzz⟩
              exact ⟨⟨by rintro rfl; linarith, hz⟩,hzz⟩
          rw [ee]
          exact h (t+w a) (by linarith))
      have ez : ∑ z ∈ s.erase a, (w z - w a) * f z = ∑ z ∈ s, (w z - w a) * f z :=
        by simpa using (Finset.sum_erase_add s (fun z => (w z - w a) * f z) ha)
      rw [ez] at tail
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at tail
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      exact mul_nonneg hM hC
