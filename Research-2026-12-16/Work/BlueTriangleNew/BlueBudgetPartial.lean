import BlueBudgetGrowth

open BlueAdjacentDefect BlueAdjacentWindows BlueLittlewoodWindows Filter Finset
namespace BlueActualZeroBudget
noncomputable section
set_option maxHeartbeats 800000

theorem rh_strip (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  intro s h0 h1 hz
  refine hRH s hz ?_ ?_
  · rintro ⟨n,hn⟩
    rw [hn] at h0
    rw [show (2:ℂ) = 1+1 by norm_num] at h0
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.natCast_re,
      Complex.one_re, Complex.neg_im, Complex.add_im, Complex.one_im, add_zero, neg_zero,
      zero_mul, sub_zero] at h0
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · intro he
    rw [he, Complex.one_re] at h1
    exact lt_irrefl _ h1

/-- From t=1 through J as in the proposed budget. No exceptional subsequence. -/
def partialBudget (J : ℕ) : ℝ := ∑ t ∈ Icc 1 J, budget t

theorem budget_zero : budget 0 = 0 := by simp [budget, scale]

theorem partial_eq (J : ℕ) : partialBudget J = ∑ t ∈ range (J+1), budget t := by
  unfold partialBudget
  have hset : Icc 1 J = (range (J+1)).erase 0 := by
    ext t
    simp only [mem_Icc, mem_erase, mem_range]
    omega
  rw [hset]
  have h := sum_erase_add (range (J+1)) budget (show 0 ∈ range (J+1) by simp)
  rwa [budget_zero, add_zero] at h

theorem partial_linear_of_error
    (herr : ∃ A T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |count T - main T| ≤ A * (Real.log T / Real.log (Real.log T))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ J : ℕ in atTop, c * J ≤ partialBudget J := by
  obtain ⟨b, hb, n₀, hn⟩ := budget_linear_of_error herr
  refine ⟨b/4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*n₀+4)] with J hJ
  rw [partial_eq]
  let n := (J-n₀)/2
  have hn1 : n₀+2*n ≤ J+1 := by unfold n; omega
  have hn2 : J ≤ 4*n := by unfold n; omega
  have hn3 : (J:ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast hn2
  refine le_trans ?_ ((hn n).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hn1) (fun i _ _ => budget_nonneg i)))
  linarith [mul_le_mul_of_nonneg_left hn3 hb.le]

theorem partial_tendsto_of_error
    (herr : ∃ A T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |count T - main T| ≤ A * (Real.log T / Real.log (Real.log T))) :
    Tendsto partialBudget atTop atTop := by
  have h := (budget_tendsto_of_error herr).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, ← partial_eq] using h

theorem partial_unbounded_of_error
    (herr : ∃ A T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |count T - main T| ≤ A * (Real.log T / Real.log (Real.log T))) :
    ¬ ∃ C : ℝ, ∀ J : ℕ, partialBudget J ≤ C := by
  rintro ⟨C,hC⟩
  obtain ⟨J, hJ⟩ := ((partial_tendsto_of_error herr).eventually
    (eventually_gt_atTop C)).exists
  exact not_lt.mpr (hC J) hJ

#print axioms rh_strip
#print axioms partial_linear_of_error
#print axioms partial_tendsto_of_error
#print axioms partial_unbounded_of_error
end
end BlueActualZeroBudget

