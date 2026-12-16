import BlueActualZeroBudget

open BlueAdjacentDefect BlueAdjacentWindows BlueLittlewoodWindows Filter Finset
namespace BlueActualZeroBudget
noncomputable section
set_option maxHeartbeats 800000

/-- The real zero-pair budget, with both endpoints and multiplicities fixed. -/
def budget (t : ℕ) : ℝ := D (zeros ((2:ℝ)^t)) Complex.im mult t / scale t

theorem budget_nonneg (t : ℕ) : 0 ≤ budget t :=
  div_nonneg (D_nonneg Complex.im mult _ (by intro i; unfold mult; positivity) _)
    (by unfold scale; positivity)

theorem budget_tendsto_of_error
    (herr : ∃ A T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |count T - main T| ≤ A * (Real.log T / Real.log (Real.log T))) :
    Tendsto (fun n : ℕ => ∑ t ∈ range n, budget t) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg budget_nonneg).mp
    (not_summable_of_error herr)

theorem budget_adjacent_of_error
    (herr : ∃ A T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |count T - main T| ≤ A * (Real.log T / Real.log (Real.log T))) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t : ℕ in atTop, b ≤ budget t + budget (t+1) := by
  have hs : ∀ u v : ℝ, u ≤ v → zeros u ⊆ zeros v := by
    intro u v huv ρ hρ
    obtain ⟨h0,h1,h2,h3,h4⟩ := mem_zeros.mp hρ
    exact mem_zeros.mpr ⟨h0,h1,h2,h3.trans huv,h4⟩
  have hx : ∀ u : ℝ, ∀ i ∈ zeros u, i.im ≤ u := fun _ _ h => (mem_zeros.mp h).2.2.2.1
  have hmem : ∀ u v : ℝ, ∀ i ∈ zeros v, i.im ≤ u → i ∈ zeros u := by
    intro u v ρ hρ h
    obtain ⟨h0,h1,h2,_,h4⟩ := mem_zeros.mp hρ
    exact mem_zeros.mpr ⟨h0,h1,h2,h,h4⟩
  have hm : ∀ i, 0 ≤ mult i := by intro i; unfold mult; positivity
  obtain ⟨c,hc,hw⟩ := windows count herr
  simp only [count_eq] at hw
  have hk := kappa_pos
  refine ⟨kappa * c^2 / 8, by positivity, ?_⟩
  filter_upwards [hw, eventually_ge_atTop 1] with t ht ht1
  have hlow := pair_mass zeros Complex.im mult hs hx hmem hm ((2:ℝ)^t) (c*(t:ℝ))
    (by positivity) ht.2
  have hmass : c^2 * scale t ≤ gapMass (zeros ((2:ℝ)^t)) Complex.im mult := by
    refine le_trans ?_ hlow
    calc
      _ = c * (2:ℝ)^t * (t:ℝ) * (c * (t:ℝ)) := by unfold scale; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht.1 (by positivity)
  have hadj := adjacent_mass Complex.im mult
    (hs ((2:ℝ)^t) ((2:ℝ)^(t+1)) (by rw [pow_succ]; linarith [show 0 < (2:ℝ)^t by positivity]))
    hm t
  have hsum := (mul_le_mul_of_nonneg_left hmass hk.le).trans hadj
  have hmul (j : ℕ) (hj : 0 < j) :
      budget j * scale j = D (zeros ((2:ℝ)^j)) Complex.im mult j := by
    unfold budget
    exact div_mul_cancel₀ _ (by unfold scale; positivity)
  rw [← hmul t ht1, ← hmul (t+1) (by omega)] at hsum
  apply le_of_mul_le_mul_right _ (show 0 < scale t by have ht0 : 0 < t := ht1; unfold scale; positivity)
  linarith only [hsum, mul_nonneg (budget_nonneg t) (show 0 ≤ scale t by unfold scale; positivity),
      mul_le_mul_of_nonneg_left (scale_step t ht1) (budget_nonneg (t+1))]

theorem budget_linear_of_error
    (herr : ∃ A T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |count T - main T| ≤ A * (Real.log T / Real.log (Real.log T))) :
    ∃ b : ℝ, 0 < b ∧ ∃ n₀ : ℕ, ∀ n : ℕ,
      b * n ≤ ∑ t ∈ range (n₀+2*n), budget t := by
  obtain ⟨b,hb,h⟩ := budget_adjacent_of_error herr
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp h
  refine ⟨b,hb,n₀,?_⟩
  intro n
  induction n with
  | zero =>
      simp only [Nat.cast_zero, mul_zero]
      exact sum_nonneg fun t _ => budget_nonneg t
  | succ n ih =>
      rw [show n₀+2*(n+1) = (n₀+2*n)+1+1 by omega, sum_range_succ, sum_range_succ,
          Nat.cast_succ]
      linarith [hn₀ (n₀+2*n) (by omega)]

#print axioms budget_adjacent_of_error
#print axioms budget_linear_of_error
#print axioms budget_tendsto_of_error
end
end BlueActualZeroBudget

