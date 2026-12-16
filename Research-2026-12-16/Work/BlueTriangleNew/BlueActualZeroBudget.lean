import BlueAdjacentWindows
import BlueLittlewoodWindows
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.Analytic.Order

open BlueAdjacentDefect BlueAdjacentWindows BlueLittlewoodWindows Filter
namespace BlueActualZeroBudget
noncomputable section
set_option maxHeartbeats 800000

def strip (T : ℝ) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0}

theorem strip_finite (T : ℝ) : (strip T).Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite).subset ?_
  rintro ρ ⟨h0,h1,h2,h3,h4⟩
  refine ⟨?_, h4⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im ρ).trans ?_
  rw [abs_of_pos h0, abs_of_pos h2]
  exact add_le_add h1.le (h3.trans (le_abs_self T))

def zeros (T : ℝ) : Finset ℂ := (strip_finite T).toFinset

theorem mem_zeros {T : ℝ} {ρ : ℂ} :
    ρ ∈ zeros T ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0 :=
  (strip_finite T).mem_toFinset

def mult (ρ : ℂ) : ℝ := ((analyticOrderAt riemannZeta ρ).toNat : ℝ)

def count (T : ℝ) : ℝ := ∑' ρ : strip T, mult ρ.val

theorem count_eq (T : ℝ) : count T = cumulative zeros mult T := by
  classical
  unfold count cumulative
  rw [tsum_subtype (strip T) mult, tsum_eq_sum (s := zeros T)]
  · exact Finset.sum_congr rfl fun ρ h => Set.indicator_of_mem (show ρ ∈ strip T from
      (strip_finite T).mem_toFinset.mp h) mult
  · exact fun ρ h => Set.indicator_of_notMem
      (fun h' => h ((strip_finite T).mem_toFinset.mpr h')) mult

theorem not_summable_of_error
    (herr : ∃ A T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |count T - main T| ≤ A * (Real.log T / Real.log (Real.log T))) :
    ¬ Summable (fun t : ℕ => D (zeros ((2:ℝ)^t)) Complex.im mult t / scale t) := by
  refine BlueAdjacentWindows.not_summable zeros Complex.im mult ?_ ?_ ?_ ?_ ?_
  · intro u v huv ρ hρ
    obtain ⟨h0,h1,h2,h3,h4⟩ := mem_zeros.mp hρ
    exact mem_zeros.mpr ⟨h0,h1,h2,h3.trans huv,h4⟩
  · intro u ρ hρ
    exact (mem_zeros.mp hρ).2.2.2.1
  · intro u v ρ hρ h
    obtain ⟨h0,h1,h2,_,h4⟩ := mem_zeros.mp hρ
    exact mem_zeros.mpr ⟨h0,h1,h2,h,h4⟩
  · intro i
    unfold mult
    positivity
  · simpa only [count_eq] using windows count herr

#print axioms strip_finite
#print axioms count_eq
#print axioms not_summable_of_error
end
end BlueActualZeroBudget

