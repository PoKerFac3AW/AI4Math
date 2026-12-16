import BlueRHWave
open MeasureTheory Real Finset
namespace BlueRHMicro
noncomputable section
set_option maxHeartbeats 800000

/-- Number of ordered differences d with y-h ≤ d < y. -/
def sliding (s : Finset ℕ) (x : ℕ → ℝ) (h y : ℝ) : ℝ :=
  ∑ i ∈ s, ∑ k ∈ s, (Set.Ioc (x i-x k) (x i-x k+h)).indicator (fun _ => (1:ℝ)) y

def err (s : Finset ℕ) (x : ℕ → ℝ) (h c : ℝ) :=
  ∫ y : ℝ, |(sliding s x h y-c) * roof y|

lemma sliding_mul (s : Finset ℕ) (x : ℕ → ℝ) (h : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    sliding s x h y * f y =
      ∑ i ∈ s, ∑ k ∈ s, (Set.Ioc (x i-x k) (x i-x k+h)).indicator f y := by
  simp only [sliding,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  by_cases hy : y ∈ Set.Ioc (x i-x k) (x i-x k+h) <;> simp [hy]

lemma sliding_int (s : Finset ℕ) (x : ℕ → ℝ) (h c : ℝ) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun y => (sliding s x h y-c) * f y) := by
  simp only [sub_mul,sliding_mul]
  exact (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    hf.indicator measurableSet_Ioc).sub (hf.const_mul _)

lemma sliding_wave (s : Finset ℕ) (x : ℕ → ℝ) (h ω c : ℝ) :
    |∑ i ∈ s, ∑ k ∈ s, ∫ y : ℝ, (Set.Ioc (x i-x k) (x i-x k+h)).indicator (wave ω) y|
    ≤ err s x h c := by
  have hr : Integrable roof := by
    apply (show Continuous roof by unfold roof; fun_prop).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    intro y hy
    apply abs_le.mp
    exact le_of_not_ge fun hh => hy (show roof y = 0 by rw [roof,max_eq_left (sub_nonpos.mpr hh)])
  have he : (∫ y : ℝ, (sliding s x h y-c)*wave ω y) =
       ∑ i ∈ s, ∑ k ∈ s, ∫ y : ℝ, (Set.Ioc (x i-x k) (x i-x k+h)).indicator (wave ω) y := by
    simp only [sub_mul,sliding_mul]
    rw [integral_sub (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
      (wave_int ω).indicator measurableSet_Ioc) ((wave_int ω).const_mul c),
      integral_const_mul,wave_zero,mul_zero,sub_zero,
      integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => (wave_int ω).indicator measurableSet_Ioc)]
    apply sum_congr rfl
    intro i hi
    exact integral_finsetSum _ (fun _ _ => (wave_int ω).indicator measurableSet_Ioc)
  rw [← he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (sliding_int s x h c (wave_int ω)).norm (sliding_int s x h c hr).abs
  intro y
  simp only [Real.norm_eq_abs,wave,← mul_assoc,abs_mul]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

theorem half_period (s : Finset ℕ) (x : ℕ → ℝ) (h ω c : ℝ)
    (hh : 0 ≤ h) (hu : h ≤ 1) (hw : 0 < ω) (he : h*ω = π) :
    (2/ω)*|form s x (tent ω)| ≤ err s x h c + h^2 * num s x 0 2 := by
  let L := fun d : ℝ => ∫ y : ℝ, (Set.Ioc d (d+h)).indicator (wave ω) y
  have hm : |form s x L - (2/ω)*form s x (tent ω)| ≤ h^2 * num s x 0 2 := by
    unfold form
    rw [← cap_sum]
    simp only [mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => wave_one _ _ _ hh hu hw he)
  have hL : |form s x L| ≤ err s x h c := sliding_wave s x h ω c
  rw [← abs_of_pos (show 0 < 2/ω by positivity),← abs_mul]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hm).2,(abs_le.mp hL).1],
    by linarith [(abs_le.mp hm).1,(abs_le.mp hL).2]⟩

#print axioms half_period
end
end BlueRHMicro

