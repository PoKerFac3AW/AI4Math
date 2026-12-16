import BlueRHDyadicTrim
open MeasureTheory Real Set Finset
namespace BlueRHMicro
noncomputable section
set_option maxHeartbeats 800000

def roof (y : ℝ) := max 0 (1-|y|)
def wave (ω y : ℝ) := roof y * Real.sin (y*ω)

lemma wave_cont (ω : ℝ) : Continuous (wave ω) := by unfold wave roof; fun_prop

lemma wave_off (ω y : ℝ) (hy : 1 ≤ |y|) : wave ω y = 0 := by
  rw [wave,roof,max_eq_left (sub_nonpos.mpr hy),zero_mul]

lemma wave_int (ω : ℝ) : Integrable (wave ω) := by
  apply (wave_cont ω).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro y hy
  apply abs_le.mp
  exact le_of_not_ge fun hh => hy (wave_off ω y hh)

lemma wave_zero (ω : ℝ) : (∫ y : ℝ, wave ω y) = 0 := by
  have H : ∀ y ∉ Set.Ioc (-1:ℝ) 1, wave ω y = 0 := by
    intro y hy
    apply wave_off
    exact le_of_not_gt fun hh => hy ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2.le⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero H,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have hi := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 1) (wave ω)
  have hf : (fun x => wave ω (-x)) = fun x => -wave ω x := by
    ext x
    simp [wave,roof]
  rw [hf, intervalIntegral.integral_neg,neg_neg] at hi
  linarith

lemma wave_one (d h ω : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1) (hw : 0 < ω) (he : h*ω = π) :
    |(∫ y : ℝ, (Set.Ioc d (d+h)).indicator (wave ω) y) -
        (2/ω)*tent ω d| ≤ h^2 * cap 0 2 d := by
  have hd : d ≤ d+h := by linarith
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hd]
  by_cases hc : |d| ≤ 2
  · have hc' : cap 0 2 d = 1 := by simp [cap,hc]
    have hi : (∫ y in d..d+h, roof d * Real.sin (y*ω)) = (2/ω)*tent ω d := by
      rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_right Real.sin hw.ne', integral_sin, smul_eq_mul,
          add_mul, he, Real.cos_add_pi]
      unfold tent roof; ring
    rw [hc',mul_one,← hi,← intervalIntegral.integral_sub ((wave_cont ω).intervalIntegrable _ _)
      ((show Continuous (fun y => roof d * Real.sin (y*ω)) by fun_prop).intervalIntegrable _ _)]
    rw [← Real.norm_eq_abs]
    have H : ∀ y ∈ Set.uIoc d (d+h), ‖wave ω y - roof d * Real.sin (y*ω)‖ ≤ h := by
      intro y hy
      rw [Set.uIoc_of_le hd] at hy
      obtain ⟨hy,hy'⟩ := hy
      rw [wave,← sub_mul, Real.norm_eq_abs,abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · simpa using hh
      · rw [sub_sub_sub_cancel_left]
        exact (abs_abs_sub_abs_le_abs_sub d y).trans (abs_le.mpr ⟨by linarith,by linarith⟩)
    simpa [add_sub_cancel_left,abs_of_nonneg hh,sq] using intervalIntegral.norm_integral_le_of_norm_le_const H
  · have hz : (∫ y in d..d+h, wave ω y) = 0 := by
      apply (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      · simp
      intro y hy
      rw [Set.uIcc_of_le hd] at hy
      apply wave_off
      obtain ⟨h1,h2⟩ := hy
      exact le_of_not_gt fun hy' => hc (abs_le.mpr ⟨by linarith [(abs_lt.mp hy').1],by linarith [(abs_lt.mp hy').2]⟩)
    have ht : tent ω d = 0 := by rw [tent,max_eq_left (by linarith),zero_mul]
    simp [hz,ht,cap,hc]

#print axioms wave_one
end
end BlueRHMicro

