import BlueSpectralLocal
open MeasureTheory BlueStopKernel BlueTranslateL2 BlueSpectralLocal
namespace BlueLocalEnergy
noncomputable section
set_option maxHeartbeats 1100000

theorem local_energy (F G : ℝ → ℂ) (h : ∀ y, HasDerivAt F (G y) y)
    (hg : Continuous G) (M T a b : ℝ) (hm : ∀ x, ‖F x‖ ≤ M) (hab : a ≤ b)
    (hz : ∀ y, (∫ v : ℝ, F (y-v/T)*K v) = 0) :
    energy F a b ≤ L * (R * ((energy G (a-1) (b+1) + (b-a)*(2*M)^2)/T^2)) := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr (fun y => (h y).continuousAt)
  let μ := volume.restrict (Set.Icc a b)
  let D (y v : ℝ) := ‖K v‖*‖diff F T y v‖^2
  have hki : Integrable K := K.integrable
  have hi : Integrable (Function.uncurry D) (μ.prod volume) := by
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    apply ((hki.norm.comp_snd μ).mul_const ((2*M)^2)).mono'
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry D diff
      fun_prop
    · apply Filter.Eventually.of_forall
      intro z
      change ‖‖K z.2‖*‖diff F T z.1 z.2‖^2‖ ≤ ‖K z.2‖ * (2*M)^2
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (db F M T z.1 z.2 hm) 2)
        (norm_nonneg _)
  have hi' : Integrable (fun y => ‖F y‖^2) μ := (hf.norm.pow 2).integrableOn_Icc
  refine (integral_mono hi' (hi.integral_prod_left.const_mul L)
    (fun y => point F hf M T y hm (hz y))).trans ?_
  rw [integral_const_mul]
  change L * (∫ y, ∫ v, D y v ∂volume ∂μ) ≤ _
  rw [integral_integral_swap hi]
  apply mul_le_mul_of_nonneg_left _ Lnn
  let C := energy G (a-1) (b+1) + (b-a)*(2*M)^2
  unfold R
  rw [← integral_mul_const]
  apply integral_mono hi.integral_prod_right ((moment 2).mul_const (C/T^2))
  intro v
  change (∫ y in Set.Icc a b, ‖K v‖ * ‖diff F T y v‖^2) ≤ |v|^2*‖K v‖*(C/T^2)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (bound_diff F G h hg M T v a b hm hab) (norm_nonneg _)).trans ?_
  change ‖K v‖*((v/T)^2*C) ≤ _
  rw [sq_abs]
  exact le_of_eq (by ring)
end
end BlueLocalEnergy
#print axioms BlueLocalEnergy.local_energy
