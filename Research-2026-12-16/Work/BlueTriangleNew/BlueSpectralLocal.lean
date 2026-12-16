import BlueTranslateL2
open MeasureTheory BlueStopKernel BlueTranslateL2
namespace BlueSpectralLocal
noncomputable section
set_option maxHeartbeats 1300000

def L := ∫ v : ℝ, ‖K v‖
def R := ∫ v : ℝ, |v|^2*‖K v‖
lemma Lnn : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
lemma Rnn : 0 ≤ R := integral_nonneg fun _ => by positivity

def diff (F : ℝ → ℂ) (T y v : ℝ) := F y - F (y-v/T)
lemma db (F : ℝ → ℂ) (M T y v : ℝ) (hm : ∀ x, ‖F x‖ ≤ M) :
    ‖diff F T y v‖ ≤ 2*M := by
  exact (norm_sub_le _ _).trans (by linarith [hm y,hm (y-v/T)])

lemma point (F : ℝ → ℂ) (hf : Continuous F) (M T y : ℝ) (hm : ∀ x, ‖F x‖ ≤ M)
    (hz : (∫ v : ℝ, F (y-v/T)*K v) = 0) :
    ‖F y‖^2 ≤ L * ∫ v : ℝ, ‖K v‖*‖diff F T y v‖^2 := by
  have hi : Integrable K := K.integrable
  have hd : Continuous (diff F T y) := by unfold diff; fun_prop
  have h₁ : Integrable (fun v => ‖K v‖*‖diff F T y v‖) := by
    apply (hi.norm.mul_const (2*M)).mono'
    · exact (K.continuous.norm.mul hd.norm).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (db F M T y v hm) (norm_nonneg _)
  have h₂ : Integrable (fun v => ‖K v‖*‖diff F T y v‖^2) := by
    apply (hi.norm.mul_const ((2*M)^2)).mono'
    · exact (K.continuous.norm.mul (hd.norm.pow 2)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (db F M T y v hm) 2)
          (norm_nonneg _)
  have hi' : Integrable (fun v => F (y-v/T)*K v) := by
    apply (hi.norm.const_mul M).mono'
    · apply Continuous.aestronglyMeasurable; fun_prop
    · exact Filter.Eventually.of_forall fun v => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
  have he : (∫ v, diff F T y v * K v) = F y := by
    simp only [diff,sub_mul]
    rw [integral_sub (hi.const_mul _) hi', integral_const_mul,hz,unit_mass,mul_one,sub_zero]
  have h := BlueWeightedCauchy.cauchy volume K (diff F T y) hi h₁ h₂
  rw [he] at h
  exact h

lemma bound_diff (F G : ℝ → ℂ) (h : ∀ y, HasDerivAt F (G y) y)
    (hg : Continuous G) (M T v a b : ℝ) (hm : ∀ x, ‖F x‖ ≤ M) (hab : a ≤ b) :
    (∫ y in Set.Icc a b, ‖diff F T y v‖^2) ≤
      (v/T)^2 * (energy G (a-1) (b+1) + (b-a)*(2*M)^2) := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr (fun y => (h y).continuousAt)
  by_cases hs : |v/T| ≤ 1
  · exact (translate F G h hg _ a b hab hs).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _))) (sq_nonneg _))
  · have hi : IntegrableOn (fun y => ‖diff F T y v‖^2) (Set.Icc a b) :=
      (by unfold diff; fun_prop : Continuous (fun y => ‖diff F T y v‖^2)).integrableOn_Icc
    have hc : IntegrableOn (fun _ => (2*M)^2) (Set.Icc a b) := integrableOn_const measure_Icc_lt_top.ne
    have hh := integral_mono hi hc (fun y => pow_le_pow_left₀ (norm_nonneg _) (db F M T y v hm) 2)
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hab] at hh
    have he : 0 ≤ energy G (a-1) (b+1) := integral_nonneg fun _ => sq_nonneg _
    refine hh.trans ((le_add_of_nonneg_left he).trans ?_)
    exact le_mul_of_one_le_left (add_nonneg he (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)))
      (by nlinarith [sq_abs (v/T),not_le.mp hs])

end
end BlueSpectralLocal
#print axioms BlueSpectralLocal.point
#print axioms BlueSpectralLocal.bound_diff
