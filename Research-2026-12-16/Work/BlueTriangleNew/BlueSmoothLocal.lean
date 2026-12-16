import BlueTruePrimitive
import BlueGmExact
open GoldbachR581 GoldbachR581.Triangular BlueTruePrimitive BluePrimitive
open Finset MeasureTheory
namespace BlueSmoothLocal
noncomputable section
set_option maxHeartbeats 1100000

def weight (d t : ℝ) : ℂ := (supportedKernel d t : ℂ) * Complex.exp ((t:ℂ)/2)
lemma cont (d : ℝ) : Continuous (weight d) := by
  unfold weight
  have h := continuous_supportedKernel d
  fun_prop

lemma weight_norm (d t : ℝ) :
    ‖weight d t‖ = supportedKernel d t * Real.exp (t/2) := by
  rw [weight,norm_mul,Complex.norm_real, Real.norm_of_nonneg
    (show 0 ≤ supportedKernel d t from le_max_left _ _), Complex.norm_exp]
  simp

lemma total (d : ℝ) (hd : 0 < d) (hu : d ≤ 1/4) :
    (∫ t in Set.Icc (-d) d, ‖weight d t‖) ≤ Real.exp 1 := by
  have hK := continuous_supportedKernel d
  have hs : (∫ t in Set.Icc (-d) d, supportedKernel d t) = 1 := by
    rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -d ≤ d),
        ← window_eq_integral_unclamped d (-d) hd,window_eq_one le_rfl]
  have hh : IntegrableOn (fun t => supportedKernel d t * Real.exp 1) (Set.Icc (-d) d) :=
    (hK.mul continuous_const).integrableOn_Icc
  refine (setIntegral_mono_on (cont d).norm.integrableOn_Icc hh measurableSet_Icc ?_).trans ?_
  · intro t ht
    rw [weight_norm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) (le_max_left _ _)
  · rw [integral_mul_const,hs,one_mul]

lemma transform (d : ℝ) (hd : 0 < d) (z : ℂ) (hz : z ≠ 0) :
    (∫ t in Set.Icc (-d) d, (supportedKernel d t:ℂ) * Complex.exp (z * t)) =
      Triangular.mellin d z := by
  rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -d ≤ d), Triangular.mellin,
      ← Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id d z hd hz]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith : -d ≤ d)] at ht
  simp [supportedKernel_eq_kernel hd (abs_le.mpr ht),kernel]

def damp (a : ℕ → ℂ) (γ : ℕ → ℝ) (d : ℝ) (n : ℕ) :=
  a n * Triangular.mellin d (rho γ n)

lemma smooth_poly (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℕ → ℝ)
    (d : ℝ) (hd : 0 < d) (y : ℝ) :
    poly s (damp a γ d) γ y =
     ∫ t in Set.Icc (-d) d, poly s a γ (y+t) * weight d t := by
  have hi (n : ℕ) : IntegrableOn (fun t => a n * Complex.exp ((((y+t)*γ n:ℝ):ℂ)*Complex.I) *
      weight d t) (Set.Icc (-d) d) := by
    have hc := cont d
    apply Continuous.integrableOn_Icc
    fun_prop
  unfold poly
  simp_rw [sum_mul]
  rw [integral_finsetSum s (fun n _ => hi n)]
  apply sum_congr rfl
  intro n hn
  rw [damp, ← transform d hd _ (rho_ne γ n), ← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only [weight]
  have he : Complex.exp (rho γ n * t) * Complex.exp (((y*γ n:ℝ):ℂ)*Complex.I) =
      Complex.exp ((((y+t)*γ n:ℝ):ℂ)*Complex.I) * Complex.exp ((t:ℂ)/2) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    unfold rho
    push_cast
    ring
  linear_combination (a n * (supportedKernel d t : ℂ)) * he
end
end BlueSmoothLocal
#print axioms BlueSmoothLocal.smooth_poly
