import BlueLocalEnergy
open Finset MeasureTheory BlueStopKernel BlueTranslateL2 BlueSpectralLocal BlueLocalEnergy
namespace BluePrimitive
noncomputable section
set_option maxHeartbeats 1200000

def poly (s : Finset ℕ) (c : ℕ → ℂ) (γ : ℕ → ℝ) (y : ℝ) :=
  ∑ n ∈ s, c n * Complex.exp (((y*γ n:ℝ):ℂ)*Complex.I)

lemma poly_cont (s : Finset ℕ) (c : ℕ → ℂ) (γ : ℕ → ℝ) : Continuous (poly s c γ) := by
  unfold poly
  fun_prop

lemma bound (s : Finset ℕ) (c : ℕ → ℂ) (γ : ℕ → ℝ) (y : ℝ) :
    ‖poly s c γ y‖ ≤ ∑ n ∈ s, ‖c n‖ := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  simp [Complex.norm_exp,Complex.mul_re]

lemma deriv (s : Finset ℕ) (a c : ℕ → ℂ) (γ : ℕ → ℝ)
    (hc : ∀ n ∈ s, c n = a n * (1/2+(γ n:ℂ)*Complex.I)) (y : ℝ) :
    HasDerivAt (poly s a γ) (poly s c γ y - poly s a γ y / 2) y := by
  unfold poly
  rw [sum_div,← sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro n hn
  have hg := (((Complex.ofRealCLM.hasDerivAt (x:=y)).mul_const (γ n:ℂ)).mul_const Complex.I).cexp
  have hq := hg.const_mul (a n)
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one] at hq
  simp only [Complex.ofReal_mul]
  convert hq using 1
  rw [hc n hn]
  ring

lemma lower_norm (P F : ℂ) (M : ℝ) (hm : ‖F‖ ≤ M) :
    ‖P-F/2‖^2 ≤ 2*‖P‖^2 + M^2 := by
  have h := norm_sub_le P (F/2)
  rw [norm_div,Complex.norm_ofNat] at h
  have h0 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖P‖-‖F‖/2),pow_le_pow_left₀ (norm_nonneg _) hm 2]

theorem primitive (s : Finset ℕ) (a c : ℕ → ℂ) (γ : ℕ → ℝ)
    (T M x : ℝ) (ht : 0 < T) (hg : ∀ n ∈ s, T ≤ |γ n|)
    (hc : ∀ n ∈ s, c n = a n * (1/2+(γ n:ℂ)*Complex.I))
    (hm : (∑ n ∈ s, ‖a n‖) ≤ M) :
    energy (poly s a γ) (x-1) (x+1) ≤
      L*(R*((2*energy (poly s c γ) (x-2) (x+2) + 12*M^2)/T^2)) := by
  let F := poly s a γ
  let P := poly s c γ
  let G := fun y => P y - F y / 2
  have hf : Continuous F := poly_cont _ _ _
  have hp : Continuous P := poly_cont _ _ _
  have hgc : Continuous G := by unfold G; fun_prop
  have hF (y : ℝ) : ‖F y‖ ≤ M := (bound _ _ _ _).trans hm
  have hi : IntegrableOn (fun y => 2*‖P y‖^2) (Set.Icc (x-2) (x+2)) :=
    (hp.norm.pow 2).integrableOn_Icc.const_mul 2
  have hi' : IntegrableOn (fun _ => M^2) (Set.Icc (x-2) (x+2)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hh : energy G (x-2) (x+2) ≤ 2*energy P (x-2) (x+2)+4*M^2 := by
    unfold energy
    have h1 : IntegrableOn (fun y => 2*‖P y‖^2+M^2) (Set.Icc (x-2) (x+2)) := hi.add hi'
    refine (integral_mono (hgc.norm.pow 2).integrableOn_Icc h1
      (fun y => lower_norm _ _ M (hF y))).trans ?_
    rw [integral_add hi hi',integral_const_mul,setIntegral_const,smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]
    exact le_of_eq (by ring)
  refine (local_energy F G (deriv s a c γ hc) hgc M T (x-1) (x+1) hF (by linarith)
    (fun y => kill s a γ T y ht hg)).trans ?_
  rw [show x-1-1=x-2 by ring,show x+1+1=x+2 by ring]
  apply mul_le_mul_of_nonneg_left _ Lnn
  apply mul_le_mul_of_nonneg_left _ Rnn
  apply div_le_div_of_nonneg_right _ (by positivity)
  change energy G (x-2) (x+2) + _ ≤ 2*energy P (x-2) (x+2) + _
  linarith
end
end BluePrimitive
#print axioms BluePrimitive.primitive
