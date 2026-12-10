import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

open MeasureTheory Asymptotics Filter
open scoped FourierTransform SchwartzMap BigOperators

theorem Conjectures.Goldbach.AlpogeWangLowFareyScaledPoisson : (
by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let FT (ψ : ℝ → ℂ) : ℝ → ℂ := FourierTransform.fourier ψ
    ∀ (ψ : ℝ → ℂ), ContDiff ℝ ⊤ ψ → HasCompactSupport ψ →
      ∀ (X d : ℝ), 0 < X → 0 < d → ∀ α : ℝ,
        Summable (fun ell : ℤ => FT ψ (X * ((ell : ℝ) / d - α))) ∧
        (∑' u : ℤ, ψ (d * (u : ℝ) / X) * e (d * (u : ℝ) * α)) =
          ((X / d : ℝ) : ℂ) * (∑' ell : ℤ, FT ψ (X * ((ell : ℝ) / d - α)))
) := by
  classical
  dsimp only
  intro ψ hψ hSupp X d hX hd α
  let k : ℝ := d/X
  have hk : 0 < k := div_pos hd hX
  let e (r : ℝ) := Complex.exp (((2*Real.pi*r : ℝ):ℂ)*Complex.I)
  let g (y : ℝ) := ψ (k*y)*e (d*y*α)
  have hcomp : HasCompactSupport (fun y : ℝ => ψ (k*y)) := by
    simpa only [Function.comp_def,Homeomorph.coe_mulLeft₀] using
      hSupp.comp_homeomorph (Homeomorph.mulLeft₀ k hk.ne')
  have hgs : HasCompactSupport g := hcomp.mul_right (f':=fun y => e (d*y*α))
  have hgc : ContDiff ℝ ⊤ g := by
    have hl : ContDiff ℝ ⊤ (fun y : ℝ => k*y) := contDiff_const.mul contDiff_id
    have hphase : ContDiff ℝ ⊤ (fun y : ℝ => e (d*y*α)) := by
      have hr : ContDiff ℝ ⊤ (fun y : ℝ => 2*Real.pi*(d*y*α)) := by fun_prop
      have hc : ContDiff ℝ ⊤ (fun y : ℝ => ((2*Real.pi*(d*y*α):ℝ):ℂ)) :=
        Complex.ofRealCLM.contDiff.comp hr
      unfold e
      fun_prop
    exact (hψ.comp hl).mul hphase
  let s : 𝓢(ℝ,ℂ) := hgs.toSchwartzMap (hgc.of_le le_top)
  have hs : (s : ℝ→ℂ)=g := rfl
  have hscale : k⁻¹ = X/d := by dsimp only [k]; field_simp
  have hf (w : ℝ) : 𝓕 g w = ((X/d:ℝ):ℂ)*𝓕 ψ (X*(w/d-α)) := by
    let v : ℝ := X*(w/d-α)
    let J (y : ℝ) := Complex.exp (((-2*Real.pi*y*v : ℝ):ℂ)*Complex.I)*ψ y
    have hkernel (y : ℝ) :
        Complex.exp (((-2*Real.pi*y*w : ℝ):ℂ)*Complex.I)*g y = J (k*y) := by
      dsimp only [g,e,J]
      rw [mul_comm (ψ _),←mul_assoc,←Complex.exp_add,←add_mul,←Complex.ofReal_add]
      have hreal : -2*Real.pi*y*w+2*Real.pi*(d*y*α) = -2*Real.pi*(k*y)*v := by
        dsimp only [k,v]
        field_simp
        <;> ring
      rw [hreal]
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    simp_rw [hkernel]
    change (∫ y : ℝ,J (k*y)) = _ * ∫ y : ℝ,J y
    rw [Measure.integral_comp_mul_left J k,abs_of_pos (inv_pos.mpr hk),hscale,Complex.real_smul]
  have hcoe : ((𝓕 s : 𝓢(ℝ,ℂ)) : ℝ→ℂ) = 𝓕 g := by rw [SchwartzMap.fourier_coe,hs]
  have hsumS : Summable (fun n : ℤ => (𝓕 s : 𝓢(ℝ,ℂ)) n) := by
    exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
      (((𝓕 s : 𝓢(ℝ,ℂ)).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have hsumG : Summable (fun n : ℤ => ((X/d:ℝ):ℂ)*𝓕 ψ (X*((n:ℝ)/d-α))) := by
    have h := hsumS
    simp_rw [hcoe,hf] at h
    exact h
  have hc : ((X/d:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hX hd).ne'
  have hp := SchwartzMap.tsum_eq_tsum_fourier s (0:ℝ)
  simp only [zero_add,AddCircle.coe_zero,fourier_eval_zero,mul_one] at hp
  have hgsum : (∑' u : ℤ, g u) =
      ((X/d:ℝ):ℂ)*(∑' ell : ℤ,𝓕 ψ (X*((ell:ℝ)/d-α))) := by
    simpa only [hs,hcoe,hf,tsum_mul_left] using hp
  refine ⟨(summable_mul_left_iff hc).mp hsumG,?_⟩
  have hsample (u : ℤ) : k*(u:ℝ) = d*(u:ℝ)/X := by dsimp only [k]; ring
  simpa only [g,hsample,e] using hgsum
