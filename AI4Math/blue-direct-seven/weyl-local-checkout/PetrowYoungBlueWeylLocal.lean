import Mathlib.Analysis.Complex.MeanValue
import Mathlib.NumberTheory.LSeries.DirichletContinuation
open Complex Metric Real Set
namespace PetrowYoungWeylLocal
noncomputable section
/-- Gaussian point-to-circle inequality for the local sixth moment. The input
is the true nonprincipal L-function (no assumed moment or spectral estimate).
Both factors in the Gaussian are recorded to allow horizontal shift later. -/
theorem gaussian_sixth {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hn:χ≠1) (c:ℂ) (R:ℝ) :
    ‖χ.LFunction c‖^6 ≤ Real.circleAverage
      (fun z:ℂ=>Real.exp ((z.re-c.re)^2-(z.im-c.im)^2)*‖χ.LFunction z‖^6) c R := by
  let g:ℂ→ℂ := fun z=>Complex.exp ((z-c)^2)*(χ.LFunction z)^6
  have hL : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hn
  have hd : Differentiable ℂ g := by dsimp [g];fun_prop
  have hm : Real.circleAverage g c R = g c := hd.diffContOnCl.circleAverage
  have h:=Real.norm_circleAverage_le_circleAverage_norm (f:=g) (c:=c) (R:=R)
  rw [hm] at h
  have hcen : ‖g c‖ = ‖χ.LFunction c‖^6 := by simp [g]
  rw [hcen] at h
  apply h.trans_eq
  congr 1;funext z
  dsimp only [g];rw [norm_mul,norm_pow,Complex.norm_exp]
  congr 2
  rw [pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im];ring
end
end PetrowYoungWeylLocal
#print axioms PetrowYoungWeylLocal.gaussian_sixth