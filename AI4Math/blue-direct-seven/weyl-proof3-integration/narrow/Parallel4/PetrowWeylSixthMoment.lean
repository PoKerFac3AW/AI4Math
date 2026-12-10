import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PetrowYoungBlueLValue

/-! Preparatory results on the *actual* critical-line sixth moment. No automorphic
spectral estimate is postulated in the unconditional integrability result.
Petrow–Young (arXiv:1908.10346, Thms. 1.2–1.4). -/

open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Parallel4Weyl

def critical (u : ℝ) : ℂ := (1:ℂ)/2 + Complex.I*(u:ℂ)
def V {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) : ℝ := ‖χ.LFunction (critical u)‖^6
def W (t u : ℝ) : ℝ := Real.exp (-|u-t|)
def K (q : ℕ) (t : ℝ) : ℝ := (q:ℝ)*(2+|t|)

theorem crude_line_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (u : ℝ) :
    ‖χ.LFunction (critical u)‖ ≤ 6 * q * (1+|u|) := by
  have hr : (critical u).re = 1/2 := by simp [critical]
  have hs : 0 < (critical u).re := by rw [hr]; norm_num
  have hm := PetrowYoungLValue.norm_remainderMellin_le χ hs
  rw [hr] at hm
  rw [PetrowYoungLValue.LFunction_eq_remainderMellin χ hχ hs, norm_mul]
  have hc : ‖critical u‖ ≤ 1+|u| := by
    apply (norm_add_le _ _).trans
    simp [Real.norm_eq_abs]
    linarith
  have hm' : ‖PetrowYoungLValue.remainderMellin χ (critical u)‖ ≤ 6 * q := by linarith
  exact (mul_le_mul hc hm' (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)

theorem integrable_laplace : Integrable (fun u:ℝ => Real.exp (-|u|/2)) := by
  rw [← integrableOn_univ, ← @Iic_union_Ioi _ _ (0:ℝ), integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic (a := (1:ℝ)/2) (by norm_num) 0).congr_fun _ measurableSet_Iic
    intro x hx
    change Real.exp (1/2*x) = Real.exp (-|x|/2)
    rw [abs_of_nonpos (show x ≤ 0 from hx)]
    congr 1
    ring
  · apply (integrableOn_exp_mul_Ioi (a := -(1:ℝ)/2) (by norm_num) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    change Real.exp (-1/2*x) = Real.exp (-|x|/2)
    rw [abs_of_pos (show 0 < x from hx)]
    congr 1
    ring

theorem sixth_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    Integrable (fun u : ℝ => W t u * V χ u) := by
  let C : ℝ := (6*q:ℝ)^6 * 46080 * Real.exp (|t| + 1/2)
  apply (integrable_laplace.const_mul C).mono'
  · have hc : Continuous (fun u:ℝ => χ.LFunction (critical u)) :=
      (DirichletCharacter.differentiable_LFunction hχ).continuous.comp (by unfold critical; fun_prop)
    exact (show Continuous (fun u:ℝ => W t u * V χ u) by unfold W V; fun_prop).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro u
    have hL := pow_le_pow_left₀ (norm_nonneg _) (crude_line_bound χ hχ u) 6
    rw [mul_pow] at hL
    have hp := Real.pow_div_factorial_le_exp ((1+|u|)/2) (show 0 ≤ (1+|u|)/2 by positivity) 6
    norm_num [Nat.factorial] at hp
    have hp' : (1+|u|)^6 ≤ 46080 * Real.exp ((1+|u|)/2) := by
      linarith only [hp, show ((1+|u|)/2)^6 /720 = (1+|u|)^6 / 46080 by ring]
    have hw : -|u-t| ≤ |t|-|u| := by
      have := abs_add_le (u-t) t
      rw [sub_add_cancel] at this
      linarith
    have hwe := Real.exp_le_exp.mpr hw
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold V W; positivity)]
    change Real.exp (-|u-t|) * ‖χ.LFunction (critical u)‖^6 ≤ C * Real.exp (-|u|/2)
    calc
      _ ≤ Real.exp (|t|-|u|) * ((6*q:ℝ)^6 * (46080*Real.exp ((1+|u|)/2))) := by
        exact mul_le_mul hwe (hL.trans (mul_le_mul_of_nonneg_left hp' (by positivity))) (by positivity) (by positivity)
      _ = ((6*q:ℝ)^6 * 46080) * (Real.exp (|t|-|u|) * Real.exp ((1+|u|)/2)) := by ring
      _ = C * Real.exp (-|u|/2) := by
        unfold C
        rw [← Real.exp_add, mul_assoc ((6*q:ℝ)^6 * 46080), ← Real.exp_add]
        congr 2
        ring

theorem primitive_sixth_integrable {q : ℕ} [NeZero q] (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (t : ℝ) :
    Integrable (fun u : ℝ => W t u * V χ u) := by
  apply sixth_integrable
  intro h
  rw [DirichletCharacter.IsPrimitive,h,DirichletCharacter.conductor_one] at hχ
  omega

end Parallel4Weyl
