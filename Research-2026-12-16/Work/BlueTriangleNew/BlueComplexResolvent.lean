import Mathlib

namespace BlueComplexResolvent

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

abbrev AF := ArithmeticFunction ℂ

def weight (h : ℕ → ℂ) (f : AF) : AF :=
  ⟨fun n => h n * f n, by simp⟩

@[simp] theorem weight_at (h : ℕ → ℂ) (f : AF) (n : ℕ) :
    weight h f n = h n * f n := rfl

def proj (m u : AF) (h : ℕ → ℂ) (f : AF) := m * weight h (u * f)

theorem nested (m u : AF) (inverse : u * m = 1) (g h : ℕ → ℂ) (f : AF) :
    proj m u g (proj m u h f) = proj m u (fun n => g n * h n) f := by
  unfold proj
  rw [← mul_assoc u m, inverse, one_mul]
  congr 1
  ext n
  simp only [weight_at, mul_assoc]

theorem deriv (l : ℕ → ℂ)
    (hl : ∀ a b : ℕ, a * b ≠ 0 → l (a*b) = l a + l b)
    (c : ℂ) (g f : AF) :
    weight (fun n => l n - c) (g * f) =
    weight l g * f + g * weight (fun n => l n - c) f := by
  ext n
  simp only [weight_at, ArithmeticFunction.mul_apply, _root_.add_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have H := hl p.1 p.2 (by rw [he]; exact hn)
  rw [he] at H
  rw [H]
  ring

def ell (A : ℝ) (n : ℕ) : ℂ := ((Real.log n / Real.log A : ℝ) : ℂ)

def lam (A : ℝ) : AF := (↑μ : AF) * weight (ell A) (↑ζ : AF)

theorem inverse (A c d : ℝ) (hd : 0 < d) (f : AF) :
    let z : ℂ := (c : ℂ) + d * Complex.I
    let w := fun n => ell A n - z
    let r := weight w f + lam A * f
    f = (↑μ : AF) * weight (fun n => (w n)⁻¹) ((↑ζ : AF) * r) := by
  intro z w r
  have hμ : (↑μ : AF) * (↑ζ : AF) = 1 := coe_moebius_mul_coe_zeta
  have hζ : (↑ζ : AF) * (↑μ : AF) = 1 := by rw [mul_comm, hμ]
  have hl : ∀ a b : ℕ, a*b ≠ 0 → ell A (a*b) = ell A a + ell A b := by
    intro a b hab
    have ha : (a : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hab
    have hb : (b : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hab
    simp [ell, Real.log_mul ha hb, add_div]
  have hw : ∀ n, w n ≠ 0 := by
    intro n he
    have him := congrArg Complex.im he
    have hz : (ell A n).im = 0 := rfl
    simp [w, hz, z] at him
    linarith
  have h : (↑ζ : AF) * r = weight w ((↑ζ : AF) * f) := by
    rw [deriv (ell A) hl z]
    dsimp only [r, lam]
    rw [mul_add, ← mul_assoc (↑ζ : AF) _ f, ← mul_assoc (↑ζ : AF) (↑μ : AF),
        hζ, one_mul, add_comm]
  rw [h]
  have undo : weight (fun n => (w n)⁻¹) (weight w ((↑ζ : AF) * f)) =
      ((↑ζ : AF) * f) := by
    ext n
    exact inv_mul_cancel_left₀ (hw n) _
  rw [undo, ← mul_assoc, hμ, one_mul]

#print axioms nested
#print axioms deriv
#print axioms inverse
end
end BlueComplexResolvent
