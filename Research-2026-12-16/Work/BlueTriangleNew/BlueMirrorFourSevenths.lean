import Mathlib

namespace BlueMirrorFourSevenths
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

abbrev AF := ArithmeticFunction ℂ

theorem vanish_mul (f g : AF) (a b : ℕ)
    (hf : ∀ n < a, f n = 0) (hg : ∀ n < b, g n = 0) :
    ∀ n < a * b, (f * g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨he, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  by_cases ha : p.1 < a
  · rw [hf _ ha, zero_mul]
  · have hb : p.2 < b := by
      by_contra! h
      exact hn.not_ge (he ▸ Nat.mul_le_mul (not_lt.mp ha) h)
    rw [hg _ hb, mul_zero]

theorem vanish_pow (f : AF) (a : ℕ) (hf : ∀ n < a, f n = 0) (k : ℕ) :
    ∀ n < a ^ k, (f ^ k) n = 0 := by
  induction k with
  | zero =>
    intro n hn
    rw [pow_zero] at hn
    have he : n = 0 := by omega
    simp [he]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact vanish_mul _ _ _ _ ih hf

theorem hb_short (M : AF) (a k n : ℕ)
    (hM : ∀ m < a, M m = (↑μ : AF) m) (hn : n < a ^ k) :
    (M * ∑ j ∈ Finset.range k, (1 - M * (↑ζ : AF)) ^ j) n = (↑μ : AF) n := by
  let Z : AF := 1 - M * (↑ζ : AF)
  have hμ : (↑μ : AF) * (↑ζ : AF) = 1 := coe_moebius_mul_coe_zeta
  have hζ : (↑ζ : AF) * (↑μ : AF) = 1 := by rw [mul_comm,hμ]
  have hz : Z = ((↑μ : AF) - M) * (↑ζ : AF) := by rw [sub_mul,hμ]
  have ht : ∀ m < a, Z m = 0 := by
    rw [hz, ← Nat.mul_one a]
    apply vanish_mul
    · intro m hm
      simp [hM m hm]
    · intro m hm
      have hz0 : m = 0 := by omega
      simp [hz0]
  have hv : ((Z ^ k) * (↑μ : AF)) n = 0 := by
    apply vanish_mul _ _ (a^k) 1 (vanish_pow _ _ ht k) _ n (by simpa using hn)
    intro m hm
    have hz0 : m = 0 := by omega
    simp [hz0]
  have he : M * (∑ j ∈ Finset.range k, Z ^ j) =
      (↑μ : AF) - (Z ^ k) * (↑μ : AF) := by
    have he1 : M = (1 - Z) * (↑μ : AF) := by
      unfold Z
      rw [sub_sub_cancel, mul_assoc, hζ, mul_one]
    rw [he1, mul_right_comm]
    have hg : (1 - Z) * (∑ j ∈ Finset.range k, Z ^ j) = 1 - Z ^ k := by
      calc
        _ = -((∑ j ∈ Finset.range k, Z ^ j) * (Z - 1)) := by ring
        _ = 1 - Z ^ k := by rw [geom_sum_mul]; ring
    rw [hg, sub_mul, one_mul]
  change (M * ∑ j ∈ Finset.range k, Z ^ j) n = _
  rw [he]
  simp [hv]

theorem four_sevenths (θ η v : ℝ) (hθ : θ = 4/7-η) (hη : 0 < η)
    (hv : 1/7-η ≤ v) (hu : v ≤ θ/2) :
    2*θ-v < 1 ∧ 3*θ+v < 2 ∧ 2*θ+2*v < 2 ∧ 3*θ/2+(1/7-η)-1 < 0 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

#print axioms hb_short
#print axioms four_sevenths

end
end BlueMirrorFourSevenths