import Mathlib
open Finset
namespace BlueMirrorJointDivisor

theorem reduce {d g i j m n : ℕ} (h : Nat.Coprime i j)
    (h₁ : d ∣ g * i * m) (h₂ : d ∣ g * j * n) :
    d ∣ g * m * n := by
  have hx : d ∣ (g*m*n)*i := by
    rw [show g*m*n*i = g*i*m*n by ring]
    exact dvd_mul_of_dvd_left h₁ n
  have hy : d ∣ (g*m*n)*j := by
    rw [show g*m*n*j = g*j*n*m by ring]
    exact dvd_mul_of_dvd_left h₂ m
  have he := Nat.dvd_gcd hx hy
  rw [Nat.gcd_mul_left, h.gcd_eq_one, mul_one] at he
  exact he

theorem truncate {g i j m n : ℕ} (h : Nat.Coprime i j)
    (hp : g * m * n ≠ 0) (S : Finset ℕ) (b : ℕ → ℂ) :
    (∑ d ∈ S, if d ∣ g*i*m ∧ d ∣ g*j*n then b d else 0) =
      ∑ d ∈ S ∩ (g*m*n).divisors, if d ∣ g*i*m ∧ d ∣ g*j*n then b d else 0 := by
  symm
  apply sum_subset inter_subset_left
  intro d hd hd'
  apply ite_eq_right
  intro hh
  exact hd' (mem_inter.mpr ⟨hd,Nat.mem_divisors.mpr ⟨reduce h hh.1 hh.2,hp⟩⟩)

end BlueMirrorJointDivisor
#print axioms BlueMirrorJointDivisor.truncate

