import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
theorem blueOddSeven :
    let M : ℕ := 3^51*5^35*17^20*353^9*929^8*104499937^3*418600093^2
    2*M ≤ M.divisors.sum id := by
  have hpow : ∀ (p k : ℕ), 2 ≤ p →
      (p^(k+1)-1)/(p-1) ≤ ArithmeticFunction.sigma 1 (p^k) := by
    intro p k hp
    rw [← Nat.geomSum_eq hp, ArithmeticFunction.sigma_one_apply]
    let s := (Finset.range (k+1)).image (fun i : ℕ => p^i)
    have hsub : s ⊆ (p^k).divisors := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_range] at hi
      exact Nat.mem_divisors.mpr ⟨pow_dvd_pow p (by omega), pow_ne_zero _ (by omega)⟩
    have he : (∑ a ∈ s, a) = ∑ i ∈ Finset.range (k+1), p^i := by
      unfold s
      rw [Finset.sum_image]
      exact (pow_right_strictMono₀ (by omega : 1 < p)).injective.injOn
    rw [← he]
    exact Finset.sum_le_sum_of_subset hsub
  have hx : ∀ t : ℕ, t.divisors.sum id = ArithmeticFunction.sigma 1 t := by
    intro t
    rw [ArithmeticFunction.sigma_one_apply]
    rfl
  intro M
  rw [hx]
  unfold M
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (show Nat.Coprime (3^51*5^35*17^20*353^9*929^8*104499937^3) (418600093^2) by decide +kernel)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (show Nat.Coprime (3^51*5^35*17^20*353^9*929^8) (104499937^3) by decide +kernel)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (show Nat.Coprime (3^51*5^35*17^20*353^9) (929^8) by decide +kernel)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (show Nat.Coprime (3^51*5^35*17^20) (353^9) by decide +kernel)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (show Nat.Coprime (3^51*5^35) (17^20) by decide +kernel)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (show Nat.Coprime (3^51) (5^35) by decide +kernel)]
  refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((hpow 3 51 (by decide))) (hpow 5 35 (by decide))) (hpow 17 20 (by decide))) (hpow 353 9 (by decide))) (hpow 929 8 (by decide))) (hpow 104499937 3 (by decide))) (hpow 418600093 2 (by decide)))
  decide +kernel
#print axioms blueOddSeven