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
  have hp : ∀ (m n x y : ℕ), Nat.Coprime m n → x ≤ ArithmeticFunction.sigma 1 m →
      y ≤ ArithmeticFunction.sigma 1 n → x*y ≤ ArithmeticFunction.sigma 1 (m*n) := by
    intro m n x y hc ha hb
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]
    exact Nat.mul_le_mul ha hb
  have h0 := hpow 3 51 (by decide)
  have h1 := hp (3^51) (5^35) _ _ (by decide +kernel) h0 (hpow 5 35 (by decide))
  have h2 := hp (3^51*5^35) (17^20) _ _ (by decide +kernel) h1 (hpow 17 20 (by decide))
  have h3 := hp (3^51*5^35*17^20) (353^9) _ _ (by decide +kernel) h2 (hpow 353 9 (by decide))
  have h4 := hp (3^51*5^35*17^20*353^9) (929^8) _ _ (by decide +kernel) h3 (hpow 929 8 (by decide))
  have h5 := hp (3^51*5^35*17^20*353^9*929^8) (104499937^3) _ _ (by decide +kernel) h4 (hpow 104499937 3 (by decide))
  have h6 := hp (3^51*5^35*17^20*353^9*929^8*104499937^3) (418600093^2) _ _ (by decide +kernel) h5 (hpow 418600093 2 (by decide))
  have hfinal : ∀ n x : ℕ, x ≤ ArithmeticFunction.sigma 1 n → 2*n ≤ x → 2*n ≤ n.divisors.sum id := by
    intro n x ha hb
    rw [hx]
    exact hb.trans ha
  exact hfinal _ _ h6 (by decide +kernel)
#print axioms blueOddSeven