import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset

namespace GoldbachRoughPairs

private theorem prime_of_rough_pair {y d m : ℕ} (hd : 1 < d) (hm : 1 < m)
    (hRough : y < (d * m).minFac) (hCap : d * m < (y + 1) ^ 3) : m.Prime := by
  have hdFac := Nat.minFac_prime (by omega : d ≠ 1)
  have hmFac := Nat.minFac_prime (by omega : m ≠ 1)
  have hdDvd : d.minFac ∣ d * m := (Nat.minFac_dvd d).trans (dvd_mul_right d m)
  have hmDvd : m.minFac ∣ d * m := (Nat.minFac_dvd m).trans (dvd_mul_left m d)
  have hdSmall := Nat.minFac_le_of_dvd hdFac.two_le hdDvd
  have hmSmall := Nat.minFac_le_of_dvd hmFac.two_le hmDvd
  have hdBig : y + 1 ≤ d := by have := Nat.minFac_le hd.le; omega
  have hmBig : y + 1 ≤ m.minFac := by omega
  by_contra hComp
  have hSq := Nat.minFac_sq_le_self (by omega : 0 < m) hComp
  have hMBig : (y + 1) ^ 2 ≤ m := (Nat.pow_le_pow_left hmBig 2).trans hSq
  have hContr := Nat.mul_le_mul hdBig hMBig
  rw [show (y + 1) * (y + 1) ^ 2 = (y + 1) ^ 3 by ring] at hContr
  exact (not_le_of_gt hCap) hContr

def nontrivialDivisors (n : ℕ) : Finset ℕ := (n.divisors.erase n).erase 1

theorem rough_divisor_primes {y n d : ℕ} (hRough : y < n.minFac)
    (hCap : n < (y + 1) ^ 3) (hd : d ∈ nontrivialDivisors n) :
    d.Prime ∧ (n / d).Prime ∧ y < d ∧ y < n / d := by
  unfold nontrivialDivisors at hd
  obtain ⟨hdOne, hdRest⟩ := Finset.mem_erase.mp hd
  obtain ⟨hdSelf, hdMem⟩ := Finset.mem_erase.mp hdRest
  obtain ⟨hdDvd, hn⟩ := Nat.mem_divisors.mp hdMem
  have hdPos : 0 < d := Nat.pos_of_dvd_of_pos hdDvd (by omega)
  have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdDvd
  have hquotPos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdDvd) hdPos
  have hquot : 1 < n / d := by
    by_contra! h
    have h1 : n / d = 1 := by omega
    rw [h1, mul_one] at hprod
    exact hdSelf hprod
  have hD : d.Prime := prime_of_rough_pair hquot (by omega) (by rwa [mul_comm, hprod]) (by rwa [mul_comm, hprod])
  have hM : (n / d).Prime := prime_of_rough_pair (by omega : 1 < d) hquot
    (by rwa [hprod]) (by rwa [hprod])
  have hMDvd : n / d ∣ n := ⟨d, by rw [mul_comm, hprod]⟩
  exact ⟨hD, hM, hRough.trans_le (Nat.minFac_le_of_dvd hD.two_le hdDvd),
    hRough.trans_le (Nat.minFac_le_of_dvd hM.two_le hMDvd)⟩

noncomputable def roughWeight (y n : ℕ) : ℝ :=
  if y < n.minFac then Real.log n else 0

noncomputable def pairWeight (y n : ℕ) : ℝ :=
  if y < n.minFac then ∑ d ∈ nontrivialDivisors n, Real.log d else 0

noncomputable def smallWeight (y n : ℕ) : ℝ :=
  if y < n.minFac then 0 else ArithmeticFunction.vonMangoldt n

theorem mangoldt_split (y n : ℕ) (hy : 1 ≤ y) (hCap : n < (y + 1) ^ 3) :
    ArithmeticFunction.vonMangoldt n = roughWeight y n - pairWeight y n + smallWeight y n := by
  by_cases hn : n = 0
  · subst n
    simp [roughWeight, pairWeight, smallWeight, nontrivialDivisors]
  by_cases hRough : y < n.minFac
  · have hnMem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩
    have hSplit := Finset.sum_erase_add n.divisors ArithmeticFunction.vonMangoldt hnMem
    rw [ArithmeticFunction.vonMangoldt_sum] at hSplit
    have hPrimeTerms : (∑ d ∈ n.divisors.erase n, ArithmeticFunction.vonMangoldt d) =
        ∑ d ∈ nontrivialDivisors n, Real.log d := by
      calc
        _ = ∑ d ∈ nontrivialDivisors n, ArithmeticFunction.vonMangoldt d := by
          symm
          apply Finset.sum_subset (Finset.erase_subset 1 _)
          intro d hd hOut
          have h1 : d = 1 := by
            by_contra h
            exact hOut (Finset.mem_erase.mpr ⟨h, hd⟩)
          rw [h1, ArithmeticFunction.vonMangoldt_apply_one]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro d hd
          exact ArithmeticFunction.vonMangoldt_apply_prime (rough_divisor_primes hRough hCap hd).1
    rw [hPrimeTerms] at hSplit
    simp only [roughWeight, pairWeight, smallWeight, ite_eq_left hRough, add_zero]
    linarith only [hSplit]
  · simp [roughWeight, pairWeight, smallWeight, hRough]

theorem progression_split (y q a x : ℕ) (hy : 1 ≤ y) (hCap : x < (y + 1) ^ 3) :
    let S := (range (x + 1)).filter (fun n => n % q = a % q)
    (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) =
      (∑ n ∈ S, roughWeight y n) - (∑ n ∈ S, pairWeight y n) + ∑ n ∈ S, smallWeight y n := by
  intro S
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hAt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  exact mangoldt_split y n hy ((Nat.lt_succ_iff.mp hAt).trans_lt hCap)

private theorem rough_of_two_primes {y u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (huY : y < u) (hvY : y < v) : y < (u * v).minFac := by
  have hFour : 2 * 2 ≤ u * v := Nat.mul_le_mul hu.two_le hv.two_le
  have hTwo : 1 < u * v := by omega
  have hPrime := Nat.minFac_prime (by omega : u * v ≠ 1)
  rcases hPrime.dvd_mul.mp (Nat.minFac_dvd (u * v)) with h | h
  · rwa [(Nat.prime_dvd_prime_iff_eq hPrime hu).mp h]
  · rwa [(Nat.prime_dvd_prime_iff_eq hPrime hv).mp h]

def largePrimePairs (y q a x : ℕ) : Finset (ℕ × ℕ) :=
  (range (x + 1) ×ˢ range (x + 1)).filter fun uv =>
    uv.1.Prime ∧ uv.2.Prime ∧ y < uv.1 ∧ y < uv.2 ∧
      uv.1 * uv.2 ≤ x ∧ (uv.1 * uv.2) % q = a % q

theorem pairWeight_sum_eq (y q a x : ℕ) (hCap : x < (y + 1) ^ 3) :
    (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), pairWeight y n) =
      ∑ uv ∈ largePrimePairs y q a x, Real.log (uv.1 : ℝ) := by
  let S := (range (x + 1)).filter (fun n => n % q = a % q)
  let R := S.filter (fun n => y < n.minFac)
  change (∑ n ∈ S, pairWeight y n) = _
  have hInitial : (∑ n ∈ S, pairWeight y n) =
      ∑ n ∈ R, ∑ d ∈ nontrivialDivisors n, Real.log (d : ℝ) := by
    simp only [R, pairWeight, Finset.sum_filter]
  have hSigma : (∑ nd ∈ R.sigma nontrivialDivisors, Real.log (nd.2 : ℝ)) =
      ∑ n ∈ R, ∑ d ∈ nontrivialDivisors n, Real.log (d : ℝ) := by
    rw [Finset.sum_sigma']
  rw [hInitial, ← hSigma]
  refine Finset.sum_bij (fun nd _ => (nd.2, nd.1 / nd.2)) ?_ ?_ ?_ ?_
  · intro nd hnd
    obtain ⟨n, d⟩ := nd
    obtain ⟨hnR, hd⟩ := Finset.mem_sigma.mp hnd
    obtain ⟨hnS, hy⟩ := Finset.mem_filter.mp hnR
    obtain ⟨hnRange, hMod⟩ := Finset.mem_filter.mp hnS
    have hnBound := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnRange)
    have ⟨hp, hr, hpY, hrY⟩ := rough_divisor_primes hy (hnBound.trans_lt hCap) hd
    have hdDvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase hd))).1
    have hnPos : 0 < n := by
      have h := Nat.mul_div_cancel' hdDvd
      rw [← h]
      exact Nat.mul_pos hp.pos hr.pos
    have hdBound := (Nat.le_of_dvd hnPos hdDvd).trans hnBound
    have hquotBound := (Nat.div_le_self n d).trans hnBound
    unfold largePrimePairs
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hdBound), Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hquotBound)⟩,
      hp, hr, hpY, hrY, by rwa [Nat.mul_div_cancel' hdDvd], by rwa [Nat.mul_div_cancel' hdDvd]⟩
  · intro nd hnd st hst hEq
    obtain ⟨n, d⟩ := nd
    obtain ⟨m, c⟩ := st
    have hdDvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_sigma.mp hnd).2))).1
    have hcDvd : c ∣ m := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_sigma.mp hst).2))).1
    have hD : d = c := congrArg Prod.fst hEq
    have hRest : n / d = m / c := congrArg Prod.snd hEq
    have hN : n = m := (Nat.mul_div_cancel' hdDvd).symm.trans
      ((congrArg₂ Nat.mul hD hRest).trans (Nat.mul_div_cancel' hcDvd))
    subst c
    subst m
    rfl
  · intro uv hUV
    obtain ⟨u, v⟩ := uv
    obtain ⟨_, hu, hv, huY, hvY, hBound, hMod⟩ := Finset.mem_filter.mp hUV
    have hRatio : u * v / u = v := Nat.mul_div_cancel_left v hu.pos
    have hn : u * v ≠ 0 := (Nat.mul_pos hu.pos hv.pos).ne'
    have huNe : u ≠ u * v := by
      have := Nat.mul_lt_mul_of_pos_left hv.one_lt hu.pos
      omega
    refine ⟨⟨u * v, u⟩, ?_, by simp [hRatio]⟩
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hBound), hMod⟩, rough_of_two_primes hu hv huY hvY⟩, ?_⟩
    exact Finset.mem_erase.mpr ⟨hu.ne_one, Finset.mem_erase.mpr
      ⟨huNe, Nat.mem_divisors.mpr ⟨dvd_mul_right u v, hn⟩⟩⟩
  · intro nd hnd
    rfl

#print axioms GoldbachRoughPairs.progression_split
#print axioms GoldbachRoughPairs.pairWeight_sum_eq

end GoldbachRoughPairs
