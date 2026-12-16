import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset

namespace GoldbachProgressionSieve

def blockProduct (step : ℕ) : ℕ → ℕ → ℕ
  | 0, first => first
  | depth + 1, first =>
    blockProduct step depth first * blockProduct step depth (first + step * 2 ^ depth)

theorem blockProduct_spec (step depth first : ℕ) :
    blockProduct step depth first = ∏ i ∈ range (2 ^ depth), (first + step * i) := by
  induction depth generalizing first with
  | zero => simp [blockProduct]
  | succ depth ih =>
    rw [blockProduct, ih, ih, pow_succ, Nat.mul_two, prod_range_add]
    congr 1
    apply prod_congr rfl
    intro j _
    ring

def contribution (n modulus : ℕ) : ℕ := if n.Coprime modulus then 1 else 0

private theorem contribution_reduce {n modulus block : ℕ} (h : n ∣ block) :
    contribution n (modulus % block) = contribution n modulus := by
  have hg : n.gcd (modulus % block) = n.gcd modulus := by
    rw [Nat.gcd_rec n (modulus % block), Nat.gcd_rec n modulus, Nat.mod_mod_of_dvd _ h]
  simp only [contribution, Nat.Coprime, hg]

def blockCount (step : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, first, modulus => contribution first modulus
  | depth + 1, first, modulus =>
    let midpoint := first + step * 2 ^ depth
    let left := modulus % blockProduct step depth first
    let right := modulus % blockProduct step depth midpoint
    blockCount step depth first left + blockCount step depth midpoint right

theorem blockCount_spec (step depth first modulus : ℕ) :
    blockCount step depth first modulus =
      ∑ i ∈ range (2 ^ depth), contribution (first + step * i) modulus := by
  induction depth generalizing first modulus with
  | zero => simp [blockCount]
  | succ depth ih =>
    have hKeep (start : ℕ) :
        (∑ i ∈ range (2 ^ depth), contribution (start + step * i)
          (modulus % blockProduct step depth start)) =
        ∑ i ∈ range (2 ^ depth), contribution (start + step * i) modulus := by
      apply sum_congr rfl
      intro i hi
      apply contribution_reduce
      rw [blockProduct_spec]
      exact dvd_prod_of_mem (fun j => start + step * j) hi
    rw [blockCount, ih, ih, hKeep, hKeep, pow_succ, Nat.mul_two, sum_range_add]
    congr 1
    apply sum_congr rfl
    intro j _
    congr 1
    ring

theorem prime_iff_coprime_factorial {n cutoff : ℕ} (hStart : 1 < n)
    (hLower : cutoff < n) (hUpper : n ≤ cutoff ^ 2) :
    n.Prime ↔ n.Coprime cutoff.factorial := by
  constructor
  · intro hp
    apply hp.coprime_iff_not_dvd.mpr
    rw [hp.dvd_factorial]
    exact hLower.not_ge
  · intro cop
    by_contra hComposite
    have hLeast : n.minFac ≤ cutoff := by
      have hSq := Nat.minFac_sq_le_self (by omega) hComposite
      nlinarith
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hDvd : n.minFac ∣ cutoff.factorial := hp.dvd_factorial.mpr hLeast
    exact hp.not_dvd_one (cop ▸ Nat.dvd_gcd (Nat.minFac_dvd n) hDvd)

def primeCount (step depth first : ℕ) : ℕ :=
  ((range (2 ^ depth)).filter (fun i => (first + step * i).Prime)).card

theorem primeCount_spec (step depth first k : ℕ) (hStart : 1 < first)
    (hLower : 2 ^ k < first) (hUpper : first + step * (2 ^ depth - 1) ≤ (2 ^ k) ^ 2) :
    primeCount step depth first = blockCount step depth first (blockProduct 1 k 1) := by
  have hProduct : blockProduct 1 k 1 = (2 ^ k).factorial := by
    rw [blockProduct_spec]
    simpa only [one_mul, Nat.add_comm 1] using prod_range_add_one_eq_factorial (2 ^ k)
  rw [blockCount_spec, hProduct]
  unfold primeCount
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro i hi
  have hIndex : i ≤ 2 ^ depth - 1 := by have := mem_range.mp hi; omega
  have hTop : first + step * i ≤ (2 ^ k) ^ 2 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left step hIndex) _).trans hUpper
  unfold contribution
  simp only [prime_iff_coprime_factorial (by omega : 1 < first + step * i)
    (by omega : 2 ^ k < first + step * i) hTop]

def packedBlock (radix step : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, first, modulus => (contribution first modulus, 0)
  | depth + 1, first, modulus =>
    let half := 2 ^ depth
    let mid := first + step * half
    let lo := packedBlock radix step depth first (modulus % blockProduct step depth first)
    let hi := packedBlock radix step depth mid (modulus % blockProduct step depth mid)
    let place := radix ^ half
    (lo.1 + place * hi.1, lo.2 + place * (hi.2 + half * hi.1))

theorem packedBlock_spec (radix step depth first modulus : ℕ) :
    (packedBlock radix step depth first modulus).1 =
        ∑ i ∈ range (2 ^ depth), radix ^ i * contribution (first + step * i) modulus ∧
    (packedBlock radix step depth first modulus).2 =
        ∑ i ∈ range (2 ^ depth), radix ^ i * i * contribution (first + step * i) modulus := by
  induction depth generalizing first modulus with
  | zero => simp [packedBlock]
  | succ depth ih =>
    let half := 2 ^ depth
    have hKeep (start : ℕ) {i : ℕ} (hi : i ∈ range half) :
        contribution (start + step * i) (modulus % blockProduct step depth start) =
          contribution (start + step * i) modulus := by
      apply contribution_reduce
      rw [blockProduct_spec]
      exact dvd_prod_of_mem (fun j => start + step * j) hi
    have hCount (start : ℕ) :
        (packedBlock radix step depth start (modulus % blockProduct step depth start)).1 =
          ∑ i ∈ range half, radix ^ i * contribution (start + step * i) modulus := by
      rw [(ih start (modulus % blockProduct step depth start)).1]
      exact sum_congr rfl (fun _ hi => by rw [hKeep start hi])
    have hOffset (start : ℕ) :
        (packedBlock radix step depth start (modulus % blockProduct step depth start)).2 =
          ∑ i ∈ range half, radix ^ i * i * contribution (start + step * i) modulus := by
      rw [(ih start (modulus % blockProduct step depth start)).2]
      exact sum_congr rfl (fun _ hi => by rw [hKeep start hi])
    simp only [packedBlock]
    change (_ = ∑ i ∈ range (half * 2), _) ∧ (_ = ∑ i ∈ range (half * 2), _)
    rw [Nat.mul_two, sum_range_add, sum_range_add, hCount, hCount, hOffset, hOffset]
    constructor
    · congr 1
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_add, show first + step * (half + i) = first + step * half + step * i by ring]
      ring
    · congr 1
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [pow_add, show first + step * (half + i) = first + step * half + step * i by ring]
      ring

private theorem fold_power {radix q : ℕ} (hr : 1 ≤ radix) (i : ℕ) :
    radix ^ i ≡ radix ^ (i % q) [MOD radix ^ q - 1] := by
  have hPower : 1 ≤ radix ^ q := Nat.one_le_pow q radix hr
  have hPeriod : radix ^ q ≡ 1 [MOD radix ^ q - 1] := by
    have h : radix ^ q - 1 ≡ 0 [MOD radix ^ q - 1] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    simpa only [Nat.sub_add_cancel hPower, zero_add] using h.add_right 1
  calc
    radix ^ i = radix ^ (i % q) * (radix ^ q) ^ (i / q) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ radix ^ (i % q) * 1 ^ (i / q) [MOD radix ^ q - 1] :=
      (hPeriod.pow (i / q)).mul_left _
    _ = radix ^ (i % q) := by simp

theorem packedBlock_fold_count {radix : ℕ} (hr : 1 ≤ radix) (step depth first modulus q : ℕ) :
    (packedBlock radix step depth first modulus).1 ≡
      (∑ i ∈ range (2 ^ depth), radix ^ (i % q) * contribution (first + step * i) modulus)
        [MOD radix ^ q - 1] := by
  rw [(packedBlock_spec radix step depth first modulus).1]
  exact Nat.ModEq.sum (fun i _ => (fold_power (q := q) hr i).mul_right _)

theorem packedBlock_fold_offset {radix : ℕ} (hr : 1 ≤ radix) (step depth first modulus q : ℕ) :
    (packedBlock radix step depth first modulus).2 ≡
      (∑ i ∈ range (2 ^ depth), radix ^ (i % q) * i * contribution (first + step * i) modulus)
        [MOD radix ^ q - 1] := by
  rw [(packedBlock_spec radix step depth first modulus).2]
  exact Nat.ModEq.sum (fun i _ => ((fold_power (q := q) hr i).mul_right _).mul_right _)

def histogram (q a : ℕ) (s : Finset ℕ) (weight : ℕ → ℕ) : ℕ :=
  ∑ i ∈ s.filter (fun i => i % q = a), weight i

private theorem radixSum_le {radix q : ℕ} (digit : ℕ → ℕ)
    (cap : ∀ a < q, digit a + 1 ≤ radix) :
    (∑ a ∈ range q, radix ^ a * digit a) + 1 ≤ radix ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have pref := ih (fun a ha => cap a (by omega))
    have last := Nat.mul_le_mul_left (radix ^ q) (cap q (by omega))
    rw [Nat.mul_add, Nat.mul_one] at last
    rw [sum_range_succ, pow_succ]
    omega

theorem fold_histogram_exact {radix q : ℕ} (hq : 0 < q) (hr : 2 ≤ radix)
    (s : Finset ℕ) (weight : ℕ → ℕ)
    (cap : ∀ a < q, histogram q a s weight + 2 ≤ radix) :
    (∑ i ∈ s, radix ^ i * weight i) % (radix ^ q - 1) =
      ∑ a ∈ range q, radix ^ a * histogram q a s weight := by
  have hFold : (∑ i ∈ s, radix ^ i * weight i) ≡
      (∑ i ∈ s, radix ^ (i % q) * weight i) [MOD radix ^ q - 1] :=
    Nat.ModEq.sum (fun i _ => (fold_power (q := q) (by omega) i).mul_right _)
  have hSum : (∑ a ∈ range q, radix ^ a * histogram q a s weight) =
      ∑ i ∈ s, radix ^ (i % q) * weight i := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun i (_ : i ∈ s) => mem_range.mpr (Nat.mod_lt i hq))
      (fun i => radix ^ (i % q) * weight i)]
    apply Finset.sum_congr rfl
    intro a _
    unfold histogram
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  have hSize : (∑ a ∈ range q, radix ^ a * histogram q a s weight) < radix ^ q - 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    simp only [Nat.succ_eq_add_one] at cap ⊢
    have hPrior := radixSum_le (q := k) (radix := radix) (fun a => histogram (k + 1) a s weight)
      (fun a ha => by have := cap a (by omega); omega)
    have hLast := Nat.mul_le_mul_left (radix ^ k) (cap k (by omega))
    have hPower : 1 ≤ radix ^ k := Nat.one_le_pow k radix (by omega)
    rw [Nat.mul_add, Nat.mul_two] at hLast
    rw [sum_range_succ, pow_succ]
    omega
  rw [← hSum] at hFold
  unfold Nat.ModEq at hFold
  exact hFold.trans (Nat.mod_eq_of_lt hSize)

#print axioms GoldbachProgressionSieve.packedBlock_fold_count
#print axioms GoldbachProgressionSieve.packedBlock_fold_offset
#print axioms GoldbachProgressionSieve.fold_histogram_exact

end GoldbachProgressionSieve

