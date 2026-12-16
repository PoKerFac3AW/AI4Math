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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem firstCellArithmetic :
    let factorial := blockProduct 1 19 1
    (blockCount 4 10 100000000001 factorial, blockCount 4 10 100000000003 factorial) =
      (79, 89) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem firstCell : primeCount 4 10 100000000001 = 79 ∧ primeCount 4 10 100000000003 = 89 := by
  constructor
  · exact (primeCount_spec 4 10 100000000001 19 (by decide) (by decide) (by decide)).trans
      (congrArg (fun pair : ℕ × ℕ => pair.1) firstCellArithmetic)
  · exact (primeCount_spec 4 10 100000000003 19 (by decide) (by decide) (by decide)).trans
      (congrArg (fun pair : ℕ × ℕ => pair.2) firstCellArithmetic)

private def rootFloor (i : Fin 35) : ℕ :=
  ([316227, 4641, 562, 158, 68, 37, 23, 16, 12, 10, 8, 7, 6, 5, 4, 4, 4,
    3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] : List ℕ).getD i.val 0

private theorem rootFloor_check : ∀ i : Fin 35,
    rootFloor i ^ (i.val + 2) ≤ 100000000000 ∧
      100000004096 < (rootFloor i + 1) ^ (i.val + 2) := by decide +kernel

theorem firstCell_no_proper_power {p e : ℕ} (hp : 2 ≤ p) (he : 2 ≤ e)
    (hLo : 100000000000 < p ^ e) (hHi : p ^ e ≤ 100000004096) : False := by
  have hSmall : e < 37 := by
    by_contra! hLarge
    have h := (Nat.pow_le_pow_right (by decide : 0 < 2) hLarge).trans (Nat.pow_le_pow_left hp e)
    exact (by decide : ¬ (2 : ℕ) ^ 37 ≤ 100000004096) (h.trans hHi)
  let i : Fin 35 := ⟨e - 2, by omega⟩
  have heq : i.val + 2 = e := by dsimp [i]; omega
  obtain ⟨hRootLo, hRootHi⟩ := rootFloor_check i
  rw [heq] at hRootLo hRootHi
  by_cases h : p ≤ rootFloor i
  · exact (not_le_of_gt hLo) ((Nat.pow_le_pow_left h e).trans hRootLo)
  · exact (not_le_of_gt hRootHi) ((Nat.pow_le_pow_left (by omega : rootFloor i + 1 ≤ p) e).trans hHi)

def firstCellPrimes (a : ℕ) : Finset ℕ :=
  (Ioc 100000000000 100000004096).filter (fun k => k % 4 = a ∧ k.Prime)

theorem firstCell_card (a : ℕ) (ha : 0 < a) (ha' : a < 4) :
    primeCount 4 10 (100000000000 + a) = (firstCellPrimes a).card := by
  unfold primeCount firstCellPrimes
  rw [show (2 : ℕ) ^ 10 = 1024 by decide]
  apply Finset.card_bij (fun i _ => 100000000000 + a + 4 * i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, by omega, hi.2⟩
  · intro i _ j _ hij
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    refine ⟨(p - 100000000000) / 4, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    convert hp.2.2 using 1
    omega

noncomputable def firstCellMangoldt (a : ℕ) : ℝ :=
  ∑ n ∈ (Ioc 100000000000 100000004096).filter (fun n => n % 4 = a),
    ArithmeticFunction.vonMangoldt n

theorem firstCell_weighted (a : ℕ) :
    ((firstCellPrimes a).card : ℝ) * Real.log 100000000000 ≤ firstCellMangoldt a ∧
      firstCellMangoldt a ≤ ((firstCellPrimes a).card : ℝ) * Real.log 100000004096 := by
  have hSum : firstCellMangoldt a = ∑ n ∈ firstCellPrimes a, Real.log (n : ℝ) := by
    unfold firstCellMangoldt firstCellPrimes
    rw [← Finset.filter_filter]
    calc
      _ = ∑ n ∈ ((Ioc 100000000000 100000004096).filter (fun n => n % 4 = a)).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt n := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro n hn hNot
        obtain ⟨hnRange, _⟩ := Finset.mem_filter.mp hn
        obtain ⟨hLo, hHi⟩ := Finset.mem_Ioc.mp hnRange
        have hnNotPrime : ¬ n.Prime := fun h => hNot (Finset.mem_filter.mpr ⟨hn, h⟩)
        apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
        intro hPower
        obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff n).mp hPower
        by_cases hOne : e = 1
        · exact hnNotPrime (by simpa [hOne] using hp)
        · exact firstCell_no_proper_power hp.two_le (by omega) hLo hHi
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n hn
        exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2
  rw [hSum]
  simp only [← nsmul_eq_mul, ← Finset.sum_const]
  constructor
  · apply Finset.sum_le_sum
    intro n hn
    exact Real.log_le_log (by norm_num) (by
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1.le)
  · apply Finset.sum_le_sum
    intro n hn
    have hnBounds := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hPos : 0 < n := by omega
    exact Real.log_le_log (by exact_mod_cast hPos) (by exact_mod_cast hnBounds.2)

theorem firstCell_weighted_explicit :
    (79 * Real.log 100000000000 ≤ firstCellMangoldt 1 ∧
      firstCellMangoldt 1 ≤ 79 * Real.log 100000004096) ∧
    (89 * Real.log 100000000000 ≤ firstCellMangoldt 3 ∧
      firstCellMangoldt 3 ≤ 89 * Real.log 100000004096) := by
  have h1 : (firstCellPrimes 1).card = 79 :=
    (firstCell_card 1 (by decide) (by decide)).symm.trans firstCell.1
  have h3 : (firstCellPrimes 3).card = 89 :=
    (firstCell_card 3 (by decide) (by decide)).symm.trans firstCell.2
  have hr1 := firstCell_weighted 1
  have hr3 := firstCell_weighted 3
  rw [h1] at hr1
  rw [h3] at hr3
  norm_num at hr1 hr3
  exact ⟨hr1, hr3⟩

#print axioms GoldbachProgressionSieve.firstCell
#print axioms GoldbachProgressionSieve.firstCell_weighted
#print axioms GoldbachProgressionSieve.firstCell_weighted_explicit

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

def primeIndicator (n : ℕ) : ℕ := if n.Prime then 1 else 0

theorem packedPrimes_spec (radix step depth first k : ℕ) (hStart : 1 < first)
    (hLower : 2 ^ k < first) (hUpper : first + step * (2 ^ depth - 1) ≤ (2 ^ k) ^ 2) :
    let packed := packedBlock radix step depth first (blockProduct 1 k 1)
    packed.1 = (∑ i ∈ range (2 ^ depth), radix ^ i * primeIndicator (first + step * i)) ∧
    packed.2 = (∑ i ∈ range (2 ^ depth), radix ^ i * i * primeIndicator (first + step * i)) := by
  intro packed
  have hProduct : blockProduct 1 k 1 = (2 ^ k).factorial := by
    rw [blockProduct_spec]
    simpa only [one_mul, Nat.add_comm 1] using prod_range_add_one_eq_factorial (2 ^ k)
  have atIndex (i : ℕ) (hi : i ∈ range (2 ^ depth)) :
      contribution (first + step * i) (blockProduct 1 k 1) = primeIndicator (first + step * i) := by
    have hIndex : i ≤ 2 ^ depth - 1 := by have := mem_range.mp hi; omega
    have hTop := (Nat.add_le_add_left (Nat.mul_le_mul_left step hIndex) first).trans hUpper
    simp only [contribution, primeIndicator, hProduct,
      prime_iff_coprime_factorial (by omega : 1 < first + step * i)
        (by omega : 2 ^ k < first + step * i) hTop]
  obtain ⟨h0, h1⟩ := packedBlock_spec radix step depth first (blockProduct 1 k 1)
  exact ⟨h0.trans (sum_congr rfl (fun i hi => by rw [atIndex i hi])),
    h1.trans (sum_congr rfl (fun i hi => by rw [atIndex i hi]))⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem packedFirstCell_fold24 :
    let packed := packedBlock (2 ^ 26) 1 12 100000000001 (blockProduct 1 19 1)
    (packed.1 % ((2 ^ 26) ^ 24 - 1), packed.2 % ((2 ^ 26) ^ 24 - 1)) =
      (0x14000000000001a000000000000000000000000190000000000015000000000000000000000000100000000000016000000000000000000000000100000000000016,
      0x9190000000000b0640000000000000000000000ce1e000000000d29c000000000000000000000078e0000000000945c00000000000000000000005d38000000000a4e8) := by
  decide +kernel

#print axioms GoldbachProgressionSieve.packedBlock_fold_count
#print axioms GoldbachProgressionSieve.packedBlock_fold_offset
#print axioms GoldbachProgressionSieve.fold_histogram_exact
#print axioms GoldbachProgressionSieve.packedPrimes_spec
#print axioms GoldbachProgressionSieve.packedFirstCell_fold24

end GoldbachProgressionSieve
