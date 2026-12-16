import RoughFifthShortError

open Finset

namespace RoughFifthSwitch

/-- Normalize the weight of the third factor and retain the actual
prime indicator on the reflected side. -/
noncomputable def reflectedPrimeWeightedBox (N : ℕ) (cut : ℕ → ℕ → Prop) : ℝ :=
  ∑ uv ∈ switchPairs N cut, ∑ w ∈ rowIntegers N (uv.1*uv.2),
    normalizedMangoldt w * primeIndicator (N-uv.1*uv.2*w)

noncomputable def divisorPrimeBlock (N : ℕ) (cut : ℕ → ℕ → Prop)
    (keep : ℕ → ℕ → Prop) : ℝ := by
  classical
  exact ∑ uv ∈ switchPairs N cut, ∑ w ∈ rowIntegers N (uv.1*uv.2),
    (∑ d ∈ w.divisors.filter (fun d => keep (uv.1*uv.2) d), mangoldtDivisorWeight w d) *
      primeIndicator (N-uv.1*uv.2*w)

theorem reflectedPrimeWeightedBox_eq_divisor_blocks (N D : ℕ) (cut : ℕ → ℕ → Prop) :
    reflectedPrimeWeightedBox N cut = divisorPrimeBlock N cut (fun a d => a*d ≤ D) +
      divisorPrimeBlock N cut (fun a d => D < a*d) := by
  classical
  unfold reflectedPrimeWeightedBox divisorPrimeBlock
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro uv _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [← add_mul, normalizedMangoldt_eq_divisor_sum]
  congr 1
  simpa only [not_le] using
    (sum_filter_add_sum_filter_not w.divisors
      (fun d => uv.1*uv.2*d ≤ D) (mangoldtDivisorWeight w)).symm

private theorem short_divisor_swap (N D a : ℕ) (ha : 0 < a) (F : ℕ → ℕ → ℝ) :
    (∑ w ∈ rowIntegers N a,
      ∑ d ∈ w.divisors.filter (fun d => a*d ≤ D), F w d) =
      ∑ d ∈ (Icc 1 D).filter (fun d => a*d ≤ D),
        ∑ w ∈ (rowIntegers N a).filter (fun w => d ∣ w), F w d := by
  classical
  let W := rowIntegers N a
  let S := Icc 1 D
  have hSet {w : ℕ} (hw : w ∈ W) :
      w.divisors.filter (fun d => a*d ≤ D) = S.filter (fun d => d ∣ w ∧ a*d ≤ D) := by
    have hw0 : 0 < w := (Nat.succ_le_succ (Nat.zero_le _)).trans (mem_Icc.mp hw).1
    ext d
    simp only [mem_filter, Nat.mem_divisors, S, mem_Icc]
    constructor
    · rintro ⟨⟨hDvd, _⟩, hMod⟩
      have hd : 0 < d := Nat.pos_of_dvd_of_pos hDvd hw0
      exact ⟨⟨hd, (Nat.le_mul_of_pos_left _ ha).trans hMod⟩, hDvd, hMod⟩
    · rintro ⟨_, hDvd, hMod⟩
      exact ⟨⟨hDvd, hw0.ne'⟩, hMod⟩
  calc
    _ = ∑ w ∈ W, ∑ d ∈ S, if d ∣ w ∧ a*d ≤ D then F w d else 0 := by
      apply sum_congr rfl
      intro w hw
      rw [hSet hw, sum_filter]
    _ = ∑ d ∈ S, ∑ w ∈ W, if d ∣ w ∧ a*d ≤ D then F w d else 0 := sum_comm
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd : a*d ≤ D <;> simp [hd, W, sum_filter]

private theorem switchPair_pos {N : ℕ} {cut : ℕ → ℕ → Prop} {uv : ℕ × ℕ}
    (huv : uv ∈ switchPairs N cut) : 0 < uv.1*uv.2 := by
  classical
  obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp huv).1
  exact Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos

/-- The short progression sum is exactly the short divisor block of the
mixed box. Non-reduced moduli contribute zero because the reflected
factor here has its true prime indicator. -/
theorem divisorPrimeBlock_short_eq (N D : ℕ) (cut : ℕ → ℕ → Prop)
    (hN : 10 ≤ N) (hD : D^2 ≤ N) :
    divisorPrimeBlock N cut (fun a d => a*d ≤ D) = shortPrimeActual N D cut := by
  classical
  unfold divisorPrimeBlock shortPrimeActual shortDivisorRows
  rw [sum_filter]
  change _ = ∑ row ∈ (switchPairs N cut) ×ˢ (Icc 1 D),
    if switchModulus row ≤ D ∧ (switchModulus row).Coprime N then
      (ArithmeticFunction.moebius row.2 : ℝ) *
        ∑ p ∈ reflectedProgression N (switchModulus row),
          shortPrimeWeight N (row.1.1*row.1.2) row.2 p * primeLogWeight p
    else 0
  rw [sum_product]
  apply sum_congr rfl
  intro uv huv
  let a := uv.1*uv.2
  have ha : 0 < a := switchPair_pos huv
  let F := fun w d : ℕ => mangoldtDivisorWeight w d * primeIndicator (N-a*w)
  let G := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) *
    ∑ p ∈ reflectedProgression N (a*d), shortPrimeWeight N a d p * primeLogWeight p
  simp_rw [sum_mul]
  change (∑ w ∈ rowIntegers N a, ∑ d ∈ w.divisors.filter (fun d => a*d ≤ D), F w d) =
    ∑ d ∈ Icc 1 D, if a*d ≤ D ∧ (a*d).Coprime N then G d else 0
  rw [short_divisor_swap N D a ha F, sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases hshort : a*d ≤ D
  · have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hlev := (Nat.pow_le_pow_left hshort 2).trans hD
    have hEq := short_prime_divisor_row N a d hN ha hd0 hlev
    change (∑ w ∈ (rowIntegers N a).filter (fun w => d ∣ w), F w d) = G d at hEq
    by_cases hcop : (a*d).Coprime N
    · rw [if_pos hshort, if_pos ⟨hshort, hcop⟩]
      exact hEq
    · have hzero : G d = 0 := by
        dsimp only [G]
        rw [sum_eq_zero, mul_zero]
        intro p hp
        have hn := reflectedProgression_no_prime hN (Nat.mul_pos ha hd0) hlev hcop hp
        simp [primeLogWeight, hn]
      rw [if_pos hshort, if_neg (fun h => hcop h.2), hEq, hzero]
  · rw [if_neg hshort, if_neg (fun h => hshort h.1)]

private theorem primeIndicator_nonneg (n : ℕ) : 0 ≤ primeIndicator n := by
  unfold primeIndicator
  split <;> norm_num

/-- The one-sided normalization lies between the true prime count and
the doubly normalized box. Use the existing error budget for the latter. -/
theorem reflectedPrimeWeightedBox_sandwich (N : ℕ) (cut : ℕ → ℕ → Prop)
    (hN : 32 ≤ N) (hcut : ∀ u a, cut u a → N < u^5 ∧ a^2 ≤ N) :
    (∑ t ∈ switchBox N cut, primeIndicator (reflected N t)) ≤ reflectedPrimeWeightedBox N cut ∧
      reflectedPrimeWeightedBox N cut ≤ weightedBox N cut := by
  classical
  constructor
  · rw [sum_switchBox_eq_rows N cut hN hcut]
    unfold reflectedPrimeWeightedBox
    apply sum_le_sum
    intro uv _
    change (∑ w ∈ (rowIntegers N (uv.1*uv.2)).filter Nat.Prime,
      primeIndicator (N-uv.1*uv.2*w)) ≤ _
    rw [sum_filter]
    apply sum_le_sum
    intro w _
    have h := mul_le_mul_of_nonneg_right (sub_nonneg.mp (normalized_error w).1)
      (primeIndicator_nonneg (N-uv.1*uv.2*w))
    by_cases hp : w.Prime <;> simpa [primeIndicator, hp] using h
  · unfold reflectedPrimeWeightedBox weightedBox
    apply sum_le_sum
    intro uv _
    apply sum_le_sum
    intro w _
    have hw := (primeIndicator_nonneg w).trans (sub_nonneg.mp (normalized_error w).1)
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (normalized_error _).1) hw

#print axioms short_divisor_swap
#print axioms divisorPrimeBlock_short_eq
#print axioms reflectedPrimeWeightedBox_sandwich

end RoughFifthSwitch
