import Mathlib
open Finset
namespace BlueSparseDeletion
noncomputable section

theorem avoid (S B : Finset ℕ) :
   (S.powerset.filter fun T => Disjoint T B) = (S \ B).powerset := by
  ext T
  simp only [mem_filter, mem_powerset, disjoint_left]
  constructor
  · rintro ⟨h, g⟩ p hp
    exact mem_sdiff.mpr ⟨h hp, g hp⟩
  · intro h
    exact ⟨fun _ hp => (mem_sdiff.mp (h hp)).1, fun _ hp => (mem_sdiff.mp (h hp)).2⟩

theorem average (S : Finset ℕ) (w : ℕ → ℝ) :
   (∑ T ∈ S.powerset, ∏ p ∈ T, (1 - w p)) =
     (2:ℝ)^S.card * ∏ p ∈ S, (1 - w p/2) := by
  rw [← prod_one_add, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun p _ => by ring

/-- A deterministic finite version of the random deletion step.  Each
input has at most r bad primes in S.  Any majorization for every
sieved subset yields the stated unrestricted weighted bound. -/
theorem sparse (S I : Finset ℕ) (B : ℕ → Finset ℕ) (r : ℕ)
    (f w : ℕ → ℝ) (C : ℝ) (hf : ∀ n ∈ I, 0 ≤ f n)
    (hB : ∀ n ∈ I, B n ⊆ S) (hr : ∀ n ∈ I, (B n).card ≤ r)
    (hs : ∀ T ∈ S.powerset,
      (∑ n ∈ I, if Disjoint T (B n) then f n else 0) ≤ C * ∏ p ∈ T, (1 - w p)) :
    (∑ n ∈ I, f n) ≤ (2:ℝ)^r * C * ∏ p ∈ S, (1 - w p/2) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^S.card by positivity)
  calc
    _ ≤ (2:ℝ)^r * ∑ T ∈ S.powerset, ∑ n ∈ I,
        if Disjoint T (B n) then f n else 0 := by
      rw [sum_comm, mul_sum, mul_sum]
      apply sum_le_sum
      intro n hn
      rw [← sum_filter, avoid, sum_const, card_powerset, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← pow_add]
      apply mul_le_mul_of_nonneg_right _ (hf n hn)
      apply pow_le_pow_right₀ (by norm_num)
      have h := card_sdiff_add_card_eq_card (hB n hn)
      have h' := hr n hn
      omega
    _ ≤ (2:ℝ)^r * ∑ T ∈ S.powerset, C * ∏ p ∈ T, (1 - w p) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hs) (by positivity)
    _ = _ := by rw [← mul_sum, average]; ring

#print axioms sparse
end
end BlueSparseDeletion
