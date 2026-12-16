import BlueAHProbe
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

open Finset
namespace BlueResonance
noncomputable section

/-- Finite sampling of a nonnegative summable kernel along an injection. -/
theorem sampled_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℤ)
    (f : ℤ → ℝ) (hf : Summable f) (hn : ∀ z, 0 ≤ f z)
    (hg : Set.InjOn g s) : (∑ t ∈ s, f (g t)) ≤ ∑' z, f z := by
  classical
  rw [← sum_image hg]
  exact hf.sum_le_tsum _ (fun z _ => hn z)

/-- The second moment of a geometric kernel on the integer line is summable. -/
theorem geometric_moments {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) :
    Summable (fun z : ℤ => q ^ z.natAbs) ∧
    Summable (fun z : ℤ => (z : ℝ)^2 * q ^ z.natAbs) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hql
  have h0 := summable_geometric_of_norm_lt_one hnorm
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  constructor
  · apply Summable.of_nat_of_neg
    · simpa using h0
    · simpa using h0
  · apply Summable.of_nat_of_neg
    · simpa using h2
    · simpa using h2

/-- Quadratic height weights are controlled by distance to the resonance line. -/
theorem height_square_le (j : ℤ) (k t : ℕ) :
    2 * (k : ℝ)^2 * (t : ℝ)^2 ≤
      (j : ℝ)^2 + ((j - 2 * (k : ℤ) * (t : ℤ) : ℤ) : ℝ)^2 := by
  push_cast
  nlinarith [sq_nonneg ((j : ℝ) - (k : ℝ) * (t : ℝ))]

/-- A single family of resonance peaks has a summable height budget. -/
theorem resonance_row (s : Finset ℕ) (j : ℤ) (k : ℕ) (hk : 0 < k)
    (K : ℤ → ℝ) (hn : ∀ z, 0 ≤ K z)
    (h0 : Summable K) (h2 : Summable (fun z : ℤ => (z : ℝ)^2 * K z)) :
    (∑ t ∈ s, (t : ℝ)^2 * K (j - 2 * (k : ℤ) * (t : ℤ))) ≤
      ((j : ℝ)^2 * (∑' z, K z) +
        (∑' z : ℤ, (z : ℝ)^2 * K z)) / (2 * (k : ℝ)^2) := by
  let g : ℕ → ℤ := fun t => j - 2 * (k : ℤ) * (t : ℤ)
  have hi : Set.InjOn g s := by
    intro a ha b hb hab
    dsimp [g] at hab
    have hkz : (k : ℤ) ≠ 0 := by omega
    have hz : (a : ℤ) = (b : ℤ) := by nlinarith
    exact_mod_cast hz
  have hb0 := sampled_sum_le s g K h0 hn hi
  have hb2 := sampled_sum_le s g (fun z : ℤ => (z : ℝ)^2 * K z) h2
    (fun z => mul_nonneg (sq_nonneg _) (hn z)) hi
  have hp : 0 < 2 * (k : ℝ)^2 := by positivity
  calc
    _ ≤ ∑ t ∈ s, ((j : ℝ)^2 * K (g t) + (g t : ℝ)^2 * K (g t)) /
        (2 * (k : ℝ)^2) := by
      apply sum_le_sum
      intro t ht
      apply (le_div_iff₀ hp).mpr
      have hm := mul_le_mul_of_nonneg_right (height_square_le j k t) (hn (g t))
      dsimp [g]
      nlinarith
    _ = ((j : ℝ)^2 * (∑ t ∈ s, K (g t)) +
        (∑ t ∈ s, (g t : ℝ)^2 * K (g t))) / (2 * (k : ℝ)^2) := by
      rw [← sum_div, sum_add_distrib, ← mul_sum]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hp.le
      exact add_le_add (mul_le_mul_of_nonneg_left hb0 (sq_nonneg _)) hb2

/-- Summing all positive resonance families still costs only a quadratic budget. -/
theorem resonance_budget (s : Finset ℕ) (j : ℤ) (m : ℕ)
    (K : ℤ → ℝ) (hn : ∀ z, 0 ≤ K z)
    (h0 : Summable K) (h2 : Summable (fun z : ℤ => (z : ℝ)^2 * K z)) :
    (∑ k ∈ Ioo 0 m, ∑ t ∈ s, (t : ℝ)^2 * K (j - 2 * (k : ℤ) * (t : ℤ))) ≤
      (j : ℝ)^2 * (∑' z, K z) + (∑' z : ℤ, (z : ℝ)^2 * K z) := by
  let B := (j : ℝ)^2 * (∑' z, K z) + (∑' z : ℤ, (z : ℝ)^2 * K z)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (tsum_nonneg hn))
      (tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (hn z))
  calc
    _ ≤ ∑ k ∈ Ioo 0 m, B / (2 * (k : ℝ)^2) := by
      apply sum_le_sum
      intro k hk
      exact resonance_row s j k (mem_Ioo.mp hk).1 K hn h0 h2
    _ = (B / 2) * (∑ k ∈ Ioo 0 m, ((k : ℝ)^2)⁻¹) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (B / 2) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 m)
    _ = _ := by dsimp [B]; ring

/-- A geometric peak envelope gives a quadratic budget uniformly in all cutoffs. -/
theorem geometric_budget {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j m : ℕ) (s : Finset ℕ),
      (∑ t ∈ s, ∑ k ∈ Ioo 0 m,
        (t : ℝ)^2 * q ^ (Int.natAbs ((j : ℤ) - 2 * (k : ℤ) * (t : ℤ)))) ≤
        C * (j + 1 : ℝ)^2 := by
  let K : ℤ → ℝ := fun z => q ^ z.natAbs
  obtain ⟨h0, h2⟩ := geometric_moments hq hql
  have hn : ∀ z, 0 ≤ K z := fun z => pow_nonneg hq _
  let A : ℝ := ∑' z, K z
  let B : ℝ := ∑' z : ℤ, (z : ℝ)^2 * K z
  have hA : 0 ≤ A := tsum_nonneg hn
  have hB : 0 ≤ B := tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (hn z)
  refine ⟨A + B + 1, by positivity, ?_⟩
  intro j m s
  have hb := resonance_budget s (j : ℤ) m K hn h0 h2
  rw [sum_comm] at hb
  have hjs : (j : ℝ)^2 ≤ (j + 1 : ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hjs1 : (1 : ℝ) ≤ (j + 1 : ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have ha := mul_le_mul_of_nonneg_left hjs hA
  have hbb := mul_le_mul_of_nonneg_left hjs1 hB
  change _ ≤ (A + B + 1) * (j + 1 : ℝ)^2
  have hb' : (∑ t ∈ s, ∑ k ∈ Ioo 0 m,
      (t : ℝ)^2 * q ^ (Int.natAbs ((j : ℤ) - 2 * (k : ℤ) * (t : ℤ)))) ≤
      (j : ℝ)^2 * A + B := by simpa [K, A, B] using hb
  nlinarith [sq_nonneg (j + 1 : ℝ)]

/-- A baseline plus geometric resonance peaks yields the dyadic quadratic budget. -/
theorem dyadic_budget_of_envelope (F E : ℕ → ℕ → ℝ) (m : ℕ → ℕ)
    (q C R : ℝ) (hq : 0 ≤ q) (hql : q < 1) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (henv : ∀ j t, t ≤ j → F j t ≤ C * ((t : ℝ) +
      ∑ k ∈ Ioo 0 (m j), (t : ℝ)^2 *
        q ^ (Int.natAbs ((j : ℤ) - 2 * (k : ℤ) * (t : ℤ)))) + E j t)
    (herr : ∀ j, (∑ t ∈ range (j + 1), E j t) ≤ R * (j + 1 : ℝ)^2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∑ t ∈ range (j + 1), F j t) ≤ B * (j + 1 : ℝ)^2 := by
  obtain ⟨A, hA, hbudget⟩ := geometric_budget hq hql
  refine ⟨C * (1 + A) + R, by positivity, ?_⟩
  intro j
  have hbase : (∑ t ∈ range (j + 1), (t : ℝ)) ≤ (j + 1 : ℝ)^2 := by
    calc
      _ ≤ ∑ t ∈ range (j + 1), (j + 1 : ℝ) := by
        apply sum_le_sum
        intro t ht
        exact_mod_cast (le_of_lt (mem_range.mp ht))
      _ = _ := by simp [pow_two]; ring
  have hres := hbudget j (m j) (range (j + 1))
  calc
    _ ≤ ∑ t ∈ range (j + 1), (C * ((t : ℝ) +
        ∑ k ∈ Ioo 0 (m j), (t : ℝ)^2 *
          q ^ (Int.natAbs ((j : ℤ) - 2 * (k : ℤ) * (t : ℤ)))) + E j t) :=
      sum_le_sum fun t ht => henv j t (by have := mem_range.mp ht; omega)
    _ = C * ((∑ t ∈ range (j + 1), (t : ℝ)) +
        ∑ t ∈ range (j + 1), ∑ k ∈ Ioo 0 (m j), (t : ℝ)^2 *
          q ^ (Int.natAbs ((j : ℤ) - 2 * (k : ℤ) * (t : ℤ)))) +
        ∑ t ∈ range (j + 1), E j t := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
    _ ≤ C * ((j + 1 : ℝ)^2 + A * (j + 1 : ℝ)^2) +
        R * (j + 1 : ℝ)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hbase hres) hC) (herr j)
    _ = _ := by ring

/-- Shift errors have the inverse-square height weight required by the dyadic criterion. -/
theorem weighted_shift_budget (s : Finset ℕ) (j : ℕ) (k : ℕ → ℕ) (d : ℕ → ℝ)
    (ht : ∀ t ∈ s, 0 < t) (hd : ∀ t ∈ s, 0 ≤ d t)
    (hk : ∀ t ∈ s, k t * t ≤ j) :
    (∑ t ∈ s, (k t : ℝ)^2 * d t) ≤
      (j : ℝ)^2 * (∑ t ∈ s, d t / (t : ℝ)^2) := by
  rw [mul_sum]
  apply sum_le_sum
  intro t hmem
  have htpos := ht t hmem
  have hp : 0 < (t : ℝ)^2 := by positivity
  have hm : (k t : ℝ) * (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast hk t hmem
  have hs : (k t : ℝ)^2 * (t : ℝ)^2 ≤ (j : ℝ)^2 := by
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (k t : ℝ) * (t : ℝ)) hm]
  calc
    _ ≤ ((j : ℝ)^2 * d t) / (t : ℝ)^2 := by
      apply (le_div_iff₀ hp).mpr
      have hh := mul_le_mul_of_nonneg_right hs (hd t hmem)
      nlinarith
    _ = _ := by ring

/-- Folded frequency bounds and a bounded weighted defect imply the target-size budget. -/
theorem dyadic_budget_of_folded_bound (F : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (k : ℕ → ℕ → ℕ) (q C R : ℝ)
    (hq : 0 ≤ q) (hql : q < 1) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hd : ∀ t, 0 ≤ d t)
    (hk : ∀ j t, t ∈ Ioo 0 (j + 1) → 0 < k j t ∧ k j t * t ≤ j)
    (hfold : ∀ j t, t ∈ Ioo 0 (j + 1) →
      F j t ≤ 2*C*((t : ℝ) + (t : ℝ)^2 *
        q ^ (Int.natAbs ((j : ℤ) - 2 * (k j t : ℤ) * (t : ℤ)))) +
          4 * (k j t : ℝ)^2 * d t)
    (herr : ∀ j, (∑ t ∈ Ioo 0 (j + 1), d t / (t : ℝ)^2) ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∑ t ∈ Ioo 0 (j + 1), F j t) ≤ B * (j + 1 : ℝ)^2 := by
  obtain ⟨A, hA, hbudget⟩ := geometric_budget hq hql
  refine ⟨2*C*(1+A)+4*R, by positivity, ?_⟩
  intro j
  have hbase : (∑ t ∈ Ioo 0 (j + 1), (t : ℝ)) ≤ (j + 1 : ℝ)^2 := by
    calc
      _ ≤ ∑ t ∈ range (j + 1), (t : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro t ht
          exact mem_range.mpr (mem_Ioo.mp ht).2
        · intros; positivity
      _ ≤ ∑ t ∈ range (j + 1), (j + 1 : ℝ) := by
        apply sum_le_sum
        intro t ht
        exact_mod_cast (le_of_lt (mem_range.mp ht))
      _ = _ := by simp [pow_two]; ring
  have hres : (∑ t ∈ Ioo 0 (j + 1), (t : ℝ)^2 *
      q ^ (Int.natAbs ((j : ℤ) - 2 * (k j t : ℤ) * (t : ℤ)))) ≤ A*(j+1:ℝ)^2 := by
    apply le_trans _ (hbudget j (j+1) (Ioo 0 (j+1)))
    apply sum_le_sum
    intro t ht
    apply Finset.single_le_sum
      (f := fun a : ℕ => (t : ℝ)^2 *
        q ^ (Int.natAbs ((j : ℤ) - 2 * (a : ℤ) * (t : ℤ))))
      (fun a ha => by positivity)
    have htpos : 0 < t := (mem_Ioo.mp ht).1
    obtain ⟨hkpos, hkt⟩ := hk j t ht
    exact mem_Ioo.mpr ⟨hkpos, by nlinarith⟩
  have hshift := weighted_shift_budget (Ioo 0 (j+1)) j (k j) d
    (fun t ht => (mem_Ioo.mp ht).1) (fun t _ => hd t) (fun t ht => (hk j t ht).2)
  have hshift' : (∑ t ∈ Ioo 0 (j+1), (k j t : ℝ)^2*d t) ≤ R*(j+1:ℝ)^2 := by
    apply le_trans hshift
    have hh := mul_le_mul_of_nonneg_left (herr j) (sq_nonneg (j : ℝ))
    have hh2 : (j:ℝ)^2 ≤ (j+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [mul_le_mul_of_nonneg_left hh2 hR]
  calc
    _ ≤ ∑ t ∈ Ioo 0 (j+1), (2*C*((t : ℝ) + (t : ℝ)^2 *
        q ^ (Int.natAbs ((j : ℤ) - 2 * (k j t : ℤ) * (t : ℤ)))) +
          4 * (k j t : ℝ)^2 * d t) := sum_le_sum fun t ht => hfold j t ht
    _ = 2*C*((∑ t ∈ Ioo 0 (j+1), (t:ℝ)) +
        ∑ t ∈ Ioo 0 (j+1), (t : ℝ)^2 *
          q ^ (Int.natAbs ((j : ℤ) - 2 * (k j t : ℤ) * (t : ℤ)))) +
          4*(∑ t ∈ Ioo 0 (j+1), (k j t : ℝ)^2*d t) := by
      rw [sum_add_distrib]
      congr 1
      · rw [← mul_sum, sum_add_distrib]
      · simp only [mul_assoc, ← mul_sum]
    _ ≤ 2*C*((j+1:ℝ)^2+A*(j+1:ℝ)^2)+4*(R*(j+1:ℝ)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hbase hres) (by positivity))
        (mul_le_mul_of_nonneg_left hshift' (by norm_num))
    _ = _ := by ring

end
end BlueResonance
#print axioms BlueResonance.resonance_budget
#print axioms BlueResonance.geometric_moments

#print axioms BlueResonance.geometric_budget

#print axioms BlueResonance.dyadic_budget_of_envelope

#print axioms BlueResonance.dyadic_budget_of_folded_bound
