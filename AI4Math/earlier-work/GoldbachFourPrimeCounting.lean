import Mathlib.NumberTheory.Chebyshev

namespace GoldbachFourPrimeCounting

theorem oddPrimeCount_lower (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) * Real.log 2 / Real.log n - 1 ≤
      (((Finset.range (n + 1)).filter (fun p => p.Prime ∧ Odd p)).card : ℝ) := by
  let oddPrimes := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ Odd p)
  have hsplit : Nat.primesLE n = insert 2 oddPrimes := by
    ext p
    simp only [Nat.primesLE, Nat.primesBelow, oddPrimes, Finset.mem_filter,
      Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hpRange, hp⟩
      rcases hp.eq_two_or_odd' with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hpRange, hp, h⟩
    · rintro (rfl | ⟨hpRange, hp, _⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨hpRange, hp⟩
  have hnot : 2 ∉ oddPrimes := by
    intro h
    exact (by decide : ¬Odd (2 : ℕ)) (Finset.mem_filter.mp h).2.2
  have hcard : Nat.primeCounting n = oddPrimes.card + 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting, hsplit, Finset.card_insert_of_notMem hnot]
  have hbound := Chebyshev.pi_ge_of_four_le hn
  rw [hcard, Nat.cast_add, Nat.cast_one] at hbound
  change (n : ℝ) * Real.log 2 / Real.log n - 1 ≤ (oddPrimes.card : ℝ)
  exact sub_le_iff_le_add.mpr hbound

theorem exceptionThreshold {x C E : ℝ} (hx : 1 < x) (hE : 0 ≤ E)
    (hbound : E ≤ C * x ^ (3 / 4 : ℝ))
    (hsize : 32 * (C + 1) ≤ x ^ (1 / 8 : ℝ)) :
    2 * E + 1 < x * Real.log 2 / Real.log x := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hlogpos := Real.log_pos hx
  let u := x ^ (1 / 8 : ℝ)
  let v := x ^ (3 / 4 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hxpos _
  have hv : 1 ≤ v := Real.one_le_rpow hx.le (by norm_num)
  have hxuv : v * u * u = x := by
    dsimp only [u, v]
    rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    norm_num
  have hlog : Real.log x ≤ 8 * u := by
    have heq : Real.log u = (1 / 8 : ℝ) * Real.log x := Real.log_rpow hxpos _
    linarith [Real.log_le_sub_one_of_pos hu]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    norm_num at h ⊢
    linarith
  have hcoeff : 2 * E + 1 < (2 * C + 2) * v := by
    calc
      _ ≤ 2 * (C * v) + 1 := by linarith
      _ < _ := by linarith
  have hfactor : 8 * (2 * C + 2) ≤ u / 2 := by linarith
  apply (lt_div_iff₀ hlogpos).mpr
  calc
    (2 * E + 1) * Real.log x ≤ (2 * E + 1) * (8 * u) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    _ < ((2 * C + 2) * v) * (8 * u) :=
      mul_lt_mul_of_pos_right hcoeff (by positivity)
    _ = (8 * (2 * C + 2)) * (v * u) := by ring
    _ ≤ (u / 2) * (v * u) := mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = x / 2 := by rw [← hxuv]; ring
    _ ≤ x * Real.log 2 := by linarith [mul_le_mul_of_nonneg_left hlog2 hxpos.le]

end GoldbachFourPrimeCounting

#print axioms GoldbachFourPrimeCounting.oddPrimeCount_lower
#print axioms GoldbachFourPrimeCounting.exceptionThreshold
