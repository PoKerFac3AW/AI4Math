import RoughFifthShortWeights

open Finset

namespace RoughFifthSwitch

def centralLeft (N : ℕ) : ℕ := N/3

def centralRight (N : ℕ) : ℕ := (2*N-1)/3

def reflectedProgression (N m : ℕ) : Finset ℕ :=
  (Ioc (centralLeft N) (centralRight N)).filter (fun p => p % m = N % m)

theorem central_mem_iff {N p : ℕ} :
    p ∈ Ioc (centralLeft N) (centralRight N) ↔ N < 3*p ∧ 3*p < 2*N := by
  unfold centralLeft centralRight
  rw [mem_Ioc, Nat.div_lt_iff_lt_mul (by decide : 0 < 3),
    Nat.le_div_iff_mul_le (by decide : 0 < 3), Nat.mul_comm p 3]
  omega

private theorem row_bounds {N m k : ℕ} (hm : 0 < m) :
    k ∈ rowIntegers N m ↔ N < 3*(m*k) ∧ 3*(m*k) < 2*N := by
  have h : 0 < 3*m := by positivity
  rw [rowIntegers, mem_Icc, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul h,
    Nat.le_div_iff_mul_le h, Nat.mul_comm k (3*m), Nat.mul_assoc]
  omega

private theorem reflected_mem {N m k : ℕ} (hm : 0 < m) (hk : k ∈ rowIntegers N m) :
    N-m*k ∈ reflectedProgression N m := by
  have h := (row_bounds hm).mp hk
  exact mem_filter.mpr ⟨central_mem_iff.mpr (by omega),
    reflected_row_modEq hm hk⟩

/-- The central integer progression is exactly the image of a row under
reflection. The strict endpoints are retained in both directions. -/
theorem sum_reflected_progression (N m : ℕ) (hm : 0 < m) (F : ℕ → ℝ) :
    (∑ k ∈ rowIntegers N m, F (N-m*k)) = ∑ p ∈ reflectedProgression N m, F p := by
  classical
  refine sum_bij' (fun k _ => N-m*k) (fun p _ => (N-p)/m)
    (fun k hk => reflected_mem hm hk) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hp, hmod⟩ := mem_filter.mp hp
    have h := central_mem_iff.mp hp
    have hpN : p ≤ N := by omega
    have hd : m ∣ N-p := (Nat.modEq_iff_dvd' hpN).mp hmod
    apply (row_bounds hm).mpr
    rw [Nat.mul_div_cancel' hd]
    omega
  · intro k hk
    have h := (row_bounds hm).mp hk
    rw [Nat.sub_sub_self (show m*k ≤ N by omega), Nat.mul_div_cancel_left k hm]
  · intro p hp
    obtain ⟨hp, hmod⟩ := mem_filter.mp hp
    have h := central_mem_iff.mp hp
    have hpN : p ≤ N := by omega
    have hd : m ∣ N-p := (Nat.modEq_iff_dvd' hpN).mp hmod
    rw [Nat.mul_div_cancel' hd, Nat.sub_sub_self hpN]

noncomputable def primeLogWeight (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p : ℝ) else 0

private theorem short_prime_term (N a d k : ℕ) (hN : 10 ≤ N) (ha : 0 < a) (hd : 0 < d)
    (hm : (a*d)^2 ≤ N) (hk : k ∈ rowIntegers N (a*d)) :
    (Real.log (k : ℝ) / Real.log ((d*k : ℕ) : ℝ)) * primeIndicator (N-(a*d)*k) =
      shortPrimeWeight N a d ((N-(a*d)*k : ℕ) : ℝ) * primeLogWeight (N-(a*d)*k) := by
  let m := a*d
  let p := N-m*k
  have hm0 : 0 < m := Nat.mul_pos ha hd
  have hb := (row_bounds hm0).mp hk
  have hm3 : 3*m < N := by
    by_cases h : m ≤ 3
    · omega
    · exact (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge h) hm0).trans_le
        (by simpa only [pow_two] using hm)
  have hk1 : 1 < k := by
    by_contra! h
    have hmk : m*k ≤ m := by simpa using Nat.mul_le_mul_left m h
    omega
  have hp1 : 1 < p := by dsimp [p]; omega
  have hcast :
      (((N : ℝ) - (p : ℝ))/(a : ℝ)) = ((d*k : ℕ) : ℝ) := by
    have hmkN : m*k ≤ N := by omega
    change (((N : ℝ) - ((N-m*k : ℕ) : ℝ))/(a : ℝ)) = _
    rw [Nat.cast_sub hmkN]
    dsimp [m]
    push_cast
    field_simp [show (a : ℝ) ≠ 0 by exact_mod_cast ha.ne']
    <;> ring
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_one.trans hk1)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdk : 1 < d*k := by
    have h := Nat.le_mul_of_pos_left k hd
    omega
  have hL : Real.log ((d*k : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hdk)).ne'
  have hpL : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp1)).ne'
  have hlog : Real.log ((d*k : ℕ) : ℝ) = Real.log (d : ℝ) + Real.log (k : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hd0.ne' hk0.ne']
  change _ * primeIndicator p = shortPrimeWeight N a d (p : ℝ) * primeLogWeight p
  by_cases hp : p.Prime
  · simp only [primeIndicator, primeLogWeight, hp, ite_true, mul_one, shortPrimeWeight, hcast]
    field_simp [hL, hpL]
    linarith only [hlog]
  · simp [primeIndicator, primeLogWeight, hp]

/-- The short divisor row, with the reflected prime indicator left exact,
is the weighted prime-log sum on one reduced progression. -/
theorem short_prime_divisor_row (N a d : ℕ) (hN : 10 ≤ N)
    (ha : 0 < a) (hd : 0 < d) (hlevel : (a*d)^2 ≤ N) :
    (∑ w ∈ (rowIntegers N a).filter (fun w => d ∣ w),
      mangoldtDivisorWeight w d * primeIndicator (N-a*w)) =
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ p ∈ reflectedProgression N (a*d), shortPrimeWeight N a d p * primeLogWeight p := by
  classical
  let F := fun k p : ℕ => (ArithmeticFunction.moebius d : ℝ) *
    ((Real.log (k : ℝ) / Real.log ((d*k : ℕ) : ℝ)) * primeIndicator p)
  calc
    _ = ∑ w ∈ (rowIntegers N a).filter (fun w => d ∣ w), F (w/d) (N-a*w) := by
      apply sum_congr rfl
      intro w hw
      dsimp only [F, mangoldtDivisorWeight]
      rw [Nat.mul_div_cancel' (mem_filter.mp hw).2]
      ring
    _ = ∑ k ∈ rowIntegers N (a*d), F k (N-(a*d)*k) := short_reflected_row_sum ha hd F
    _ = (ArithmeticFunction.moebius d : ℝ) * ∑ k ∈ rowIntegers N (a*d),
        shortPrimeWeight N a d (N-(a*d)*k : ℕ) * primeLogWeight (N-(a*d)*k) := by
      rw [mul_sum]
      exact sum_congr rfl (fun k hk => by
        dsimp [F]
        rw [short_prime_term N a d k hN ha hd hlevel hk])
    _ = _ := by rw [sum_reflected_progression N (a*d) (Nat.mul_pos ha hd)
      (fun p => shortPrimeWeight N a d p * primeLogWeight p)]

theorem reflectedProgression_no_prime {N m : ℕ}
    (hN : 10 ≤ N) (hm : 0 < m) (hlevel : m^2 ≤ N) (hcop : ¬m.Coprime N)
    {p : ℕ} (hp : p ∈ reflectedProgression N m) : ¬p.Prime := by
  obtain ⟨hp, hmod⟩ := mem_filter.mp hp
  have hb := central_mem_iff.mp hp
  have hpN : p ≤ N := by omega
  have hdm : m ∣ N-p := (Nat.modEq_iff_dvd' hpN).mp hmod
  let k := (N-p)/m
  have heq : m*k = N-p := Nat.mul_div_cancel' hdm
  have hk : k ∈ rowIntegers N m := (row_bounds hm).mpr (by rw [heq]; omega)
  have h := reflected_primeIndicator_zero_of_noncoprime hN hm hlevel hk hcop
  rw [heq, Nat.sub_sub_self hpN] at h
  intro hp'
  simp [primeIndicator, hp'] at h

#print axioms sum_reflected_progression
#print axioms short_prime_divisor_row
#print axioms reflectedProgression_no_prime

end RoughFifthSwitch
