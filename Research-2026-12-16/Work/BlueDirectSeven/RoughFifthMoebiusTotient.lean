import RoughFifthShortMoments

open Finset ArithmeticFunction

namespace RoughFifthSwitch

/-- Divide the coefficients of an arithmetic function by their index. -/
noncomputable def divideByIndex (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n / (n : ℝ), by simp⟩

theorem divideByIndex_mul (f g : ArithmeticFunction ℝ) :
    divideByIndex (f*g) = divideByIndex f * divideByIndex g := by
  ext n
  change (f*g) n / (n : ℝ) =
    ∑ x ∈ n.divisorsAntidiagonal, (f x.1 / (x.1 : ℝ))*(g x.2 / (x.2 : ℝ))
  rw [ArithmeticFunction.mul_apply, sum_div]
  apply sum_congr rfl
  intro x hx
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [← he, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

noncomputable def coprimeMoebiusRatio (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime N then (ArithmeticFunction.moebius n : ℝ) *
    (n : ℝ)/(n.totient : ℝ) else 0, by simp⟩

noncomputable def moebiusTotientCorrection (N : ℕ) : ArithmeticFunction ℝ :=
  divideByIndex (coprimeMoebiusRatio N * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))

/-- The coprime Möbius–totient coefficients in the short model are a
Dirichlet convolution of μ(n)/n with a multiplicative correction. -/
theorem moebiusTotient_eq_convolution (N n : ℕ) :
    (divideByIndex (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
      moebiusTotientCorrection N) n =
      if n.Coprime N then (ArithmeticFunction.moebius n : ℝ)/(n.totient : ℝ) else 0 := by
  unfold moebiusTotientCorrection
  rw [← divideByIndex_mul, mul_left_comm, ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  change (if n.Coprime N then (ArithmeticFunction.moebius n : ℝ) *
      (n : ℝ)/(n.totient : ℝ) else 0)/(n : ℝ) = _
  by_cases hn : n = 0
  · subst n
    simp
  · have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    split_ifs
    · calc
        _ = ((ArithmeticFunction.moebius n : ℝ)/(n.totient : ℝ))*((n : ℝ)/(n : ℝ)) := by ring
        _ = _ := by rw [div_self h0, mul_one]
    · simp

theorem moebiusTotientCorrection_one (N : ℕ) : moebiusTotientCorrection N 1 = 1 := by
  change (coprimeMoebiusRatio N * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) 1 /
    (1 : ℝ) = _
  rw [ArithmeticFunction.mul_apply_one]
  simp [coprimeMoebiusRatio]

/-- The local correction at prime powers. In particular its series at
one has the usual factors p/(p−1) for p|N and 1−1/(p−1)² otherwise. -/
theorem moebiusTotientCorrection_primePow (N p j : ℕ) (hp : p.Prime) :
    moebiusTotientCorrection N (p^(j+1)) =
      if p ∣ N then 1/(p : ℝ)^(j+1) else -1/((p : ℝ)^(j+1)*((p : ℝ)-1)) := by
  change ((coprimeMoebiusRatio N * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
    (p^(j+1))) / ((p^(j+1) : ℕ) : ℝ) = _
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rw [sum_range_succ', sum_range_succ']
  have hLater : (∑ i ∈ range j, coprimeMoebiusRatio N (p^(i+1+1))) = 0 := by
    apply sum_eq_zero
    intro i _
    simp only [coprimeMoebiusRatio, ArithmeticFunction.coe_mk]
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (show i+1+1 ≠ 0 by omega)]
    simp
  have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p : ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
  have hStart : coprimeMoebiusRatio N 1 = 1 := by
    change (if Nat.Coprime 1 N then (ArithmeticFunction.moebius 1 : ℝ) *
      (1 : ℝ)/(Nat.totient 1 : ℝ) else 0) = 1
    rw [ite_eq_left (Nat.coprime_one_left N)]
    simp
  have hPrime : coprimeMoebiusRatio N p = if p ∣ N then 0 else -(p : ℝ)/((p : ℝ)-1) := by
    change (if p.Coprime N then (ArithmeticFunction.moebius p : ℝ) *
      (p : ℝ)/(p.totient : ℝ) else 0) = _
    by_cases h : p ∣ N
    · have hn : ¬p.Coprime N := fun hc => (hp.coprime_iff_not_dvd.mp hc) h
      rw [ite_eq_right hn, ite_eq_left h]
    · have hc := hp.coprime_iff_not_dvd.mpr h
      rw [ite_eq_left hc, ite_eq_right h, moebius_apply_prime hp, Nat.totient_prime hp,
        Nat.cast_sub hp.one_le]
      push_cast
      ring
  simp only [hLater, zero_add, pow_one, pow_zero, hStart, hPrime, Nat.cast_pow]
  by_cases h : p ∣ N
  · simp [h]
  · simp only [h, ite_false]
    field_simp [h0, h1]
    ring


theorem coprimeMoebiusRatio_multiplicative (N : ℕ) :
    (coprimeMoebiusRatio N).IsMultiplicative := by
  constructor
  · change (if Nat.Coprime 1 N then (ArithmeticFunction.moebius 1 : ℝ) *
      (1 : ℝ)/(Nat.totient 1 : ℝ) else 0) = 1
    rw [ite_eq_left (Nat.coprime_one_left N)]
    simp
  · intro a b hab
    change (if (a*b).Coprime N then (ArithmeticFunction.moebius (a*b) : ℝ) *
      ((a*b : ℕ) : ℝ)/((a*b).totient : ℝ) else 0) =
      (if a.Coprime N then (ArithmeticFunction.moebius a : ℝ) * (a : ℝ)/(a.totient : ℝ) else 0) *
      (if b.Coprime N then (ArithmeticFunction.moebius b : ℝ) * (b : ℝ)/(b.totient : ℝ) else 0)
    simp only [Nat.coprime_mul_iff_left]
    by_cases ha : a.Coprime N
    · by_cases hb : b.Coprime N
      · have hmu := isMultiplicative_moebius.map_mul_of_coprime hab
        rw [ite_eq_left (show a.Coprime N ∧ b.Coprime N from ⟨ha, hb⟩), ite_eq_left ha, ite_eq_left hb]
        simp only [hmu, Nat.totient_mul hab, Int.cast_mul, Nat.cast_mul,
          div_eq_mul_inv, mul_inv_rev]
        ring
      · simp [hb]
    · simp [ha]

theorem moebiusTotientCorrection_multiplicative (N : ℕ) :
    (moebiusTotientCorrection N).IsMultiplicative := by
  let f := coprimeMoebiusRatio N * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hf : f.IsMultiplicative :=
    (coprimeMoebiusRatio_multiplicative N).mul isMultiplicative_zeta.natCast
  refine ⟨moebiusTotientCorrection_one N, ?_⟩
  intro a b hab
  change f (a*b)/((a*b : ℕ) : ℝ) = (f a/(a : ℝ))*(f b/(b : ℝ))
  rw [hf.map_mul_of_coprime hab, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms moebiusTotientCorrection_multiplicative

#print axioms divideByIndex_mul
#print axioms moebiusTotient_eq_convolution
#print axioms moebiusTotientCorrection_primePow


private theorem tsum_of_geometric_tail (F : ℕ → ℝ) (r c : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hTail : ∀ j : ℕ, F (j+1) = c*r^j) :
    (∑' j, F j) = F 0 + c*(1-r)⁻¹ := by
  have hfun : (fun j => F (j+1)) = fun j : ℕ => c*r^j := funext hTail
  have hg := summable_geometric_of_lt_one hr0 hr1
  have hF : Summable F := (summable_nat_add_iff (f := F) 1).mp (by
    rw [hfun]
    exact hg.mul_left c)
  calc
    _ = F 0 + ∑' j : ℕ, F (j+1) := hF.tsum_eq_zero_add
    _ = _ := by rw [hfun, hg.tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]


set_option maxHeartbeats 500000 in
/-- The local series of the multiplicative correction converges to
the Euler factor used in the short model. -/
theorem moebiusTotientCorrection_local_sum (N p : ℕ) (hp : p.Prime) :
    (∑' j : ℕ, moebiusTotientCorrection N (p^j)) =
      if p ∣ N then (p : ℝ)/((p : ℝ)-1) else 1-1/((p : ℝ)-1)^2 := by
  let x := (p : ℝ)
  let r := x⁻¹
  let b : ℝ := if p ∣ N then 1 else -1/(x-1)
  let F := fun j : ℕ => moebiusTotientCorrection N (p^j)
  have hx : 1 < x := by dsimp [x]; exact_mod_cast hp.one_lt
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hr0 : 0 ≤ r := inv_nonneg.mpr hx0.le
  have hr1 : r < 1 := (inv_lt_one₀ hx0).mpr hx
  have hb0 : x-1 ≠ 0 := (sub_ne_zero.mpr hx.ne')
  have hTail (j : ℕ) : F (j+1) = (b*r)*r^j := by
    change moebiusTotientCorrection N (p^(j+1)) = (b*r)*r^j
    rw [moebiusTotientCorrection_primePow N p j hp]
    dsimp [b, r, x]
    split_ifs
    · simp only [one_div, one_mul, inv_pow, pow_succ', mul_inv_rev]
      ring
    · simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, pow_succ']
      ring
  have hf0 : F 0 = 1 := by
    simpa only [F, pow_zero] using moebiusTotientCorrection_one N
  have hInv : r*(1-r)⁻¹ = (x-1)⁻¹ := by
    have hr : 1-r = (x-1)/x := by
      dsimp [r]
      rw [sub_div, div_self hx0.ne', one_div]
    rw [hr, inv_div]
    change x⁻¹*(x/(x-1)) = _
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hx0.ne', one_mul]
  change (∑' j, F j) = _
  calc
    _ = 1 + (b*r)*(1-r)⁻¹ := by
      rw [tsum_of_geometric_tail F r (b*r) hr0 hr1 hTail, hf0]
    _ = 1+b*(x-1)⁻¹ := by rw [mul_assoc, hInv]
    _ = _ := by
      change 1+b*(x-1)⁻¹ = if p ∣ N then x/(x-1) else 1-1/(x-1)^2
      unfold b
      split_ifs
      · field_simp [hb0]
        ring
      · rw [one_div, ← inv_pow]
        ring

#print axioms moebiusTotientCorrection_local_sum

end RoughFifthSwitch
