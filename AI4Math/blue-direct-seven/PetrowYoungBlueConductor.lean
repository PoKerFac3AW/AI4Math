import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
/-! Shift-uniform reduction of all imprimitive characters, Petrow–Young/Burgess.
The elementary Möbius and multiples-reindexing identities below are adapted from
the official FixedModulusZeroClassSquare (it credits Eric Naslund, GradedNear/BurgessReduction).
The arbitrary-interval transfer below uses only length nonexpansion, not a prefix
estimate. No Burgess or GRH hypothesis is introduced as an axiom. -/
namespace PetrowYoungBlueConductor
open Finset Complex ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
/-- A character agrees with its primitive character on integers prime to the level and vanishes
on the others. -/
private lemma apply_eq_ite_primitive {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ n = if n.Coprime q then χ.primitiveCharacter n else 0 := by
  split_ifs with h
  · have h' : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr h
    have := χ.primitiveCharacter_apply_of_isCoprime h'
    simpa using this.symm
  · exact χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime])

/-- `Σ_{d ∣ m} μ(d) = [m = 1]`. -/
private lemma sum_moebius_divisors (m : ℕ) :
    ∑ d ∈ m.divisors, (μ d : ℂ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h2 : ∑ d ∈ m.divisors, (μ d : ℂ) = ((∑ d ∈ m.divisors, μ d : ℤ) : ℂ) := by push_cast; rfl
  rw [h2, h]
  split_ifs <;> simp

/-- Möbius inversion over the divisors of the level:
`Σ_{n ∈ s} χ(n) = Σ_{d ∣ q} μ(d) Σ_{n ∈ s, d ∣ n} χ*(n)`. -/
private lemma sum_eq_sum_divisors {q : ℕ} (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (s : Finset ℕ) :
    ∑ n ∈ s, χ n =
      ∑ d ∈ q.divisors, (μ d : ℂ) * ∑ n ∈ s.filter (d ∣ ·), χ.primitiveCharacter n := by
  have key : ∀ n : ℕ, χ n =
      ∑ d ∈ q.divisors, if d ∣ n then (μ d : ℂ) * χ.primitiveCharacter n else 0 := by
    intro n
    rw [← Finset.sum_filter]
    have hfilt : q.divisors.filter (· ∣ n) = (Nat.gcd n q).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq,
        Nat.gcd_eq_zero_iff, hq, and_false, not_false_eq_true, and_true]
      tauto
    rw [hfilt, ← Finset.sum_mul, sum_moebius_divisors, apply_eq_ite_primitive]
    by_cases h : n.Coprime q
    · rw [ite_eq_left h, ite_eq_left (Nat.coprime_iff_gcd_eq_one.mp h), one_mul]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.coprime_iff_gcd_eq_one.mpr h')),
        zero_mul]
  rw [Finset.sum_congr rfl (fun n _ => key n), Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  simp only [mul_ite, mul_zero]

/-- The multiples of `d` in `(N, N + H]` are the `d m` with `⌊N/d⌋ < m ≤ ⌊(N + H)/d⌋`. -/
private lemma filter_dvd_Ioc {d : ℕ} (hd : 0 < d) (N H : ℕ) :
    (Ioc N (N + H)).filter (d ∣ ·) = (Ioc (N / d) ((N + H) / d)).image (d * ·) := by
  ext n
  simp only [mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · rw [Nat.div_lt_iff_lt_mul hd]
      linarith [mul_comm d m]
    · rw [Nat.le_div_iff_mul_le hd]
      linarith [mul_comm d m]
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
    · rw [Nat.div_lt_iff_lt_mul hd] at h1
      linarith [mul_comm d m]
    · rw [Nat.le_div_iff_mul_le hd] at h2
      linarith [mul_comm d m]

/-- `Σ_{N < n ≤ N + H, d ∣ n} ψ(n) = ψ(d) Σ_{⌊N/d⌋ < m ≤ ⌊(N + H)/d⌋} ψ(m)`. -/
private lemma sum_filter_dvd_Ioc {q : ℕ} (ψ : DirichletCharacter ℂ q) {d : ℕ} (hd : 0 < d)
    (N H : ℕ) :
    ∑ n ∈ (Ioc N (N + H)).filter (d ∣ ·), ψ n =
      ψ d * ∑ m ∈ Ioc (N / d) ((N + H) / d), ψ m := by
  rw [filter_dvd_Ioc hd, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd h),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  exact map_mul ψ _ _

/-- An interval of H consecutive integers can include at most H multiples of d. -/
lemma scaled_interval_le {d : ℕ} (hd : 0 < d) (N H : ℕ) :
    (N+H)/d ≤ N/d + H := by
  have hN : N < (N/d + 1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hH : H ≤ H*d := by simpa using Nat.mul_le_mul_left H hd
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  nlinarith

/-- Nonprincipal or not, an interval bound on the primitive lift over every length
at most H yields a divisor-count loss, independent of N and with no rounding loss. -/
theorem transfer_short_interval {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N H : ℕ) {B : ℝ}
    (hB : ∀ n h : ℕ, h ≤ H → ‖∑ k ∈ Ioc n (n+h), χ.primitiveCharacter k‖ ≤ B) :
    ‖∑ k ∈ Ioc N (N+H), χ k‖ ≤ (q.divisors.card : ℝ) * B := by
  rw [sum_eq_sum_divisors (NeZero.ne q) χ]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ q.divisors, B := by
      apply Finset.sum_le_sum
      intro d hd
      have hp := Nat.pos_of_mem_divisors hd
      let h := (N+H)/d - N/d
      have hx : N/d ≤ (N+H)/d := Nat.div_le_div_right (Nat.le_add_right N H)
      have hn : N/d + h = (N+H)/d := Nat.add_sub_of_le hx
      have hh : h ≤ H := by have hhx := scaled_interval_le hp N H; dsimp [h]; omega
      have hb := hB (N/d) h hh
      rw [hn] at hb
      have hm : ‖(moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (abs_moebius_le_one (n:=d))
      rw [sum_filter_dvd_Ioc χ.primitiveCharacter hp N H, norm_mul, norm_mul]
      calc
        _ ≤ 1 * (1 * ‖∑ k ∈ Ioc (N/d) ((N+H)/d), χ.primitiveCharacter k‖) := by
          gcongr
          exact χ.primitiveCharacter.norm_le_one _
        _ ≤ B := by simpa using hb
    _ = _ := by simp
/-- One prime-power factor of the divisor bound: `a + 1 ≤ M_p (p^ε)^a`, where `M_p = 1` for
`p ≥ K ≥ 2^{1/ε}` and `M_p = max 1 (1/(2^ε - 1))` for `p < K`. -/
private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr
/-- If a short-sum bound with nonnegative exponents holds at all primitive conductors,
then it holds at all character levels with the identical exponents and arbitrary
epsilon loss; the implied constant is independent both of the level and the shift.
The family may be all levels or just cubefree ones, as required by Burgess. -/
theorem primitive_to_all {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (P : ℕ → Prop) (hdown : ∀ m n : ℕ, m ∣ n → P n → P m)
    (hprim : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
      ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), 2 ≤ q →
        ψ.IsPrimitive → ψ ≠ 1 → P q → ∀ n h : ℕ, 1 ≤ h →
        ‖∑ k ∈ Ioc n (n+h), ψ k‖ ≤ A*(h:ℝ)^a*(q:ℝ)^(b+η))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → P q →
      ∀ N H : ℕ, ‖∑ k ∈ Ioc N (N+H), χ k‖ ≤ C*(H:ℝ)^a*(q:ℝ)^(b+ε) := by
  have he : 0 < ε/2 := by linarith
  obtain ⟨A,hA,hprim⟩ := hprim (ε/2) he
  obtain ⟨D,hD,hτ⟩ := card_divisors_le_rpow he
  refine ⟨D*A, mul_pos hD hA, ?_⟩
  intro q _ χ hχ hP N H
  let ψ := χ.primitiveCharacter
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h₁ : χ.conductor ≠ 1 := fun h => hχ (χ.eq_one_iff_conductor_eq_one.mpr h)
  have h₂ : 2 ≤ χ.conductor := by have h₀ := χ.conductor_ne_zero; omega
  have hp : ψ ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter]
    change DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = 1
    rw [h, map_one]
  have hcond : (χ.conductor : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  let B := A*(H:ℝ)^a*(q:ℝ)^(b+ε/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsub (n h : ℕ) (hh : h ≤ H) : ‖∑ k ∈ Ioc n (n+h), χ.primitiveCharacter k‖ ≤ B := by
    by_cases hz : h = 0
    · subst h
      simpa using hB
    · have ht := hprim χ.conductor ψ h₂ χ.primitiveCharacter_isPrimitive hp
          (hdown _ _ χ.conductor_dvd_level hP) n h (Nat.one_le_iff_ne_zero.mpr hz)
      apply ht.trans
      dsimp [B]
      gcongr <;> first | exact_mod_cast hh | exact hcond | positivity
  calc
    _ ≤ (q.divisors.card : ℝ)*B := transfer_short_interval χ N H hsub
    _ ≤ (D*(q:ℝ)^(ε/2))*B := mul_le_mul_of_nonneg_right (hτ q (NeZero.ne q)) hB
    _ = _ := by
      dsimp [B]
      have heq : b+ε = ε/2+(b+ε/2) := by ring
      rw [heq, Real.rpow_add (by exact_mod_cast NeZero.pos q : 0 < (q:ℝ)) (ε/2) (b+ε/2)]
      ring

theorem burgess_family_descends (r m n : ℕ) (hd : m ∣ n)
    (h : r ≤ 3 ∨ ∀ p : ℕ, p.Prime → ¬ (p ^ 3 ∣ n)) :
    r ≤ 3 ∨ ∀ p : ℕ, p.Prime → ¬ (p ^ 3 ∣ m) :=
  h.imp_right fun H p hp dm => H p hp (dm.trans hd)

end
end PetrowYoungBlueConductor
#print axioms PetrowYoungBlueConductor.transfer_short_interval

#print axioms PetrowYoungBlueConductor.primitive_to_all
