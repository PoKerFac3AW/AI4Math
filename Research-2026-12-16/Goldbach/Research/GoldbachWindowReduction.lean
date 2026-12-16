import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

open scoped BigOperators

namespace GoldbachWindow

noncomputable def psi (q a n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
    ArithmeticFunction.vonMangoldt k

noncomputable def margin (n : ℕ) : ℝ := 4 * Real.sqrt (n : ℝ) + Real.log (n : ℝ)

theorem psi_monotone (q a : ℕ) : Monotone (psi q a) := by
  intro l r hlr
  unfold psi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hlr))
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

private theorem prime_multiples_sum_le_log (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => p ∣ k), ArithmeticFunction.vonMangoldt k) ≤
      Real.log (n : ℝ) := by
  let S := (Finset.range (n + 1)).filter (fun k => p ∣ k)
  let T := S.filter IsPrimePow
  let exponents := Finset.Icc 1 (Nat.log p n)
  have repr {k : ℕ} (hk : k ∈ T) : ∃ e ∈ exponents, p ^ e = k := by
    obtain ⟨hkS, hkPow⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkRange, hkDvd⟩ := Finset.mem_filter.mp hkS
    obtain ⟨r, e, hr, he, rfl⟩ := (isPrimePow_nat_iff k).mp hkPow
    have hrp : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hkDvd)
    subst r
    exact ⟨e, Finset.mem_Icc.mpr
      ⟨he, Nat.le_log_of_pow_le hp.one_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkRange))⟩,
      rfl⟩
  have hsub : T ⊆ exponents.image (fun e => p ^ e) := by
    intro k hk
    obtain ⟨e, he, hEq⟩ := repr hk
    exact Finset.mem_image.mpr ⟨e, he, hEq⟩
  have hcard : T.card ≤ Nat.log p n := by
    have h := (Finset.card_le_card hsub).trans Finset.card_image_le
    simpa [exponents, Nat.card_Icc] using h
  change (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) ≤ _
  calc
    _ = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hnot =>
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hp =>
          hnot (Finset.mem_filter.mpr ⟨hk, hp⟩)))
    _ = ∑ _k ∈ T, Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      obtain ⟨e, he, rfl⟩ := repr hk
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.ne_of_gt (Finset.mem_Icc.mp he).1),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ ≤ (Nat.log p n : ℝ) * Real.log (p : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (Real.log_nonneg (by exact_mod_cast hp.one_le))
    _ = Real.log ((p : ℝ) ^ Nat.log p n) := (Real.log_pow _ _).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _)
      (by exact_mod_cast Nat.pow_log_le_self p (Nat.ne_of_gt hn))

private theorem even_mangoldt_sum_le_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ (Finset.range (n + 1)).filter Even, ArithmeticFunction.vonMangoldt k) ≤
      Real.log (n : ℝ) := by
  simpa only [even_iff_two_dvd] using prime_multiples_sum_le_log 2 n Nat.prime_two hn

theorem double_odd_modulus_bound {q a n : ℕ} (hq : Odd q) (ha : Odd a) (hn : 1 ≤ n)
    (bound : |psi q a n - (n : ℝ) / q.totient| ≤ 4 * Real.sqrt n) :
    |psi (2 * q) a n - (n : ℝ) / (2 * q).totient| ≤ margin n := by
  let S := (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q)
  let T := S.filter Even
  have hoddFilter : (Finset.range (n + 1)).filter
      (fun k => Nat.mod k (2 * q) = Nat.mod a (2 * q)) = S.filter (fun k => ¬Even k) := by
    ext k
    have hParity : Nat.ModEq 2 k a ↔ ¬ Even k := by
      change k % 2 = a % 2 ↔ ¬ Even k
      rw [Nat.odd_iff.mp ha, Nat.not_even_iff]
    simp only [S, Finset.mem_filter]
    change (k ∈ Finset.range (n + 1) ∧ Nat.ModEq (2 * q) k a) ↔
      ((k ∈ Finset.range (n + 1) ∧ Nat.ModEq q k a) ∧ ¬ Even k)
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hq.coprime_two_left, hParity]
    tauto
  have hSplit : psi (2 * q) a n + ∑ k ∈ T, ArithmeticFunction.vonMangoldt k = psi q a n := by
    unfold psi
    rw [hoddFilter, add_comm]
    exact Finset.sum_filter_add_sum_filter_not S Even ArithmeticFunction.vonMangoldt
  have hNonneg : 0 ≤ ∑ k ∈ T, ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hLog : (∑ k ∈ T, ArithmeticFunction.vonMangoldt k) ≤ Real.log (n : ℝ) := by
    calc
      _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter Even, ArithmeticFunction.vonMangoldt k := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ _ := even_mangoldt_sum_le_log n hn
  have hPhi : (2 * q).totient = q.totient := by
    rw [Nat.totient_mul hq.coprime_two_left, show Nat.totient 2 = 1 by decide, one_mul]
  rw [hPhi, abs_le]
  rw [abs_le] at bound
  unfold margin
  constructor <;> linarith [bound.1, bound.2]

theorem interval_bound {q a l n r : ℕ} (hl : 1 ≤ l)
    (hln : l ≤ n) (hnr : n ≤ r)
    (lower : (r : ℝ) / q.totient - margin l ≤ psi q a l)
    (upper : psi q a r ≤ (l : ℝ) / q.totient + margin l) :
    |psi q a n - (n : ℝ) / q.totient| ≤ margin n := by
  have hlnReal : (l : ℝ) ≤ n := by exact_mod_cast hln
  have hnrReal : (n : ℝ) ≤ r := by exact_mod_cast hnr
  have hlNat : 0 < l := hl
  have hlPos : (0 : ℝ) < l := by exact_mod_cast hlNat
  have hphi : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hleft := div_le_div_of_nonneg_right hlnReal hphi
  have hright := div_le_div_of_nonneg_right hnrReal hphi
  have hfleft := psi_monotone q a hln
  have hfright := psi_monotone q a hnr
  have hmargin : margin l ≤ margin n := by
    unfold margin
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlnReal) (by norm_num))
      (Real.log_le_log hlPos hlnReal)
  rw [abs_le]
  constructor <;> linarith

def HasEndpointBounds (q a n : ℕ) : Prop :=
  ∃ l r : ℕ, 1 ≤ l ∧ l ≤ n ∧ n ≤ r ∧
    (r : ℝ) / q.totient - margin l ≤ psi q a l ∧
    psi q a r ≤ (l : ℝ) / q.totient + margin l

def gridPoint (lo hi step i : ℕ) : ℕ := min hi (lo + step * i)

theorem endpoint_bounds_from_grid {q a lo hi step : ℕ} (hLo : 1 ≤ lo) (hStep : 0 < step)
    (enclose : ∀ i ≤ (hi - lo) / step,
      let l := gridPoint lo hi step i
      let r := gridPoint lo hi step (i + 1)
      (r : ℝ) / q.totient - margin l ≤ psi q a l ∧
        psi q a r ≤ (l : ℝ) / q.totient + margin l) :
    ∀ n, lo ≤ n → n ≤ hi → HasEndpointBounds q a n := by
  intro n hnLo hnHi
  let i := (n - lo) / step
  have hIndex : i ≤ (hi - lo) / step := Nat.div_le_div_right (Nat.sub_le_sub_right hnHi lo)
  have hDiv : (n - lo) % step + step * i = n - lo := Nat.mod_add_div _ _
  have hRem : (n - lo) % step < step := Nat.mod_lt _ hStep
  have hLeft : gridPoint lo hi step i ≤ n := by
    unfold gridPoint
    exact (min_le_right _ _).trans (by omega)
  have hRight : n ≤ gridPoint lo hi step (i + 1) := by
    unfold gridPoint
    refine le_min hnHi ?_
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hLeftPos : 1 ≤ gridPoint lo hi step i := by
    unfold gridPoint
    exact le_min (hLo.trans (hnLo.trans hnHi)) (by omega)
  exact ⟨_, _, hLeftPos, hLeft, hRight, enclose i hIndex⟩

def Frozen : Prop :=
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 →
      x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) →
      (10 : ℕ) ^ (11 : ℕ) < x3 →
      |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤
        (4 : ℝ) * √↑x3 + Real.log ↑x3

theorem frozen_from_endpoint_bounds
    (certificate : ∀ q a n : ℕ, 3 ≤ q → q ≤ 105 → Even q → a < q → a.Coprime q →
      10 ^ 10 ≤ n → n ≤ 10 ^ 12 → 10 ^ 11 < n → HasEndpointBounds q a n) : Frozen := by
  intro q a n hq hq' he ha hc hn hn' hhigh
  obtain ⟨l, r, hl, hln, hnr, lower, upper⟩ := certificate q a n hq hq' he ha hc hn hn' hhigh
  exact interval_bound hl hln hnr lower upper

theorem frozen_from_bmor_core
    (bmor : ∀ q a n : ℕ, 3 ≤ q → q ≤ 104 → Nat.mod q 4 ≠ 2 → a.Coprime q →
      10 ^ 11 < n → n ≤ 10 ^ 12 →
      |psi q a n - (n : ℝ) / q.totient| ≤ (1745 / 1000 : ℝ) * Real.sqrt n) : Frozen := by
  intro q a n hq hqUpper hqEven _ hc _ hnUpper hnLower
  have hnPos : 1 ≤ n := by omega
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hnPos
  have weaken : (1745 / 1000 : ℝ) * Real.sqrt n ≤ 4 * Real.sqrt n :=
    mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have hq104 : q ≤ 104 := by
    have := Nat.even_iff.mp hqEven
    omega
  change |psi q a n - (n : ℝ) / q.totient| ≤ margin n
  by_cases hq2 : Nat.mod q 4 = 2
  · change q % 4 = 2 at hq2
    have hDouble : q = 2 * (q / 2) := by omega
    have hHalfOdd : Odd (q / 2) := Nat.odd_iff.mpr (by omega)
    have haOdd : Odd a := by
      have hTwo : 2 ∣ q := ⟨q / 2, hDouble⟩
      exact (hc.coprime_dvd_right hTwo).odd_of_right
    have hHalfDvd : q / 2 ∣ q := ⟨2, hDouble.trans (Nat.mul_comm _ _)⟩
    have hHalfMod : Nat.mod (q / 2) 4 ≠ 2 := by
      change (q / 2) % 4 ≠ 2
      have := Nat.odd_iff.mp hHalfOdd
      omega
    have halfBound := bmor (q / 2) a n (by omega) (by omega) hHalfMod
      (hc.coprime_dvd_right hHalfDvd) hnLower hnUpper
    simpa only [← hDouble] using
      double_odd_modulus_bound hHalfOdd haOdd hnPos (halfBound.trans weaken)
  · exact ((bmor q a n hq hq104 hq2 hc hnLower hnUpper).trans weaken).trans
      (le_add_of_nonneg_right (Real.log_nonneg hnReal))

#print axioms GoldbachWindow.frozen_from_endpoint_bounds
#print axioms GoldbachWindow.frozen_from_bmor_core
#print axioms GoldbachWindow.endpoint_bounds_from_grid

def residueFiber (q m a : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun b => b % q = a ∧ b.Coprime m)

private theorem coprime_remainder (k m : ℕ) : (k % m).Coprime m ↔ k.Coprime m := by
  change (k % m).gcd m = 1 ↔ k.gcd m = 1
  rw [← Nat.gcd_rec m k, Nat.gcd_comm m k]

theorem project_bound {q m a n p : ℕ} (hq : 0 < q) (hm : 0 < m) (hd : q ∣ m)
    (ha : a < q) (hc : a.Coprime q) (hn : 1 ≤ n) (hp : p.Prime)
    (extraPrime : ∀ r ∈ m.primeFactors, ¬ r ∣ q → r = p)
    (fiberTotient : m.totient = (residueFiber q m a).card * q.totient)
    (fiberCap : (residueFiber q m a).card ≤ 4)
    (bounds : ∀ b ∈ residueFiber q m a,
      |psi m b n - (n : ℝ) / m.totient| ≤ Real.sqrt n) :
    |psi q a n - (n : ℝ) / q.totient| ≤ margin n := by
  let R := (Finset.range (n + 1)).filter (fun k => k % q = a)
  let G := R.filter (fun k => k.Coprime m)
  let B := R.filter (fun k => ¬ k.Coprime m)
  let F := residueFiber q m a
  let Λ := ArithmeticFunction.vonMangoldt
  change m.totient = F.card * q.totient at fiberTotient
  have hMap {k : ℕ} (hk : k ∈ G) : k % m ∈ F := by
    obtain ⟨hR, hmC⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, hResidue⟩ := Finset.mem_filter.mp hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hm),
      (Nat.mod_mod_of_dvd k hd).trans hResidue, (coprime_remainder k m).mpr hmC⟩
  have hFiber {b : ℕ} (hb : b ∈ F) :
      G.filter (fun k => k % m = b) = (Finset.range (n + 1)).filter (fun k => k % m = b) := by
    ext k
    simp only [G, R, Finset.mem_filter]
    refine ⟨fun h => ⟨h.1.1.1, h.2⟩, ?_⟩
    intro h
    obtain ⟨_, hbQ, hcM⟩ := Finset.mem_filter.mp hb
    have hResidue : k % q = a := by rw [← Nat.mod_mod_of_dvd k hd, h.2, hbQ]
    have hUnit : k.Coprime m := (coprime_remainder k m).mp (h.2.symm ▸ hcM)
    exact ⟨⟨⟨h.1, hResidue⟩, hUnit⟩, h.2⟩
  have hGroup : (∑ b ∈ F, psi m b n) = ∑ k ∈ G, Λ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun k hk => hMap hk) Λ]
    apply Finset.sum_congr rfl
    intro b hb
    have hbLt : b < m := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    unfold psi
    change (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = b % m), Λ k) = _
    rw [Nat.mod_eq_of_lt hbLt, hFiber hb]
  have hSplit : (∑ b ∈ F, psi m b n) + (∑ k ∈ B, Λ k) = psi q a n := by
    rw [hGroup]
    unfold psi
    change _ = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = a % q), Λ k
    rw [Nat.mod_eq_of_lt ha]
    exact Finset.sum_filter_add_sum_filter_not R (fun k => k.Coprime m) Λ
  have hBadSupport {k : ℕ} (hk : k ∈ B) (hkPower : IsPrimePow k) : p ∣ k := by
    obtain ⟨hkR, hkBad⟩ := Finset.mem_filter.mp hk
    have hkResidue := (Finset.mem_filter.mp hkR).2
    have hkQ : k.Coprime q := (coprime_remainder k q).mp (hkResidue.symm ▸ hc)
    obtain ⟨r, e, hr, he, rfl⟩ := (isPrimePow_nat_iff k).mp hkPower
    have hmDvd : r ∣ m := by
      by_contra hNot
      exact hkBad ((hr.coprime_iff_not_dvd.mpr hNot).pow_left e)
    have hPowDvd : r ∣ r ^ e := dvd_pow_self r he.ne'
    have hqNot : ¬ r ∣ q := fun h => hr.not_dvd_one (hkQ ▸ Nat.dvd_gcd hPowDvd h)
    have hrEq := extraPrime r (Nat.mem_primeFactors.mpr ⟨hr, hmDvd, hm.ne'⟩) hqNot
    exact hrEq ▸ hPowDvd
  have hBad : (∑ k ∈ B, Λ k) ≤ Real.log (n : ℝ) := by
    calc
      _ = ∑ k ∈ B.filter IsPrimePow, Λ k := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hNot =>
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun h =>
            hNot (Finset.mem_filter.mpr ⟨hk, h⟩)))
      _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => p ∣ k), Λ k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨hB, hPow⟩ := Finset.mem_filter.mp hk
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1, hBadSupport hB hPow⟩
        · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ _ := prime_multiples_sum_le_log p n hp hn
  have hBadNonneg : 0 ≤ ∑ k ∈ B, Λ k :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hPos : 0 < m.totient := Nat.totient_pos.mpr hm
  have hFiberPos : 0 < F.card := by rw [fiberTotient] at hPos; exact Nat.pos_of_mul_pos_right hPos
  have hQPos : 0 < q.totient := Nat.totient_pos.mpr hq
  have hCenter : (F.card : ℝ) * ((n : ℝ) / m.totient) = (n : ℝ) / q.totient := by
    rw [fiberTotient]
    push_cast
    field_simp [show (F.card : ℝ) ≠ 0 by exact_mod_cast hFiberPos.ne',
      show (q.totient : ℝ) ≠ 0 by exact_mod_cast hQPos.ne']
  have hErr : psi q a n - (n : ℝ) / q.totient =
      (∑ b ∈ F, (psi m b n - (n : ℝ) / m.totient)) + ∑ k ∈ B, Λ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hCenter, ← hSplit]
    ring
  rw [hErr]
  calc
    _ ≤ |∑ b ∈ F, (psi m b n - (n : ℝ) / m.totient)| + |∑ k ∈ B, Λ k| := abs_add_le _ _
    _ ≤ (∑ b ∈ F, |psi m b n - (n : ℝ) / m.totient|) + Real.log (n : ℝ) :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (by rwa [abs_of_nonneg hBadNonneg])
    _ ≤ (∑ _b ∈ F, Real.sqrt (n : ℝ)) + Real.log (n : ℝ) :=
      add_le_add (Finset.sum_le_sum bounds) le_rfl
    _ ≤ margin n := by
      unfold margin
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast fiberCap)
        (Real.sqrt_nonneg _)) le_rfl

def DirectModulus (m : ℕ) : Prop := m = 24 ∨ (54 ≤ m ∧ m ≤ 104 ∧ Even m)

instance (m : ℕ) : Decidable (DirectModulus m) := inferInstanceAs (Decidable (_ ∨ _))

def liftedModulus : ℕ → ℕ
  | 4 | 6 | 8 | 12 | 24 => 24
  | 10 | 20 | 30 => 60
  | 14 | 28 => 56
  | 16 | 32 => 64
  | 18 => 54
  | 22 => 66
  | 26 => 78
  | 34 => 68
  | 36 => 72
  | 38 => 76
  | 40 => 80
  | 42 => 84
  | 44 => 88
  | 46 => 92
  | 48 => 96
  | 50 => 100
  | 52 => 104
  | n => n

def liftedPrime : ℕ → ℕ
  | 4 | 8 | 10 | 20 | 22 | 26 => 3
  | _ => 2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem lift_certificate : ∀ q : Fin 54, 3 ≤ q.val → Even q.val →
    let m := liftedModulus q.val
    let p := liftedPrime q.val
    DirectModulus m ∧ 0 < m ∧ q.val ∣ m ∧ p.Prime ∧
      (∀ r ∈ m.primeFactors, ¬ r ∣ q.val → r = p) ∧
      ∀ a : Fin 54, a.val < q.val → a.val.Coprime q.val →
        let f := residueFiber q.val m a.val
        m.totient = f.card * q.val.totient ∧ f.card ≤ 4 := by decide +kernel

theorem frozen_from_27_moduli
    (direct : ∀ m a n : ℕ, DirectModulus m → a < m → a.Coprime m →
      10 ^ 11 < n → n ≤ 10 ^ 12 →
      |psi m a n - (n : ℝ) / m.totient| ≤ Real.sqrt n) : Frozen := by
  intro q a n hq hqUpper hEven ha hc _ hnUpper hnLower
  have hn : 1 ≤ n := by omega
  change |psi q a n - (n : ℝ) / q.totient| ≤ margin n
  by_cases hHigh : 54 ≤ q
  · have hq104 : q ≤ 104 := by
      have := Nat.even_iff.mp hEven
      omega
    have hSource := direct q a n (Or.inr ⟨hHigh, hq104, hEven⟩) ha hc hnLower hnUpper
    apply hSource.trans
    have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold margin
    linarith only [Real.sqrt_nonneg (n : ℝ), Real.log_nonneg hnReal]
  · let i : Fin 54 := ⟨q, by omega⟩
    let j : Fin 54 := ⟨a, by omega⟩
    obtain ⟨hM, hm, hDvd, hP, hExtra, hAll⟩ := lift_certificate i hq hEven
    obtain ⟨hTotient, hCap⟩ := hAll j ha hc
    refine project_bound (by omega) hm hDvd ha hc hn hP hExtra hTotient hCap ?_
    intro b hb
    obtain ⟨hbRange, _, hbCoprime⟩ := Finset.mem_filter.mp hb
    exact direct _ b n hM (Finset.mem_range.mp hbRange) hbCoprime hnLower hnUpper

#print axioms GoldbachWindow.project_bound
#print axioms GoldbachWindow.frozen_from_27_moduli

end GoldbachWindow
