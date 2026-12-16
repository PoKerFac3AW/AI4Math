-- Adapted under Apache 2.0 from CGandGameEngineLearner/goldbach-proofs, commit cbc50640996a5a6369f6559695539366ca8a0263, lean/Conjectures/Goldbach/KcDeviationComparisonEquivalence/IntervalSieve.lean (SHA256 2F005088AF5A2A09D97C6D2C1D122D92E121EB51A7DDE2660D84FED1EA1BC2B8).
-- Only the 1D sieve part is retained. Use our BluePair import instead of CentralSieveUpper.
import BluePair
namespace KcDev.IntervalSieve

open scoped BigOperators ComplexConjugate
open Finset Filter OAI.Problem337

noncomputable section

/-! ### 1D Shifted-Interval Brun-Titchmarsh via CentralSieveUpper -/

def invDensity : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else (d : ℝ)⁻¹
  map_zero' := by simp

@[simp] theorem invDensity_apply {d : ℕ} (hd : d ≠ 0) : invDensity d = (d : ℝ)⁻¹ := by
  simp [invDensity, hd]

theorem invDensity_isMultiplicative : invDensity.IsMultiplicative := by
  constructor
  · simp [invDensity]
  · intro a b _
    by_cases ha : a = 0
    · simp [ha, invDensity]
    by_cases hb : b = 0
    · simp [hb, invDensity]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp [invDensity, ha, hb, hab, mul_comm]

theorem invDensity_prime_pos {p : ℕ} (hp : Nat.Prime p) : 0 < invDensity p := by
  rw [invDensity_apply hp.ne_zero]
  exact inv_pos.mpr (by exact_mod_cast hp.pos)

theorem invDensity_prime_lt_one {p : ℕ} (hp : Nat.Prime p) : invDensity p < 1 := by
  rw [invDensity_apply hp.ne_zero]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

def wgt1 (p : ℕ) : ℝ := invDensity p * (1 - invDensity p)⁻¹

theorem wgt1_pos {p : ℕ} (hp : Nat.Prime p) : 0 < wgt1 p := by
  unfold wgt1
  have h1 := invDensity_prime_pos hp
  have h2 := invDensity_prime_lt_one hp
  exact mul_pos h1 (inv_pos.mpr (by linarith))

theorem one_add_wgt1_eq {p : ℕ} (hp : Nat.Prime p) :
    1 + wgt1 p = (1 - (p : ℝ)⁻¹)⁻¹ := by
  unfold wgt1
  rw [invDensity_apply hp.ne_zero]
  have hne : 1 - (p : ℝ)⁻¹ ≠ 0 := by
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    linarith
  field_simp [hne]
  ring

theorem wgt1_ratio {p : ℕ} (hp : Nat.Prime p) :
    wgt1 p / (1 + wgt1 p) = (p : ℝ)⁻¹ := by
  rw [one_add_wgt1_eq hp]
  unfold wgt1
  rw [invDensity_apply hp.ne_zero]
  have hne : 1 - (p : ℝ)⁻¹ ≠ 0 := by
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    linarith
  field_simp [hne]

def denom1 (y z : ℕ) : ℝ :=
  ∑ d ∈ (primorial y).divisors, if d ≤ z then
    invDensity d * ∏ p ∈ d.primeFactors, (1 - invDensity p)⁻¹ else 0

theorem denom1_as_sum (y z : ℕ) :
    denom1 y z = ∑ t ∈ y.primesLE.powerset,
      if (∏ p ∈ t, p) ≤ z then ∏ p ∈ t, wgt1 p else 0 := by
  classical
  let P := primorial y
  have hprime (t : Finset ℕ) (ht : t ∈ y.primesLE.powerset) : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp ht hp)
  have hfac (t : Finset ℕ) (ht : t ∈ y.primesLE.powerset) : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod (hprime t ht)
  have hmap : P.divisors = y.primesLE.powerset.image (fun t => ∏ p ∈ t, p) := by
    ext d
    constructor
    · intro hd
      have hsq := (squarefree_primorial y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (primorial_ne_zero y)
      rw [primeFactors_primorial] at hmono
      exact Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hmono,
        Nat.prod_primeFactors_of_squarefree hsq⟩
    · intro hd
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr
        ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht), primorial_ne_zero y⟩
  unfold denom1
  change (∑ d ∈ P.divisors, _) = _
  rw [hmap, Finset.sum_image (fun a ha b hb hh =>
    (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs
  · rw [hfac t ht, invDensity_isMultiplicative.map_prod_of_prime t (hprime t ht)]
    exact (Finset.prod_mul_distrib).symm
  · rfl

theorem retained1 {y : ℕ} (hy : 2 ≤ y) :
    Real.log ((y : ℝ) + 1) ≤ 2 * denom1 y (y ^ 8) := by
  let T := y.primesLE.powerset
  let W : Finset ℕ → ℝ := fun t => ∏ p ∈ t, wgt1 p
  let M1 : ℝ := ∏ p ∈ y.primesLE, (1 + wgt1 p)
  have hM1_ge : Real.log ((y : ℝ) + 1) ≤ M1 := by
    refine (CentralSelberg.harmonic_product y).trans_eq ?_
    refine Finset.prod_congr rfl fun p hp => ?_
    exact (one_add_wgt1_eq (Nat.prime_of_mem_primesLE hp)).symm
  have wp (t : Finset ℕ) (ht : t ∈ T) : 0 ≤ W t :=
    Finset.prod_nonneg fun p hp => (wgt1_pos (Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp ht hp))).le
  have htotal : (∑ t ∈ T, W t) = M1 := (Finset.prod_one_add _).symm
  have hheavy (t : Finset ℕ) (ht : t ∈ T) :
      (if y ^ 8 < (∏ p ∈ t, p) then W t else 0) * (8 * Real.log (y : ℝ)) ≤
        W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ) := by
    have hip : 0 < ∏ p ∈ t, p := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp ht hp)).pos
    split_ifs with hl
    · refine mul_le_mul_of_nonneg_left ?_ (wp t ht)
      have hlog := Real.log_le_log (show (0 : ℝ) < ((y ^ 8 : ℕ) : ℝ) by positivity)
        (show ((y ^ 8 : ℕ) : ℝ) ≤ ((∏ p ∈ t, p : ℕ) : ℝ) by exact_mod_cast hl.le)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hlog
    · rw [zero_mul]
      exact mul_nonneg (wp t ht) (Real.log_nonneg (by exact_mod_cast hip))
  have hmean := CentralSelberg.powerset_moment y.primesLE wgt1 (fun p => Real.log (p : ℝ))
    (fun p hp => (wgt1_pos (Nat.prime_of_mem_primesLE hp)).le)
  have hsumlog (t : Finset ℕ) (ht : t ∈ T) :
      Real.log ((∏ p ∈ t, p : ℕ) : ℝ) = ∑ p ∈ t, Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp ht hp)).ne_zero
  have hbound : (∑ p ∈ y.primesLE, wgt1 p / (1 + wgt1 p) * Real.log (p : ℝ)) ≤ 4 * Real.log (y : ℝ) := by
    calc
      ∑ p ∈ y.primesLE, wgt1 p / (1 + wgt1 p) * Real.log (p : ℝ)
        = ∑ p ∈ y.primesLE, Real.log (p : ℝ) / (p : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [wgt1_ratio (Nat.prime_of_mem_primesLE hp), inv_mul_eq_div]
      _ ≤ 2 * Real.log (y : ℝ) := CentralSelberg.weighted_harmonic y (by omega)
      _ ≤ 4 * Real.log (y : ℝ) := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast (show 1 ≤ y by omega))
          linarith
  have hM1_nonneg : 0 ≤ M1 := Finset.prod_nonneg fun p hp => by
    linarith [wgt1_pos (Nat.prime_of_mem_primesLE hp)]
  have hmoment : (∑ t ∈ T, W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) ≤ M1 * (4 * Real.log (y : ℝ)) := by
    calc
      ∑ t ∈ T, W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)
        = ∑ t ∈ y.primesLE.powerset, (∏ p ∈ t, wgt1 p) * (∑ p ∈ t, Real.log (p : ℝ)) :=
          Finset.sum_congr rfl fun t ht => by rw [hsumlog t ht]
      _ = M1 * ∑ p ∈ y.primesLE, wgt1 p / (1 + wgt1 p) * Real.log (p : ℝ) := hmean
      _ ≤ M1 * (4 * Real.log (y : ℝ)) := mul_le_mul_of_nonneg_left hbound hM1_nonneg
  have hdiff : (∑ t ∈ T, if y ^ 8 < (∏ p ∈ t, p) then W t else 0) = M1 - denom1 y (y ^ 8) := by
    rw [← htotal, denom1_as_sum y (y ^ 8), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (∏ p ∈ t, p) ≤ y ^ 8
    · simp [h, not_lt.mpr h, W]
    · have hgt : y ^ 8 < ∏ p ∈ t, p := lt_of_not_ge h
      simp [h, hgt, W]
  have hh := (Finset.sum_le_sum hheavy).trans hmoment
  rw [← Finset.sum_mul, hdiff] at hh
  have hl : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hM1_le : M1 ≤ 2 * denom1 y (y ^ 8) := by
    apply le_of_mul_le_mul_right (a := Real.log (y : ℝ)) _ hl
    linarith only [hh]
  exact hM1_ge.trans hM1_le

theorem brun_titchmarsh_1d :
    ∃ L0 : ℕ, 4 ≤ L0 ∧ ∀ a L : ℕ, L0 ≤ L →
      (((Finset.Ico a (a + L)).filter Nat.Prime).card : ℝ) ≤ 100 * (L : ℝ) / Real.log (L : ℝ) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp CentralSelberg.scales
  refine ⟨max X 4, le_max_right _ _, ?_⟩
  intro a L hL
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  have hLlog1 : 1 ≤ Real.log (L : ℝ) := by
    have h4 : Real.exp 1 ≤ (L : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
      linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h4
  have hLlogpos : 0 < Real.log (L : ℝ) := by linarith
  obtain ⟨y, hy2, hlogL, herr⟩ := hX L ((le_max_left _ _).trans hL)
  let P := primorial y
  let A := Finset.Ico a (a + L)
  let s := PrimePairSieve.imageSieve A id P (squarefree_primorial y) invDensity
    invDensity_isMultiplicative (fun p hp _ => invDensity_prime_pos hp)
    (fun p hp _ => invDensity_prime_lt_one hp)
  have hnorm_eq : SelbergOptimal.normalizer s (y ^ 8) = denom1 y (y ^ 8) := by
    unfold SelbergOptimal.normalizer denom1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have hrem_bound : ∀ r1 ∈ P.divisors, ∀ r2 ∈ P.divisors,
      |s.rem (Nat.lcm r1 r2)| ≤ (2 : ℝ) ^ r1.primeFactors.card * (2 : ℝ) ^ r2.primeFactors.card := by
    intro r1 hr1 r2 hr2
    have hd0 : Nat.lcm r1 r2 ≠ 0 :=
      Nat.lcm_ne_zero (Nat.pos_of_mem_divisors hr1).ne' (Nat.pos_of_mem_divisors hr2).ne'
    let : NeZero (Nat.lcm r1 r2) := ⟨hd0⟩
    have hrem : s.rem (Nat.lcm r1 r2) =
        ((A.filter (fun x => Nat.lcm r1 r2 ∣ x)).card : ℝ) -
          (L : ℝ) * ((Finset.univ.filter (fun x : ZMod (Nat.lcm r1 r2) => x = 0)).card : ℝ) /
            (Nat.lcm r1 r2 : ℝ) := by
      rw [PrimePairSieve.imageSieve_rem, invDensity_apply hd0]
      have hcardA : A.card = L := by dsimp [A]; rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      have hcard0 : (Finset.univ.filter (fun x : ZMod (Nat.lcm r1 r2) => x = 0)).card = 1 := by
        have : Finset.univ.filter (fun x : ZMod (Nat.lcm r1 r2) => x = 0) = {0} := by ext x; simp
        rw [this, Finset.card_singleton]
      rw [hcardA, hcard0]
      simp [div_eq_mul_inv, mul_comm]
    have hfilt : A.filter (fun x => Nat.lcm r1 r2 ∣ x) =
        A.filter (fun x : ℕ => (x : ZMod (Nat.lcm r1 r2)) = 0) := by
      refine Finset.filter_congr fun x _ => (ZMod.natCast_eq_zero_iff x _).symm
    have hdisc := zmod_predicate_Ico_discrepancy (Nat.lcm r1 r2)
      (fun x : ZMod (Nat.lcm r1 r2) => x = 0) a L
    have hcard0 : (Finset.univ.filter (fun x : ZMod (Nat.lcm r1 r2) => x = 0)).card = 1 := by
      have : Finset.univ.filter (fun x : ZMod (Nat.lcm r1 r2) => x = 0) = {0} := by ext x; simp
      rw [this, Finset.card_singleton]
    rw [hrem, hfilt]
    refine hdisc.trans ?_
    rw [hcard0, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r1.primeFactors.card := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ r2.primeFactors.card := one_le_pow₀ (by norm_num)
    nlinarith
  have hz1 : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hsieve := SelbergOptimal.siftedSum_le_log_error s hz1 hrem_bound
  rw [hnorm_eq, PrimePairSieve.imageSieve_siftedSum] at hsieve
  have hmass : s.totalMass = (L : ℝ) := by
    simp [s, PrimePairSieve.imageSieve, A, Nat.card_Ico]
  rw [hmass] at hsieve
  have hsub : A.filter Nat.Prime ⊆ A.filter (fun x => P.Coprime x) ∪ P.primeFactors := by
    intro p hp
    obtain ⟨hpA, hpr⟩ := Finset.mem_filter.mp hp
    by_cases hdvd : p ∣ P
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, primorial_ne_zero y⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hpA, (hpr.coprime_iff_not_dvd.mpr hdvd).symm⟩)
  have hcard_le : ((A.filter Nat.Prime).card : ℝ) ≤
      ((A.filter (fun x => P.Coprime x)).card : ℝ) + (y : ℝ) := by
    have h1 : (A.filter Nat.Prime).card ≤ (A.filter (fun x => P.Coprime x)).card + P.primeFactors.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : P.primeFactors.card ≤ y := by
      rw [primeFactors_primorial]
      have hsuby : y.primesLE ⊆ Finset.Icc 1 y := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, (Nat.mem_primesLE.mp hp).1⟩
      exact (Finset.card_le_card hsuby).trans_eq (by simp)
    exact_mod_cast (h1.trans (Nat.add_le_add_left h2 _))
  have hDpos : 0 < denom1 y (y ^ 8) := by
    rw [← hnorm_eq]
    exact SelbergOptimal.normalizer_pos s hz1
  have hDlow : Real.log (L : ℝ) ≤ 64 * denom1 y (y ^ 8) := by
    have hret := retained1 hy2
    linarith
  have hmain : (L : ℝ) / denom1 y (y ^ 8) ≤ 64 * (L : ℝ) / Real.log (L : ℝ) := by
    rw [div_le_div_iff₀ hDpos hLlogpos]
    have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have herr_div : ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ) ≤
      18 * (L : ℝ) / Real.log (L : ℝ) := by
    have hsq : Real.log (L : ℝ) ≤ (Real.log (L : ℝ)) ^ 2 := by nlinarith
    have h1 : (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) *
        Real.log (L : ℝ) ≤ 18 * (L : ℝ) := by
      have hnonneg : 0 ≤ ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ) := by
        have : 0 ≤ Real.log ((y ^ 8 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hz1)
        positivity
      have hle2 : ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ) ≤
          ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) y]
      calc
        (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) * Real.log (L : ℝ)
          ≤ (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ)) *
              (Real.log (L : ℝ)) ^ 2 :=
            mul_le_mul hle2 hsq hLlogpos.le (by linarith)
        _ ≤ 18 * (L : ℝ) := herr
    exact (le_div_iff₀ hLlogpos).mpr h1
  have h82 : 64 * (L : ℝ) / Real.log (L : ℝ) + 18 * (L : ℝ) / Real.log (L : ℝ) ≤
      100 * (L : ℝ) / Real.log (L : ℝ) := by
    have hnn : 0 ≤ (L : ℝ) / Real.log (L : ℝ) := by positivity
    rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
    linarith
  dsimp only [A, id] at hsieve hcard_le
  linarith

end
end KcDev.IntervalSieve
#print axioms KcDev.IntervalSieve.brun_titchmarsh_1d
