-- Adapted under Apache 2.0 from CGandGameEngineLearner/goldbach-proofs, commit cbc50640996a5a6369f6559695539366ca8a0263, lean/Conjectures/Goldbach/KcDeviationComparisonEquivalence/IntervalSieve.lean (SHA256 2F005088AF5A2A09D97C6D2C1D122D92E121EB51A7DDE2660D84FED1EA1BC2B8).
-- Only the 2D sieve part is retained. Use our BlueBrun import instead of CentralSieveUpper.
import BlueBrun
namespace KcDev.IntervalSieve
open scoped BigOperators ComplexConjugate
open Finset Filter OAI.Problem337
noncomputable section
/-! ### 2D Shifted-Interval Prime-Pair Upper Sieve via CentralSieveUpper -/

theorem shifted_root_count_eq (d r : ℕ) [NeZero r] :
    (Finset.univ.filter (fun x : ZMod r => x * (x + (d : ZMod r)) = 0)).card =
      goldbachSieveRootCount d r := by
  rw [goldbachSieveRootCount_eq_filter_card]
  refine Finset.card_bij (fun x _ => -x) ?_ ?_ ?_
  · intro x hx
    have h0 : x * (x + (d : ZMod r)) = 0 := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    calc
      (-x) * ((d : ZMod r) - (-x)) = -(x * (x + (d : ZMod r))) := by ring
      _ = 0 := by rw [h0, neg_zero]
  · intro x1 _ x2 _ h
    exact neg_inj.mp h
  · intro y hy
    have h0 : y * ((d : ZMod r) - y) = 0 := (Finset.mem_filter.mp hy).2
    refine ⟨-y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg y⟩
    calc
      (-y) * ((-y) + (d : ZMod r)) = -(y * ((d : ZMod r) - y)) := by ring
      _ = 0 := by rw [h0, neg_zero]

theorem shifted_prime_pairs_2d :
    ∃ L0 : ℕ, 4 ≤ L0 ∧ ∀ a L d : ℕ, L0 ≤ L → 0 < d → 2 ∣ d →
      (((Finset.Ico a (a + L)).filter (fun m => Nat.Prime m ∧ Nat.Prime (m + d))).card : ℝ) ≤
        4114 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp CentralSelberg.scales
  refine ⟨max X 4, le_max_right _ _, ?_⟩
  intro a L d hL hdpos hd2
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  have hLlogpos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  obtain ⟨y, hy2, hlogL, herr⟩ := hX L ((le_max_left _ _).trans hL)
  let P := primorial y
  let A := Finset.Ico a (a + L)
  let s := PrimePairSieve.imageSieve A (fun x => x * (x + d)) P (squarefree_primorial y)
    (goldbachSieveDensity d) (goldbachSieveDensity_isMultiplicative d)
    (fun p hp _ => goldbachSieveDensity_prime_pos d p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one d p hp (fun _ => hd2))
  have hnorm_eq : SelbergOptimal.normalizer s (y ^ 8) =
      GoldbachSelberg.denominator d P (y ^ 8) := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have hrem_bound : ∀ r1 ∈ P.divisors, ∀ r2 ∈ P.divisors,
      |s.rem (Nat.lcm r1 r2)| ≤ (2 : ℝ) ^ r1.primeFactors.card * (2 : ℝ) ^ r2.primeFactors.card := by
    intro r1 hr1 r2 hr2
    have hr10 : r1 ≠ 0 := (Nat.pos_of_mem_divisors hr1).ne'
    have hr20 : r2 ≠ 0 := (Nat.pos_of_mem_divisors hr2).ne'
    let : NeZero r1 := ⟨hr10⟩
    let : NeZero r2 := ⟨hr20⟩
    let : NeZero (Nat.lcm r1 r2) := ⟨Nat.lcm_ne_zero hr10 hr20⟩
    have hrem : |s.rem (Nat.lcm r1 r2)| ≤ (goldbachSieveRootCount d (Nat.lcm r1 r2) : ℝ) := by
      rw [PrimePairSieve.imageSieve_rem]
      have hcardA : A.card = L := by dsimp [A]; rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      have hfilt : A.filter (fun x => Nat.lcm r1 r2 ∣ x * (x + d)) =
          A.filter (fun x : ℕ => (x : ZMod (Nat.lcm r1 r2)) * ((x : ZMod (Nat.lcm r1 r2)) + (d : ZMod (Nat.lcm r1 r2))) = 0) := by
        refine Finset.filter_congr fun x _ => ?_
        rw [← Nat.cast_add, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      rw [hfilt, hcardA, goldbachSieveDensity_apply]
      have hdisc := zmod_predicate_Ico_discrepancy (Nat.lcm r1 r2)
        (fun x : ZMod (Nat.lcm r1 r2) => x * (x + (d : ZMod (Nat.lcm r1 r2))) = 0) a L
      rw [shifted_root_count_eq d (Nat.lcm r1 r2)] at hdisc
      convert hdisc using 2
      ring
    have ha2 := goldbachSieveRootCount_le_two_pow d r1
      ((squarefree_primorial y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hr1))
    have hb2 := goldbachSieveRootCount_le_two_pow d r2
      ((squarefree_primorial y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hr2))
    calc
      |s.rem (Nat.lcm r1 r2)| ≤ (goldbachSieveRootCount d (Nat.lcm r1 r2) : ℝ) := hrem
      _ ≤ (goldbachSieveRootCount d r1 : ℝ) * (goldbachSieveRootCount d r2 : ℝ) := by
          exact_mod_cast goldbachSieveRootCount_lcm_le d r1 r2
      _ ≤ (2 : ℝ) ^ r1.primeFactors.card * (2 : ℝ) ^ r2.primeFactors.card := by
          exact_mod_cast Nat.mul_le_mul ha2 hb2
  have hz1 : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hsieve := SelbergOptimal.siftedSum_le_log_error s hz1 hrem_bound
  rw [hnorm_eq, PrimePairSieve.imageSieve_siftedSum] at hsieve
  have hmass : s.totalMass = (L : ℝ) := by
    simp [s, PrimePairSieve.imageSieve, A, Nat.card_Ico]
  rw [hmass] at hsieve
  have hsub : A.filter (fun m => Nat.Prime m ∧ Nat.Prime (m + d)) ⊆
      A.filter (fun x => P.Coprime (x * (x + d))) ∪
        (P.primeFactors ∪ P.primeFactors.image (fun p => p - d)) := by
    intro m hm
    obtain ⟨hmA, hpm, hpmd⟩ := Finset.mem_filter.mp hm
    by_cases h1 : m ∣ P
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hpm, h1, primorial_ne_zero y⟩))
    by_cases h2 : m + d ∣ P
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
      exact ⟨m + d, Nat.mem_primeFactors.mpr ⟨hpmd, h2, primorial_ne_zero y⟩, Nat.add_sub_cancel m d⟩
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmA, ?_⟩)
      exact (hpm.coprime_iff_not_dvd.mpr h1).symm.mul_right (hpmd.coprime_iff_not_dvd.mpr h2).symm
  have hcard_le : ((A.filter (fun m => Nat.Prime m ∧ Nat.Prime (m + d))).card : ℝ) ≤
      ((A.filter (fun x => P.Coprime (x * (x + d)))).card : ℝ) + 2 * (y : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (P.primeFactors ∪ P.primeFactors.image (fun p => p - d)).card ≤ 2 * P.primeFactors.card := by
      have hu := Finset.card_union_le P.primeFactors (P.primeFactors.image (fun p => p - d))
      have hi := Finset.card_image_le (s := P.primeFactors) (f := fun p => p - d)
      omega
    have h3 : P.primeFactors.card ≤ y := by
      rw [primeFactors_primorial]
      have hsuby : y.primesLE ⊆ Finset.Icc 1 y := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, (Nat.mem_primesLE.mp hp).1⟩
      exact (Finset.card_le_card hsuby).trans_eq (by simp)
    exact_mod_cast (h1.trans (Nat.add_le_add_left (h2.trans (by omega)) _))
  let D := GoldbachSelberg.denominator d P (y ^ 8)
  have hD : 0 < D := GoldbachSelberg.denominator_pos d P hd2 (squarefree_primorial y) hz1
  have hsing := CentralSelberg.singular_one_le d
  have hDen : (Real.log (L : ℝ)) ^ 2 ≤ 4096 * CentralSelberg.singular d * D := by
    have hsq := pow_le_pow_left₀ hLlogpos.le hlogL 2
    have hEu := CentralSelberg.euler_mass d y hd2 hdpos
    have hcut := CentralSelberg.retained d y hd2 hy2
    change _ ≤ 2 * CentralSelberg.singular d * CentralSelberg.mass d y at hEu
    change CentralSelberg.mass d y ≤ 2 * D at hcut
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut (a := CentralSelberg.singular d) (by linarith)]
  have hmain : (L : ℝ) / D ≤ 4096 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ hD (sq_pos_of_pos hLlogpos)]
    have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have herr_div : ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ) ≤
      18 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hLlogpos)]
    have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    have h18 : 18 * (L : ℝ) ≤ 18 * (L : ℝ) * CentralSelberg.singular d := by nlinarith
    exact herr.trans h18
  dsimp only [A] at hcard_le
  have hsum4114 : 4096 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 +
      18 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 =
      4114 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by ring
  linarith

end
end KcDev.IntervalSieve
#print axioms KcDev.IntervalSieve.shifted_prime_pairs_2d
