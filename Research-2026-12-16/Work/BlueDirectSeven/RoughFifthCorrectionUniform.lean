import RoughFifthCorrectionBounds
import RoughFifthShortAbel
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open Finset Filter

namespace RoughFifthSwitch

private theorem correctionPrimeExtra_le_two_scales
    (N p : ℕ) (hp : p.Prime) (α r B : ℝ) (hB : 0 < B)
    (hden : (p : ℝ)^r/B ≤ (p : ℝ)^(1-α)-1) :
    correctionPrimeExtra N α p ≤
      2*B/(p : ℝ)^(r+1) + (if p ∣ N then B/(p : ℝ)^r else 0) := by
  let x : ℝ := p
  have hX : 1 < x := by dsimp [x]; exact_mod_cast hp.one_lt
  have hx0 := zero_lt_one.trans hX
  have hx2 : 2 ≤ x := by dsimp [x]; exact_mod_cast hp.two_le
  have hTiny : 0 < x^r/B := by positivity
  have hRecip : 1/(x^(1-α)-1) ≤ B/x^r := by
    calc
      _ ≤ 1/(x^r/B) := div_le_div_of_nonneg_left zero_le_one hTiny hden
      _ = _ := by rw [one_div, inv_div]
  have hRecipP : 1/(x-1) ≤ 2/x := by
    apply (div_le_div_iff₀ (sub_pos.mpr hX) hx0).mpr
    linarith only [hx2]
  have he : x^(r+1) = x^r*x := by rw [Real.rpow_add hx0, Real.rpow_one]
  by_cases hd : p ∣ N
  · simp only [correctionPrimeExtra, hd, ite_true]
    change _ ≤ 2*B/x^(r+1)+B/x^r
    exact hRecip.trans (le_add_of_nonneg_left (by positivity))
  · simp only [correctionPrimeExtra, hd, ite_false, add_zero]
    change (1/(x-1))/(x^(1-α)-1) ≤ 2*B/x^(r+1)
    calc
      _ = (1/(x-1))*(1/(x^(1-α)-1)) := by ring
      _ ≤ (2/x)*(B/x^r) := mul_le_mul hRecipP hRecip (div_nonneg zero_le_one (hTiny.trans_le hden).le) (by positivity)
      _ = _ := by rw [he]; ring

private theorem pow_three_quarters_lower {x : ℝ} (hx : 2 ≤ x) :
    3/2 ≤ x^(3/4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 3/2) (by positivity)
    (by decide : 4 ≠ 0)).mp
  have hp : (2 : ℝ)^3 ≤ x^3 := by gcongr
  calc
    _ ≤ (2 : ℝ)^3 := by norm_num
    _ ≤ x^3 := hp
    _ = _ := by
      rw [← Real.rpow_natCast (x^(3/4 : ℝ)) 4, ← Real.rpow_mul hx0.le]
      norm_num

private theorem correctionPrimeExtra_unweighted (N p : ℕ) (hp : p.Prime) :
    correctionPrimeExtra N 0 p ≤ 4/(p : ℝ)^2 + (if p ∣ N then 2/(p : ℝ) else 0) := by
  have h := correctionPrimeExtra_le_two_scales N p hp 0 1 2 (by norm_num) (by
    simp only [sub_zero, Real.rpow_one]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith)
  simpa only [Real.rpow_one, Real.rpow_two, one_add_one_eq_two, show (2 : ℝ)*2 = 4 by norm_num] using h

private theorem correctionPrimeExtra_quarter (N p : ℕ) (hp : p.Prime) :
    correctionPrimeExtra N (1/4 : ℝ) p ≤
      6/(p : ℝ)^(7/4 : ℝ) + (if p ∣ N then 3/(p : ℝ)^(3/4 : ℝ) else 0) := by
  have h := correctionPrimeExtra_le_two_scales N p hp (1/4) (3/4) 3 (by norm_num) (by
    rw [show (1 : ℝ)-1/4 = 3/4 by norm_num]
    have hb := pow_three_quarters_lower (show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp.two_le)
    linarith)
  norm_num at h
  exact h

private theorem primeBelow_sum_le_all (N X : ℕ) (hN : 0 < N)
    (A B f : ℕ → ℝ) (hA : Summable A) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hf : ∀ p, p.Prime → f p ≤ A p+(if p ∣ N then B p else 0)) :
    (∑ p ∈ X.primesBelow, f p) ≤ (∑' n, A n) + ∑ p ∈ N.primeFactors, B p := by
  classical
  have hsub : (X.primesBelow.filter (fun p => p ∣ N)) ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hP, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesBelow hP, hd, hN.ne'⟩
  calc
    _ ≤ ∑ p ∈ X.primesBelow, (A p+(if p ∣ N then B p else 0)) :=
      sum_le_sum (fun p hp => hf p (Nat.prime_of_mem_primesBelow hp))
    _ = (∑ p ∈ X.primesBelow, A p) + ∑ p ∈ X.primesBelow.filter (fun p => p ∣ N), B p := by
      rw [sum_add_distrib, sum_filter]
    _ ≤ _ := add_le_add (hA.sum_le_tsum _ (fun p _ => hA0 p))
      (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hB0 p))

private theorem primeFactors_card_le_log_div (N : ℕ) (hN : 0 < N) :
    (N.primeFactors.card : ℝ) ≤ Real.log (N : ℝ)/Real.log 2 := by
  have h : 2^N.primeFactors.card ≤ N := calc
    _ = ∏ _p ∈ N.primeFactors, (2 : ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have hr : (2 : ℝ)^N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ)^N.primeFactors.card) hr
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

private theorem harm_sum_bound (m : ℕ) :
    (∑ n ∈ Icc 1 m, (1 : ℝ)/(n : ℝ)) ≤ 1+Real.log (m : ℝ) := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    using harmonic_le_one_add_log m

private theorem primeFactors_inv_bound (N : ℕ) (hN : 0 < N) (hL : 1 ≤ Real.log (N : ℝ)) :
    (∑ p ∈ N.primeFactors, (2 : ℝ)/(p : ℝ)) ≤
      2+2*Real.log (Real.log (N : ℝ))+2/Real.log 2 := by
  classical
  let L := Real.log (N : ℝ)
  let M := ⌊L⌋₊
  let P := N.primeFactors
  let Psmall := P.filter (fun p => p ≤ M)
  let Plarge := P.filter (fun p => M < p)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM : 1 ≤ M := (Nat.le_floor_iff hL0.le).mpr (by simpa using hL)
  have hML : (M : ℝ) ≤ L := Nat.floor_le hL0.le
  have hLogM : Real.log (M : ℝ) ≤ Real.log L :=
    Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hML
  have hSmall : (∑ p ∈ Psmall, (2 : ℝ)/(p : ℝ)) ≤ 2*(1+Real.log L) := by
    calc
      _ = 2*∑ p ∈ Psmall, (1 : ℝ)/(p : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl (fun p _ => by ring)
      _ ≤ 2*∑ p ∈ Icc 1 M, (1 : ℝ)/(p : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => by positivity)
        intro p hp
        obtain ⟨hpP, hpM⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpP).pos, hpM⟩
      _ ≤ _ := by nlinarith only [harm_sum_bound M, hLogM]
  have hLarge : (∑ p ∈ Plarge, (2 : ℝ)/(p : ℝ)) ≤ 2/Real.log 2 := by
    calc
      _ ≤ ∑ _p ∈ Plarge, (2 : ℝ)/L := by
        apply sum_le_sum
        intro p hp
        have hMp : M < p := (mem_filter.mp hp).2
        have hLp : L < p := (Nat.lt_floor_add_one L).trans_le (by exact_mod_cast hMp)
        exact div_le_div_of_nonneg_left (by norm_num) hL0 hLp.le
      _ = (Plarge.card : ℝ)*(2/L) := by simp [nsmul_eq_mul]
      _ ≤ (L/Real.log 2)*(2/L) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (by exact_mod_cast card_filter_le (s := P) (p := fun p => M < p) :
          (Plarge.card : ℝ) ≤ (P.card : ℝ)).trans (primeFactors_card_le_log_div N hN)
      _ = _ := by field_simp [hL0.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
                  <;> ring
  have hPart : ∑ p ∈ P, (2 : ℝ)/(p : ℝ) =
      (∑ p ∈ Psmall, (2 : ℝ)/(p : ℝ)) + ∑ p ∈ Plarge, (2 : ℝ)/(p : ℝ) := by
    simpa only [Psmall, Plarge, not_le] using
      (sum_filter_add_sum_filter_not P (fun p => p ≤ M) (fun p => (2 : ℝ)/(p : ℝ))).symm
  change (∑ p ∈ P, (2 : ℝ)/(p : ℝ)) ≤ 2+2*Real.log L+2/Real.log 2
  rw [hPart]
  linarith only [hSmall, hLarge]

/-- Uniform polylogarithmic control of the unweighted absolute
correction, including the primes dividing N. -/
theorem correction_norm_log_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N → 1 ≤ Real.log (N : ℝ) →
      Summable (correctionMomentWeight N 0) ∧
        (∑' n, correctionMomentWeight N 0 n) ≤ K*(Real.log (N : ℝ))^2 := by
  let A := fun n : ℕ => (4 : ℝ)/(n : ℝ)^2
  let B := (∑' n, A n) + 2+2/Real.log 2
  have hA : Summable A := by
    dsimp [A]
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (4 : ℝ))
  refine ⟨Real.exp B, Real.exp_pos _, ?_⟩
  intro N hN hL
  let L := Real.log (N : ℝ)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP (X : ℕ) : (∑ p ∈ X.primesBelow, correctionPrimeExtra N 0 p) ≤ B+2*Real.log L := by
    have h := (primeBelow_sum_le_all N X hN A (fun p => 2/(p : ℝ))
      (correctionPrimeExtra N 0) hA (fun n => by dsimp [A]; positivity)
      (fun _ => by positivity) (correctionPrimeExtra_unweighted N)).trans
      (add_le_add le_rfl (primeFactors_inv_bound N hN hL))
    simpa only [B, add_assoc, add_comm, add_left_comm] using h
  obtain ⟨hs, hb⟩ := correctionMomentWeight_of_primeSum_le N 0 (B+2*Real.log L) zero_lt_one hP
  refine ⟨hs, hb.trans_eq ?_⟩
  change Real.exp (B+2*Real.log L) = Real.exp B*L^2
  have hLast : Real.exp (2*Real.log L) = L^2 := by
    rw [show 2*Real.log L = Real.log L+Real.log L by ring,
      Real.exp_add, Real.exp_log hL0, pow_two]
  rw [Real.exp_add B, hLast]

/-- A positive moment is uniformly subpolynomial in the even sum N.
This permits truncation at any fixed positive power of N. -/
theorem correction_norm_quarter_bound (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N →
      Summable (correctionMomentWeight N (1/4 : ℝ)) ∧
        (∑' n, correctionMomentWeight N (1/4 : ℝ) n) ≤ K*(N : ℝ)^η := by
  let A := fun n : ℕ => (6 : ℝ)/(n : ℝ)^(7/4 : ℝ)
  let b := fun n : ℕ => (3 : ℝ)/(n : ℝ)^(3/4 : ℝ)
  have hA : Summable A := by
    dsimp [A]
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 7/4)).mul_left (6 : ℝ))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscale : 0 < η*Real.log 2 := mul_pos hη hlog2
  have hlim := (tendsto_rpow_atTop (show 0 < (3/4 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨P, hP⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop ((3 : ℝ)/(η*Real.log 2)))
  let B := (∑' n, A n)+∑ p ∈ range P, b p
  refine ⟨Real.exp B, Real.exp_pos _, ?_⟩
  intro N hN
  let S := N.primeFactors
  have hBad : (∑ p ∈ S, b p) ≤ (∑ p ∈ range P, b p)+η*Real.log (N : ℝ) := by
    have hlt : (∑ p ∈ S.filter (fun p => p<P), b p) ≤ ∑ p ∈ range P, b p :=
      sum_le_sum_of_subset_of_nonneg (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
        (fun p _ _ => by dsimp [b]; positivity)
    have hge : (∑ p ∈ S.filter (fun p => P≤p), b p) ≤ η*Real.log (N : ℝ) := by
      let U := S.filter (fun p => P≤p)
      have hTerm (p : ℕ) (hp : p ∈ U) : b p ≤ η*Real.log 2 := by
        have hpP := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        have hp0 : 0 < (p : ℝ)^(3/4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hpP.pos) _
        have hq := hP p (mem_filter.mp hp).2
        change 3/(η*Real.log 2) ≤ (p : ℝ)^(3/4 : ℝ) at hq
        exact (div_le_iff₀ hp0).mpr (by
          simpa only [mul_comm] using (div_le_iff₀ hscale).mp hq)
      calc
        _ ≤ ∑ p ∈ U, η*Real.log 2 := sum_le_sum hTerm
        _ = (U.card : ℝ)*(η*Real.log 2) := by simp [nsmul_eq_mul]
        _ ≤ (Real.log (N : ℝ)/Real.log 2)*(η*Real.log 2) := by
          apply mul_le_mul_of_nonneg_right _ hscale.le
          have hU : U.card ≤ S.card := card_le_card (filter_subset _ _)
          exact (by exact_mod_cast hU : (U.card : ℝ) ≤ (S.card : ℝ)).trans
            (primeFactors_card_le_log_div N hN)
        _ = _ := by field_simp [hlog2.ne'] <;> ring
    have hPart : ∑ p ∈ S, b p =
        (∑ p ∈ S.filter (fun p => p<P), b p)+(∑ p ∈ S.filter (fun p => P≤p), b p) := by
      simpa only [not_lt] using
        (sum_filter_add_sum_filter_not S (fun p => p<P) b).symm
    exact hPart.le.trans (add_le_add hlt hge)
  have hB (X : ℕ) : (∑ p ∈ X.primesBelow, correctionPrimeExtra N (1/4 : ℝ) p) ≤ B+η*Real.log (N : ℝ) := by
    have h := (primeBelow_sum_le_all N X hN A b
      (correctionPrimeExtra N (1/4 : ℝ)) hA (fun n => by dsimp [A]; positivity)
      (fun n => by dsimp [b]; positivity) (correctionPrimeExtra_quarter N)).trans
      (add_le_add le_rfl hBad)
    simpa only [B, add_assoc] using h
  obtain ⟨hs, hh⟩ := correctionMomentWeight_of_primeSum_le N (1/4 : ℝ) (B+η*Real.log (N : ℝ))
    (by norm_num) hB
  refine ⟨hs, hh.trans_eq ?_⟩
  rw [Real.exp_add, mul_comm η, ← Real.rpow_def_of_pos (show 0 < (N : ℝ) by exact_mod_cast hN)]

#print axioms correction_norm_log_bound
#print axioms correction_norm_quarter_bound

/-- The absolutely convergent correction from the short divisor model has
the same singular series as the additive reflection with multiplier one. -/
theorem correction_sum_eq_singular (N : ℕ) (hN : 0 < N) (hEven : Even N) :
    (∑' n, moebiusTotientCorrection N n) =
      2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1) *
        singularFactor N := by
  classical
  obtain ⟨K, _, hK⟩ := correction_norm_quarter_bound 1 one_pos
  have hs : Summable (fun n => ‖moebiusTotientCorrection N n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hK N hN).1
    rw [Real.norm_eq_abs, correctionMomentWeight]
    obtain rfl | hn := eq_zero_or_pos n
    · simp
    · exact le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  have hc : (1 : ℕ).Coprime N := Nat.coprime_one_left _
  have hloc (p : Nat.Primes) :
      (∑' j : ℕ, moebiusTotientCorrection N ((p : ℕ)^j)) = reflectedEulerFactorAll 1 N p := by
    have hp := p.prop
    rw [moebiusTotientCorrection_local_sum N p hp]
    unfold reflectedEulerFactorAll
    rw [dite_eq_left hp]
    by_cases h2 : (p : ℕ) = 2
    · have hdiv : (p : ℕ) ∣ N := h2 ▸ even_iff_two_dvd.mp hEven
      rw [ite_eq_left hdiv]
      generalize (p : ℕ) = q at hp h2 ⊢
      subst q
      rw [reflectedEulerFactor_two 1 N hc hEven]
      norm_num
    · have hp2 : 2 < (p : ℕ) := lt_of_le_of_ne hp.two_le (Ne.symm h2)
      rw [@reflectedEulerFactor_odd 1 N p ⟨hp⟩ hc hp2, one_mul]
      by_cases hd : (p : ℕ) ∣ N
      · rw [ite_eq_left hd, ite_eq_left hd]
        have hReal : (2 : ℝ) < (p : ℕ) := by exact_mod_cast hp2
        have h1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
        have h2' : ((p : ℕ) : ℝ) - 2 ≠ 0 := by linarith
        field_simp [h1, h2']
        ring
      · rw [ite_eq_right hd, ite_eq_right hd, mul_one]
  calc
    _ = ∏' p : Nat.Primes, ∑' j : ℕ, moebiusTotientCorrection N ((p : ℕ)^j) :=
      ((moebiusTotientCorrection_multiplicative N).eulerProduct_tprod hs).symm
    _ = ∏' p : Nat.Primes, reflectedEulerFactorAll 1 N p := tprod_congr hloc
    _ = ∏' p : ℕ, reflectedEulerFactorAll 1 N p := by
      change (∏' p : {p : ℕ | p.Prime}, reflectedEulerFactorAll 1 N p) = _
      rw [_root_.tprod_subtype]
      apply tprod_congr
      intro p
      by_cases hp : p.Prime
      · simp [Set.mulIndicator_of_mem, hp]
      · simp [Set.mulIndicator_of_notMem, hp, reflectedEulerFactorAll]
    _ = _ := by simpa only [one_mul] using reflectedEulerProduct 1 N (by simpa using hN.ne') hc hEven

#print axioms correction_sum_eq_singular

private theorem sum_antidiagonal_prefix (Y : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 Y, ∑ x ∈ n.divisorsAntidiagonal, F x.1 x.2) =
      ∑ m ∈ Icc 1 Y, ∑ r ∈ Icc 1 (Y/m), F m r := by
  classical
  rw [sum_sigma', sum_sigma']
  refine sum_nbij (fun t : Σ _ : ℕ, ℕ × ℕ =>
    (⟨t.2.1, t.2.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n, ⟨m,r⟩⟩ ht
    obtain ⟨hn, hmr⟩ := mem_sigma.mp ht
    have he : m*r = n := (Nat.mem_divisorsAntidiagonal.mp hmr).1
    have hpos : 0 < m*r := he ▸ (mem_Icc.mp hn).1
    have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => by simp [hm] at hpos)
    have hr : 0 < r := Nat.pos_of_ne_zero (fun hr => by simp [hr] at hpos)
    have hprod : m*r ≤ Y := he ▸ (mem_Icc.mp hn).2
    have hmY := (Nat.le_mul_of_pos_right m hr).trans hprod
    have hrY : r ≤ Y/m := (Nat.le_div_iff_mul_le hm).mpr (by rwa [Nat.mul_comm])
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm, hmY⟩, mem_Icc.mpr ⟨hr, hrY⟩⟩
  · rintro ⟨n, ⟨m,r⟩⟩ h ⟨n', ⟨m',r'⟩⟩ h' he
    change (⟨m,r⟩ : Σ _ : ℕ, ℕ) = ⟨m',r'⟩ at he
    cases he
    have hmr := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1
    have hmr' := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h').2).1
    cases hmr.symm.trans hmr'
    rfl
  · rintro ⟨m,r⟩ ht
    obtain ⟨hm, hr⟩ := mem_sigma.mp ht
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    have hr0 : 0 < r := (mem_Icc.mp hr).1
    have hmul : 0 < m*r := Nat.mul_pos hm0 hr0
    have hY := (Nat.le_div_iff_mul_le hm0).mp (mem_Icc.mp hr).2
    refine ⟨⟨m*r, (m,r)⟩, mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · exact mem_Icc.mpr ⟨hmul, by rwa [Nat.mul_comm]⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hmul.ne'⟩

noncomputable def moebiusMoment (Y : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Icc 1 Y, ((ArithmeticFunction.moebius r : ℝ)/(r : ℝ))*F r

private theorem truncatedMoebiusTotient_eq_hyperbola (N Y : ℕ) (F : ℕ → ℝ) :
    truncatedMoebiusTotient N Y F =
      ∑ m ∈ Icc 1 Y, moebiusTotientCorrection N m *
        moebiusMoment (Y/m) (fun r => F (m*r)) := by
  classical
  unfold truncatedMoebiusTotient
  rw [sum_filter]
  let H := moebiusTotientCorrection N
  let A := divideByIndex (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  have he (n : ℕ) :
      (if n.Coprime N then ((ArithmeticFunction.moebius n : ℝ)/(n.totient : ℝ))*F n else 0) =
        ∑ x ∈ n.divisorsAntidiagonal, H x.1 * (A x.2 * F (x.1*x.2)) := by
    calc
      _ = (if n.Coprime N then (ArithmeticFunction.moebius n : ℝ)/(n.totient : ℝ) else 0)*F n := by
        split_ifs <;> simp
      _ = (H*A) n * F n := by
        rw [mul_comm H A, moebiusTotient_eq_convolution]
      _ = _ := by
        rw [ArithmeticFunction.mul_apply, sum_mul]
        exact sum_congr rfl (fun x hx => by rw [(Nat.mem_divisorsAntidiagonal.mp hx).1, mul_assoc])
  simp_rw [he]
  rw [sum_antidiagonal_prefix Y (fun m r => H m * (A r * F (m*r)))]
  simp only [moebiusMoment, mul_sum, A, H, divideByIndex]
  rfl

theorem truncatedMoebiusTotient_one (N Y : ℕ) :
    truncatedMoebiusTotient N Y (fun _ => 1) =
      ∑ m ∈ Icc 1 Y, moebiusTotientCorrection N m * moebiusMoment (Y/m) (fun _ => 1) :=
  truncatedMoebiusTotient_eq_hyperbola N Y _

theorem truncatedMoebiusTotient_log (N Y : ℕ) :
    truncatedMoebiusTotient N Y (fun d => Real.log (d : ℝ)) =
      ∑ m ∈ Icc 1 Y, moebiusTotientCorrection N m *
        (Real.log (m : ℝ)*moebiusMoment (Y/m) (fun _ => 1) +
          moebiusMoment (Y/m) (fun d => Real.log (d : ℝ))) := by
  rw [truncatedMoebiusTotient_eq_hyperbola]
  refine sum_congr rfl (fun m hm => congrArg (moebiusTotientCorrection N m * ·) ?_)
  unfold moebiusMoment
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  dsimp only
  have hm0 : 0 < m := (mem_Icc.mp hm).1
  have hr0 : 0 < r := (mem_Icc.mp hr).1
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hm0.ne') (by exact_mod_cast hr0.ne')]
  ring

#print axioms truncatedMoebiusTotient_one
#print axioms truncatedMoebiusTotient_log

/-- Transfer a bounded error through the correction coefficients, separating
the indices through X from the power-saving tail. -/
theorem correction_weighted_prefix_error (N X Y : ℕ) (F : ℕ → ℝ) (c ε B : ℝ)
    (hN : 0 < N) (hX : 0 < X) (hXY : X ≤ Y) (hε : 0 ≤ ε) (hB : |c| ≤ B)
    (hsmall : ∀ m ∈ Icc 1 X, |F m-c| ≤ ε)
    (hlarge : ∀ m ∈ Icc 1 Y, X < m → |F m-c| ≤ B) :
    |(∑ m ∈ Icc 1 Y, moebiusTotientCorrection N m * F m) -
      c*(∑' m, moebiusTotientCorrection N m)| ≤
      ε*(∑' m, correctionMomentWeight N 0 m) +
        (B / (X : ℝ)^(1/4 : ℝ))*(∑' m, correctionMomentWeight N (1/4 : ℝ) m) := by
  classical
  let H := moebiusTotientCorrection N
  let L := correctionMomentWeight N 0
  let Q := correctionMomentWeight N (1/4 : ℝ)
  let P := Icc 1 Y
  let f := fun m => if m ∈ P then H m * F m else 0
  let g := fun m => f m-c*H m
  let D := B / (X : ℝ)^(1/4 : ℝ)
  obtain ⟨_, _, hQ⟩ := correction_norm_quarter_bound 1 one_pos
  have hsQ := (hQ N hN).1
  have hL (m : ℕ) : L m = |H m| := by simp [L, H, correctionMomentWeight]
  have hLQ (m : ℕ) : L m ≤ Q m := by
    rw [hL]
    obtain rfl | hm := eq_zero_or_pos m
    · simp [Q, H, correctionMomentWeight]
    · exact le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hm) (by norm_num))
  have hsL : Summable L :=
    Summable.of_nonneg_of_le (fun m => by rw [hL]; positivity) hLQ hsQ
  have hsH : Summable (fun m => H m) := by
    apply Summable.of_norm
    rw [show (fun m => ‖H m‖) = L by funext m; rw [Real.norm_eq_abs, hL]]
    exact hsL
  have hF0 (m : ℕ) (hm : m ∉ P) : f m = 0 := by simp [f, hm]
  have hsF : Summable f := summable_of_ne_finset_zero (s := P) hF0
  have hD : 0 ≤ D := div_nonneg ((abs_nonneg c).trans hB) (by positivity)
  have hmaj (m : ℕ) : |g m| ≤ ε*L m + D*Q m := by
    obtain rfl | hm := eq_zero_or_pos m
    · simp [g, f, H, L, Q, P, correctionMomentWeight]
    by_cases hmX : m ≤ X
    · have hmP : m ∈ P := mem_Icc.mpr ⟨hm, hmX.trans hXY⟩
      have hh : g m = H m*(F m-c) := by
        dsimp only [g, f]
        rw [ite_eq_left hmP]
        ring
      rw [hh, abs_mul, hL]
      calc
        _ ≤ |H m| * ε := mul_le_mul_of_nonneg_left (hsmall m (mem_Icc.mpr ⟨hm, hmX⟩)) (abs_nonneg _)
        _ ≤ _ := by rw [mul_comm ε]; exact le_add_of_nonneg_right (mul_nonneg hD (correctionMomentWeight_nonneg ..))
    · have hmX' : X < m := lt_of_not_ge hmX
      have habs : |g m| ≤ B * |H m| := by
        by_cases hmP : m ∈ P
        · have hh : g m = H m*(F m-c) := by
            dsimp only [g, f]
            rw [ite_eq_left hmP]
            ring
          rw [hh, abs_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hlarge m hmP hmX') (abs_nonneg _)
        · simpa [g, hF0 m hmP, abs_mul] using
            mul_le_mul_of_nonneg_right hB (abs_nonneg (H m))
      have hx : 0 < (X : ℝ)^(1/4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hX) _
      have hpow : (X : ℝ)^(1/4 : ℝ) ≤ (m : ℝ)^(1/4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmX'.le) (by norm_num)
      have heq : B*|H m| = D*((X : ℝ)^(1/4 : ℝ)*|H m|) := by
        dsimp [D]
        field_simp [hx.ne']
      calc
        _ ≤ B*|H m| := habs
        _ = D*((X : ℝ)^(1/4 : ℝ)*|H m|) := heq
        _ ≤ D*Q m := by
          apply mul_le_mul_of_nonneg_left _ hD
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hε (correctionMomentWeight_nonneg ..))
  have hsumF : (∑' m, f m) = ∑ m ∈ P, H m*F m := by
    rw [tsum_eq_sum hF0]
    exact sum_congr rfl (fun m hm => by simp [f, hm])
  have hsumG : (∑' m, g m) = (∑ m ∈ P, H m*F m)-c*(∑' m, H m) := by
    rw [hsF.tsum_sub (hsH.mul_left c), hsumF, hsH.tsum_mul_left]
  change |(∑ m ∈ P, H m*F m)-c*(∑' m, H m)| ≤ _
  rw [← hsumG]
  have hmajor := (hsL.mul_left ε).add (hsQ.mul_left D)
  have hsAbs : Summable (fun m => |g m|) :=
    Summable.of_nonneg_of_le (fun m => abs_nonneg _) hmaj hmajor
  have hsNorm : Summable (fun m => ‖g m‖) := by simpa only [Real.norm_eq_abs] using hsAbs
  calc
    _ ≤ ∑' m, |g m| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsNorm
    _ ≤ ∑' m, (ε*L m+D*Q m) := hsAbs.tsum_le_tsum hmaj hmajor
    _ = _ := by rw [(hsL.mul_left ε).tsum_add (hsQ.mul_left D),
      hsL.tsum_mul_left, hsQ.tsum_mul_left]

#print axioms correction_weighted_prefix_error

/-- The error terms of both short-model moments, in terms of bounds on
the two ordinary Möbius moments at the rescaled cutoffs. -/
theorem short_moments_error (N X Y : ℕ) (ε₀ ε₁ B₀ B₁ : ℝ)
    (hN : 0 < N) (hEven : Even N) (hX : 0 < X) (hXY : X ≤ Y)
    (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) (hB₀ : 0 ≤ B₀) (hB₁ : 1 ≤ B₁)
    (hsmall : ∀ T : ℕ, Y/X ≤ T →
      |moebiusMoment T (fun _ => 1)| ≤ ε₀ ∧
        |moebiusMoment T (fun d => Real.log (d : ℝ)) + 1| ≤ ε₁)
    (hlarge : ∀ T : ℕ, T ≤ Y →
      |moebiusMoment T (fun _ => 1)| ≤ B₀ ∧
        |moebiusMoment T (fun d => Real.log (d : ℝ)) + 1| ≤ B₁) :
    let S₀ := ∑' m, correctionMomentWeight N 0 m
    let S₁ := (∑' m, correctionMomentWeight N (1/4 : ℝ) m) / (X : ℝ)^(1/4 : ℝ)
    let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1
    |truncatedMoebiusTotient N Y (fun _ => 1)| ≤ ε₀*S₀+B₀*S₁ ∧
      |truncatedMoebiusTotient N Y (fun d => Real.log (d : ℝ)) + 2*C₂*singularFactor N| ≤
        (Real.log (Y : ℝ)*ε₀+ε₁)*S₀ + (Real.log (Y : ℝ)*B₀+B₁)*S₁ := by
  have hY : 0 < Y := hX.trans_le hXY
  have hlY := Real.log_natCast_nonneg Y
  let A := fun T => moebiusMoment T (fun _ => 1)
  let M := fun T => moebiusMoment T (fun d => Real.log (d : ℝ))
  have hone := correction_weighted_prefix_error N X Y (fun m => A (Y/m)) 0 ε₀ B₀
    hN hX hXY hε₀ (by simpa)
    (fun m hm => by
      have h := hsmall (Y/m) (Nat.div_le_div_left (mem_Icc.mp hm).2 (mem_Icc.mp hm).1)
      simpa only [A, sub_zero] using h.1)
    (fun m _ _ => by simpa only [A, sub_zero] using (hlarge (Y/m) (Nat.div_le_self ..)).1)
  have hcommon (m : ℕ) (hm : m ∈ Icc 1 Y) (e₀ e₁ : ℝ)
      (h₀ : |A (Y/m)| ≤ e₀) (h₁ : |M (Y/m)+1| ≤ e₁) :
      |Real.log (m : ℝ)*A (Y/m)+M (Y/m)-(-1)| ≤ Real.log (Y : ℝ)*e₀+e₁ := by
    have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from (mem_Icc.mp hm).1)
    have hlog : Real.log (m : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log hmp (by exact_mod_cast (mem_Icc.mp hm).2)
    rw [sub_neg_eq_add, add_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg m)]
    exact add_le_add (mul_le_mul hlog h₀ (abs_nonneg _) hlY) h₁
  have hmodel := correction_weighted_prefix_error N X Y
    (fun m => Real.log (m : ℝ)*A (Y/m)+M (Y/m)) (-1)
    (Real.log (Y : ℝ)*ε₀+ε₁) (Real.log (Y : ℝ)*B₀+B₁)
    hN hX hXY (by positivity)
    (by rw [abs_neg, abs_one]; exact hB₁.trans (le_add_of_nonneg_left (mul_nonneg hlY hB₀)))
    (fun m hm => by
      obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
      obtain ⟨h₀, h₁⟩ := hsmall (Y/m) (Nat.div_le_div_left hmX hm1)
      exact hcommon m (mem_Icc.mpr ⟨hm1, hmX.trans hXY⟩) ε₀ ε₁ h₀ h₁)
    (fun m hm _ => by
      obtain ⟨h₀, h₁⟩ := hlarge (Y/m) (Nat.div_le_self ..)
      exact hcommon m hm B₀ B₁ h₀ h₁)
  dsimp only
  constructor
  · rw [truncatedMoebiusTotient_one]
    simpa only [A, zero_mul, sub_zero, div_mul_eq_mul_div, mul_div_assoc] using hone
  · rw [truncatedMoebiusTotient_log]
    rw [correction_sum_eq_singular N hN hEven, neg_one_mul, sub_neg_eq_add] at hmodel
    simpa only [A, M, div_mul_eq_mul_div, mul_div_assoc] using hmodel

#print axioms short_moments_error

private theorem mobius_inverse_hyperbola (Y : ℕ) (hY : 0 < Y) (f : ℕ → ℝ) :
    (∑ m ∈ Icc 1 Y, (ArithmeticFunction.moebius m : ℝ) *
      ∑ r ∈ Icc 1 (Y/m), f (m*r)) = f 1 := by
  classical
  simp_rw [mul_sum]
  rw [← sum_antidiagonal_prefix Y
    (fun m r => (ArithmeticFunction.moebius m : ℝ) * f (m*r))]
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 Y) :
      (∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * f (x.1*x.2)) =
        if n = 1 then f 1 else 0 := by
    have hZ : ∀ x ∈ n.divisorsAntidiagonal,
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2) = 1 := by
      intro x hx
      have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hn0 : n ≠ 0 := (show 0 < n from (mem_Icc.mp hn).1).ne'
      have hx0 : x.2 ≠ 0 := by
        intro h
        rw [h, mul_zero] at he
        exact hn0 he.symm
      simp [ArithmeticFunction.zeta_apply, hx0]
    calc
      _ = ∑ x ∈ n.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.1) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2) * f n := by
        apply sum_congr rfl
        intro x hx
        rw [(Nat.mem_divisorsAntidiagonal.mp hx).1, hZ x hx, mul_one]
        rfl
      _ = _ := by
        rw [← sum_mul, ← ArithmeticFunction.mul_apply,
          ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
        split_ifs with he <;> simp [he]
  rw [sum_congr rfl hpoint]
  simp [(show 1 ∈ Icc 1 Y from mem_Icc.mpr ⟨le_rfl, hY⟩)]

/-- The first ordinary Möbius moment is an exact fractional-part sum. -/
theorem mobiusMoment_one_eq_fractional (Y : ℕ) (hY : 0 < Y) :
    (Y : ℝ)*moebiusMoment Y (fun _ => 1) =
      1+∑ m ∈ Icc 1 Y, (ArithmeticFunction.moebius m : ℝ) *
        ((Y : ℝ)/(m : ℝ)-((Y/m : ℕ) : ℝ)) := by
  have h := mobius_inverse_hyperbola Y hY (fun _ => (1 : ℝ))
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at h
  unfold moebiusMoment
  simp only [mul_one, mul_sum, mul_sub, sum_sub_distrib]
  rw [h]
  rw [add_sub_cancel]
  exact sum_congr rfl (fun m _ => by ring)

/-- Möbius inversion with the reciprocal weight gives the constant in
the logarithmic moment without evaluating a Dirichlet series at its pole. -/
theorem mobiusMoment_log_eq_harmonic (Y : ℕ) (hY : 0 < Y) (c : ℝ) :
    moebiusMoment Y (fun r => Real.log (r : ℝ)) + 1 =
      (Real.log (Y : ℝ)+c)*moebiusMoment Y (fun _ => 1) +
        ∑ m ∈ Icc 1 Y, ((ArithmeticFunction.moebius m : ℝ)/(m : ℝ)) *
          ((∑ r ∈ Icc 1 (Y/m), 1/(r : ℝ)) - Real.log ((Y : ℝ)/(m : ℝ))-c) := by
  have hraw := mobius_inverse_hyperbola Y hY (fun n => 1/(n : ℝ))
  have hharm : (∑ m ∈ Icc 1 Y, ((ArithmeticFunction.moebius m : ℝ)/(m : ℝ)) *
      (∑ r ∈ Icc 1 (Y/m), 1/(r : ℝ))) = 1 := by
    calc
      _ = ∑ m ∈ Icc 1 Y, (ArithmeticFunction.moebius m : ℝ) *
          (∑ r ∈ Icc 1 (Y/m), 1/((m*r : ℕ) : ℝ)) := by
        apply sum_congr rfl
        intro m _
        rw [mul_sum, mul_sum]
        exact sum_congr rfl (fun r _ => by rw [Nat.cast_mul]; simp only [div_eq_mul_inv, mul_inv]; ring)
      _ = 1 := by simpa only [Nat.cast_one, div_one] using hraw
  calc
    _ = moebiusMoment Y (fun r => Real.log (r : ℝ)) +
        ∑ m ∈ Icc 1 Y, ((ArithmeticFunction.moebius m : ℝ)/(m : ℝ)) *
          (∑ r ∈ Icc 1 (Y/m), 1/(r : ℝ)) := congrArg (_ + ·) hharm.symm
    _ = _ := by
      unfold moebiusMoment
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro m hm
      have hm0 : 0 < m := (mem_Icc.mp hm).1
      rw [Real.log_div (by exact_mod_cast hY.ne') (by exact_mod_cast hm0.ne')]
      rw [← mul_sum]
      ring

#print axioms mobiusMoment_one_eq_fractional
#print axioms mobiusMoment_log_eq_harmonic

private theorem weighted_prefix_of_decreasing (L U : ℕ) (hLU : L < U)
    (g E : ℕ → ℝ) (B : ℝ)
    (hg : ∀ m ∈ Ioc L U, 0 ≤ g m)
    (hMono : ∀ m ∈ Ico (L+1) U, g (m+1) ≤ g m)
    (hE : ∀ m ∈ Icc L U, |E m| ≤ B) :
    |∑ m ∈ Ioc L U, g m*(E m-E (m-1))| ≤ 2*g (L+1)*B := by
  have hL : L+1 ≤ U := hLU
  have hsum : (∑ m ∈ Ico (L+1) U, (g m - g (m+1))) = g (L+1)-g U := by
    clear hLU hg hMono hE
    induction U, hL using Nat.le_induction with
    | base => simp
    | succ U h ih => rw [sum_Ico_succ_top h, ih]; ring
  rw [central_prefix_parts L U hLU]
  calc
    _ ≤ |g U * E U| + |g (L+1) * E L| +
        ∑ m ∈ Ico (L+1) U, |(g m-g (m+1))*E m| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sum_le_sum_abs _ _))
    _ ≤ g U*B + g (L+1)*B + ∑ m ∈ Ico (L+1) U, (g m-g (m+1))*B := by
      apply add_le_add
      · apply add_le_add
        · have hp := hg U (mem_Ioc.mpr ⟨hLU, le_rfl⟩)
          rw [abs_mul, abs_of_nonneg hp]
          exact mul_le_mul_of_nonneg_left (hE U (mem_Icc.mpr ⟨hLU.le, le_rfl⟩)) hp
        · have hp := hg (L+1) (mem_Ioc.mpr ⟨by omega, hL⟩)
          rw [abs_mul, abs_of_nonneg hp]
          exact mul_le_mul_of_nonneg_left (hE L (mem_Icc.mpr ⟨le_rfl, hLU.le⟩)) hp
      · apply sum_le_sum
        intro m hm
        have hp := sub_nonneg.mpr (hMono m hm)
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_left
          (hE m (mem_Icc.mpr ⟨by have := (mem_Ico.mp hm).1; omega, (mem_Ico.mp hm).2.le⟩)) hp
    _ = _ := by rw [← sum_mul, hsum]; ring

noncomputable def moebiusPrefix (m : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 m, (ArithmeticFunction.moebius n : ℝ)

private theorem moebiusPrefix_diff {n : ℕ} (hn : 0 < n) :
    moebiusPrefix n - moebiusPrefix (n-1) = (ArithmeticFunction.moebius n : ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold moebiusPrefix
  rw [Nat.succ_sub_one, sum_Ioc_succ_top (Nat.zero_le k), add_sub_cancel_left]

private theorem moebius_long_monotone (L U : ℕ) (hLU : L < U)
    (g : ℕ → ℝ) (B : ℝ)
    (hg : ∀ m ∈ Ioc L U, 0 ≤ g m)
    (hMono : ∀ m ∈ Ico (L+1) U, g (m+1) ≤ g m)
    (hE : ∀ m ∈ Icc L U, |moebiusPrefix m| ≤ B) :
    |∑ m ∈ Ioc L U, (ArithmeticFunction.moebius m : ℝ)*g m| ≤ 2*g (L+1)*B := by
  have h := weighted_prefix_of_decreasing L U hLU g moebiusPrefix B hg hMono hE
  convert h using 2
  apply sum_congr rfl
  intro m hm
  rw [moebiusPrefix_diff (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1), mul_comm]

/-- A bound for the first ordinary moment using only the maximum of the
ordinary Möbius prefix on [X,Y] and the short absolute error. -/
theorem moebiusMoment_one_le_of_prefix (X Y : ℕ) (hXY : X < Y)
    (B : ℝ) (hB : 0 ≤ B) (hE : ∀ m ∈ Icc X Y, |moebiusPrefix m| ≤ B) :
    |moebiusMoment Y (fun _ => 1)| ≤
      (1+(X : ℝ))/(Y : ℝ)+4*B/((X : ℝ)+1) := by
  let g := fun m : ℕ => (Y : ℝ)/(m : ℝ)
  let k := fun m : ℕ => ((Y/m : ℕ) : ℝ)
  let μ := fun m : ℕ => (ArithmeticFunction.moebius m : ℝ)
  have hY : 0 < Y := Nat.zero_lt_of_lt hXY
  have hY' : 0 < (Y : ℝ) := by exact_mod_cast hY
  have hg : ∀ m ∈ Ioc X Y, 0 ≤ g m := fun _ _ => by dsimp [g]; positivity
  have hk : ∀ m ∈ Ioc X Y, 0 ≤ k m := fun _ _ => by dsimp [k]; positivity
  have hmono (m : ℕ) (hm : m ∈ Ico (X+1) Y) : g (m+1) ≤ g m := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from (mem_Ico.mp hm).1.trans' (Nat.zero_lt_succ X))
    exact div_le_div_of_nonneg_left hY'.le hm0 (by push_cast; linarith)
  have hkmono (m : ℕ) (hm : m ∈ Ico (X+1) Y) : k (m+1) ≤ k m := by
    dsimp [k]
    have hm0 := (Nat.zero_lt_succ X).trans_le (mem_Ico.mp hm).1
    exact_mod_cast Nat.div_le_div_left (Nat.le_succ m) hm0
  have hk_le (m : ℕ) : k m ≤ g m := by
    dsimp [k,g]
    rw [← Nat.floor_div_eq_div (K := ℝ) Y m]
    exact Nat.floor_le (by positivity)
  have hshort : |∑ m ∈ Icc 1 X, μ m*(g m-k m)| ≤ (X : ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _m ∈ Icc 1 X, (1 : ℝ) := by
        apply sum_le_sum
        intro m _
        have hm : g m-k m ≤ 1 := by
          dsimp [k,g]
          rw [← Nat.floor_div_eq_div (K := ℝ) Y m]
          linarith only [Nat.lt_floor_add_one ((Y : ℝ)/(m : ℝ))]
        have hmu : |μ m| ≤ 1 := by
          dsimp [μ]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hk_le m))]
        exact (mul_le_mul hmu hm (sub_nonneg.mpr (hk_le m)) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp [Nat.card_Icc]
  have hlong : |∑ m ∈ Ioc X Y, μ m*(g m-k m)| ≤ 4*g (X+1)*B := by
    simp only [mul_sub, sum_sub_distrib]
    have h₁ := moebius_long_monotone X Y hXY g B hg hmono hE
    have h₂ := moebius_long_monotone X Y hXY k B hk hkmono hE
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hk_le (X+1)) (show 0 ≤ (2 : ℝ) by norm_num)) hB
    exact (abs_sub _ _).trans ((add_le_add h₁ (h₂.trans he)).trans_eq (by ring))
  have hpart : Icc 1 Y = Icc 1 X ∪ Ioc X Y := by ext m; simp; omega
  have hdis : Disjoint (Icc 1 X) (Ioc X Y) := by
    rw [Finset.disjoint_left]
    intro m hm hm'
    exact (not_lt_of_ge (mem_Icc.mp hm).2) (mem_Ioc.mp hm').1
  have h := mobiusMoment_one_eq_fractional Y hY
  change (Y : ℝ)*moebiusMoment Y (fun _ => 1) =
    1+∑ m ∈ Icc 1 Y, μ m*(g m-k m) at h
  rw [hpart, sum_union hdis] at h
  have hh := congrArg abs h
  rw [abs_mul, abs_of_pos hY'] at hh
  have ht := (abs_add_le (1 : ℝ) _).trans
    (add_le_add (le_of_eq (abs_one : |(1 : ℝ)| = 1)) ((abs_add_le _ _).trans (add_le_add hshort hlong)))
  have hw := (mul_le_mul_iff_of_pos_left hY').mp
    (hh.le.trans (ht.trans_eq (show 1+((X : ℝ)+4*g (X+1)*B) =
        (Y : ℝ)*((1+(X : ℝ))/(Y : ℝ)+4*B/((X : ℝ)+1)) by
      dsimp only [g]
      push_cast
      have hx : (X : ℝ)+1 ≠ 0 := by positivity
      field_simp [hY'.ne', hx]
      ring)))
  exact hw

#print axioms moebiusMoment_one_le_of_prefix

theorem harmonic_eq_interval (n : ℕ) :
    (harmonic n : ℝ) = ∑ r ∈ Icc 1 n, 1/(r : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [harmonic_succ, Rat.cast_add, ih, Rat.cast_inv, Rat.cast_natCast]
      rw [show Icc 1 (n+1) = Ioc 0 (n+1) by ext m; simp; omega,
        sum_Ioc_succ_top (Nat.zero_le n)]
      congr 1
      simp [one_div, Nat.cast_succ]

private theorem harmonic_floor_log_error {x : ℝ} (hx : 1 ≤ x) :
    |(harmonic ⌊x⌋₊ : ℝ) - Real.log x - Real.eulerMascheroniConstant| ≤ 2/x := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlow : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hhigh : x ≤ (n : ℝ)+1 := (Nat.lt_floor_add_one x).le
  have hln : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn0 hlow
  have hlu : Real.log x ≤ Real.log ((n : ℝ)+1) := Real.log_le_log hx0 hhigh
  have hγl := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n).le
  have hn' : n ≠ 0 := (show 0 < n from hn).ne'
  have hγu := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le
  rw [Real.eulerMascheroniSeq', ite_eq_right hn'] at hγu
  unfold Real.eulerMascheroniSeq at hγl
  have hlog : Real.log ((n : ℝ)+1)-Real.log (n : ℝ) ≤ 1/(n : ℝ) := by
    rw [← Real.log_div (by positivity) hn0.ne',
      show ((n : ℝ)+1)/(n : ℝ) = 1+1/(n : ℝ) by rw [add_div, div_self hn0.ne']]
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+1/(n : ℝ) by positivity)
    linarith only [h]
  have hb : 1/(n : ℝ) ≤ 2/x := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (div_le_div_iff₀ hn0 hx0).mpr (by linarith only [hn1, hhigh])
  change |(harmonic n : ℝ)-Real.log x-Real.eulerMascheroniConstant| ≤ 2/x
  exact abs_le.mpr ⟨by linarith only [hγu, hlu, hlog, hb],
    by linarith only [hγl, hln, hlog, hb]⟩

theorem harmonic_quotient_error {Y m : ℕ} (hm : 0 < m) (hY : m ≤ Y) :
    |(∑ r ∈ Icc 1 (Y/m), 1/(r : ℝ)) -
        Real.log ((Y : ℝ)/(m : ℝ)) - Real.eulerMascheroniConstant| ≤
      2*(m : ℝ)/(Y : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : (1 : ℝ) ≤ (Y : ℝ)/(m : ℝ) := (one_le_div hm0).mpr (by exact_mod_cast hY)
  have h := harmonic_floor_log_error hx
  rw [Nat.floor_div_eq_div, harmonic_eq_interval, div_div_eq_mul_div] at h
  exact h

#print axioms harmonic_quotient_error

theorem moebiusMoment_log_error_of_prefix (X Y : ℕ) (hXY : X < Y)
    (B : ℝ) (hB : 0 ≤ B) (hE : ∀ m ∈ Icc X Y, |moebiusPrefix m| ≤ B) :
    |moebiusMoment Y (fun r => Real.log (r : ℝ)) + 1| ≤
      (Real.log (Y : ℝ)+1)*((1+(X : ℝ))/(Y : ℝ)+4*B/((X : ℝ)+1)) +
        2*(X : ℝ)/(Y : ℝ) +
        4*(1+Real.log (Y : ℝ))*B/((X : ℝ)+1) := by
  let γ := Real.eulerMascheroniConstant
  let H := fun m : ℕ => ∑ r ∈ Icc 1 (Y/m), 1/(r : ℝ)
  let L := fun m : ℕ => Real.log ((Y : ℝ)/(m : ℝ))
  let μ := fun m : ℕ => (ArithmeticFunction.moebius m : ℝ)
  let W := fun m : ℕ => μ m/(m : ℝ)*(H m-L m-γ)
  have hY : 0 < Y := Nat.zero_lt_of_lt hXY
  have hY0 : 0 < (Y : ℝ) := by exact_mod_cast hY
  have hlY := Real.log_natCast_nonneg Y
  have hγ0 : 0 ≤ γ := by linarith only [Real.one_half_lt_eulerMascheroniConstant]
  have hγ1 : γ ≤ 1 := by linarith only [Real.eulerMascheroniConstant_lt_two_thirds]
  have hshort : |∑ m ∈ Icc 1 X, W m| ≤ 2*(X : ℝ)/(Y : ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _m ∈ Icc 1 X, 2/(Y : ℝ) := by
        apply sum_le_sum
        intro m hm
        have hm0 : 0 < m := (mem_Icc.mp hm).1
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
        have hn := (mem_Icc.mp hm).2.trans hXY.le
        have hμ : |μ m| ≤ 1 := by dsimp [μ]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        have hr : |H m-L m-γ| ≤ 2*(m : ℝ)/(Y : ℝ) := harmonic_quotient_error hm0 hn
        dsimp only [W]
        rw [abs_mul, abs_div, abs_of_pos hmR]
        calc
          _ ≤ (1/(m : ℝ))*(2*(m : ℝ)/(Y : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hμ hmR.le) hr (abs_nonneg _) (by positivity)
          _ = _ := by field_simp [hmR.ne', hY0.ne']
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]; ring
  have hRatio {m : ℕ} (hm : m ∈ Ioc X Y) : 1 ≤ (Y : ℝ)/(m : ℝ) := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1)
    exact (one_le_div hm0).mpr (by exact_mod_cast (mem_Ioc.mp hm).2)
  have hStep {m : ℕ} (hm : m ∈ Ico (X+1) Y) :
      (0 : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ ((m+1 : ℕ) : ℝ) ∧ m+1 ∈ Ioc X Y := by
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hm
    exact ⟨by exact_mod_cast (show 0 < m by omega), by exact_mod_cast Nat.le_succ m,
      mem_Ioc.mpr ⟨by omega, h₂⟩⟩
  have hLong (F : ℕ → ℝ) (hF : ∀ m ∈ Ioc X Y, 0 ≤ F m)
      (hFM : ∀ m ∈ Ico (X+1) Y, F (m+1) ≤ F m) :
      |∑ m ∈ Ioc X Y, μ m*(F m/(m : ℝ))| ≤ 2*(F (X+1)/((X : ℝ)+1))*B := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (moebius_long_monotone X Y hXY (fun m => F m/(m : ℝ)) B
        (fun m hm => div_nonneg (hF m hm) (Nat.cast_nonneg _))
        (fun m hm => by
          obtain ⟨hm0, hm1, hs⟩ := hStep hm
          exact (div_le_div_of_nonneg_left (hF _ hs) hm0 hm1).trans
            (div_le_div_of_nonneg_right (hFM m hm) hm0.le)) hE)
  have hH := hLong H (fun m _ => sum_nonneg (fun _ _ => by positivity)) (fun m hm => by
    have hm0 : 0 < m := by have := (mem_Ico.mp hm).1; omega
    have hle : Y/(m+1) ≤ Y/m := Nat.div_le_div_left (Nat.le_succ m) hm0
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hle) (fun _ _ _ => by positivity))
  have hL := hLong L (fun _ hm => Real.log_nonneg (hRatio hm)) (fun m hm => by
    obtain ⟨hm0, hm1, hs⟩ := hStep hm
    exact Real.log_le_log (zero_lt_one.trans_le (hRatio hs))
      (div_le_div_of_nonneg_left hY0.le hm0 hm1))
  have hC := hLong (fun _ => γ) (fun _ _ => hγ0) (fun _ _ => le_rfl)
  have hBump : H (X+1) + L (X+1) + γ ≤ 2*(1+Real.log (Y : ℝ)) := by
    have hq := Nat.div_le_self Y (X+1)
    have hqpos : 0 < Y/(X+1) := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ X)).mpr (by simpa using hXY)
    have hqlog : Real.log ((Y/(X+1) : ℕ) : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by exact_mod_cast hqpos) (by exact_mod_cast hq)
    have hHar : H (X+1) ≤ 1+Real.log (Y : ℝ) := by
      rw [show H (X+1) = (harmonic (Y/(X+1)) : ℝ) from (harmonic_eq_interval _).symm]
      exact (harmonic_le_one_add_log _).trans (add_le_add le_rfl hqlog)
    have hLog : L (X+1) ≤ Real.log (Y : ℝ) := by
      apply Real.log_le_log (by positivity)
      exact div_le_self hY0.le (by exact_mod_cast Nat.zero_lt_succ X)
    linarith only [hHar, hLog, hγ1]
  have hTail : |∑ m ∈ Ioc X Y, W m| ≤ 4*(1+Real.log (Y : ℝ))*B/((X : ℝ)+1) := by
    have hEq : ∑ m ∈ Ioc X Y, W m =
        (∑ m ∈ Ioc X Y, μ m*(H m/(m : ℝ))) -
          (∑ m ∈ Ioc X Y, μ m*(L m/(m : ℝ))) -
          (∑ m ∈ Ioc X Y, μ m*(γ/(m : ℝ))) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl (fun m _ => by dsimp only [W]; ring)
    rw [hEq]
    have hh := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hH hL)) hC)
    apply hh.trans
    calc
      _ = (H (X+1)+L (X+1)+γ)*(2*B/((X : ℝ)+1)) := by ring
      _ ≤ (2*(1+Real.log (Y : ℝ)))*(2*B/((X : ℝ)+1)) :=
        mul_le_mul_of_nonneg_right hBump (by positivity)
      _ = _ := by ring
  have hpart : Icc 1 Y = Icc 1 X ∪ Ioc X Y := by ext m; simp; omega
  have hdis : Disjoint (Icc 1 X) (Ioc X Y) := by
    rw [Finset.disjoint_left]
    intro m hm hm'
    exact (not_lt_of_ge (mem_Icc.mp hm).2) (mem_Ioc.mp hm').1
  rw [mobiusMoment_log_eq_harmonic Y hY γ]
  change |(Real.log (Y : ℝ)+γ)*moebiusMoment Y (fun _ => 1) + ∑ m ∈ Icc 1 Y, W m| ≤ _
  rw [hpart, sum_union hdis]
  have hMain := moebiusMoment_one_le_of_prefix X Y hXY B hB hE
  have hMainR : 0 ≤ Real.log (Y : ℝ)+γ := add_nonneg hlY hγ0
  have hCoeff : Real.log (Y : ℝ)+γ ≤ Real.log (Y : ℝ)+1 := add_le_add le_rfl hγ1
  have hm1 := mul_le_mul hCoeff hMain (abs_nonneg _) (by positivity : 0 ≤ Real.log (Y : ℝ)+1)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hMainR]
  exact (add_le_add hm1 ((abs_add_le _ _).trans (add_le_add hshort hTail))).trans_eq
    (by ring)

#print axioms moebiusMoment_log_error_of_prefix

/-- The zero-frequency specialization of the project's Davenport
statement supplies the ordinary Möbius prefix. -/
theorem moebiusPrefix_le_of_davenport (A C : ℝ)
    (hD : ∀ x α : ℝ, 3 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          Complex.exp (2*(Real.pi : ℂ)*Complex.I*((α*(n : ℝ) : ℝ) : ℂ))‖ ≤
        C*x/(Real.log x)^A)
    (m : ℕ) (hm : 3 ≤ m) :
    |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^A := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have he := hD m 0 hm'
  simp only [Nat.floor_natCast, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at he
  have hCast : (∑ n ∈ Icc 1 m, ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
      (moebiusPrefix m : ℂ) := by
    unfold moebiusPrefix
    rw [Complex.ofReal_sum]
    have hset : Icc 1 m = Ioc 0 m := by ext n; simp; omega
    rw [hset]
    simp only [Complex.ofReal_intCast]
  rw [hCast, Complex.norm_real, Real.norm_eq_abs] at he
  exact he

#print axioms moebiusPrefix_le_of_davenport

/-- Any logarithmic saving for the ordinary Möbius prefixes transfers to
the two weighted moments, with an arbitrarily prescribed logarithmic rate. -/
theorem moebius_moments_log_rate (k : ℕ)
    (hPrefix : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^j) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℕ in atTop,
      |moebiusMoment Y (fun _ => 1)| ≤ K/(Real.log (Y : ℝ))^k ∧
      |moebiusMoment Y (fun r => Real.log (r : ℝ)) + 1| ≤ K/(Real.log (Y : ℝ))^k := by
  let b := k+1
  obtain ⟨C, hC, hRate⟩ := hPrefix (2*b)
  let c := C*((2 : ℝ)^b)^2
  have hc : 0 < c := by dsimp [c]; positivity
  let K : ℝ := 6+16*c
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hlim).eventually_ge_atTop (2 : ℝ)
  have hsmall := hlim.eventually
    ((isLittleO_log_rpow_rpow_atTop (b : ℝ) (by norm_num : (0 : ℝ) < 1/4)).eventuallyLE)
  have hpowLimit := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hlim
  have hpower := hpowLimit.eventually_ge_atTop (3 : ℝ)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hlog, hsmall, hpower, eventually_ge_atTop (3 : ℕ)]
    with Y hlog hsmall hpower hY
  let y := (Y : ℝ)
  let L := Real.log y
  let T := L^b
  let z := y/T
  let X := ⌊z⌋₊
  have hy : 0 < y := by dsimp [y]; exact_mod_cast (show 0 < Y by omega)
  have hL : 2 ≤ L := hlog
  have hL0 : 0 < L := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hT2 : 2 ≤ T := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith) (show 1 ≤ b by simp [b])
    simpa only [pow_one] using hL.trans (by simpa only [pow_one] using h)
  have hTpow : T ≤ y^(1/4 : ℝ) := by
    change ‖L^(b : ℝ)‖ ≤ ‖y^(1/4 : ℝ)‖ at hsmall
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)] using hsmall
  let s := y^(1/4 : ℝ)
  have hs : 3 ≤ s := hpower
  have hy_eq : y = s^4 := by
    dsimp [s]
    rw [← Real.rpow_natCast (y^(1/4 : ℝ)) 4, ← Real.rpow_mul hy.le]
    norm_num
  have hz : 0 < z := div_pos hy hT
  have hXle : (X : ℝ) ≤ z := Nat.floor_le hz.le
  have hXhi : z < (X : ℝ)+1 := Nat.lt_floor_add_one z
  have hzlt : z < y := (div_lt_self hy (by linarith : 1 < T))
  have hXY : X < Y := by exact_mod_cast (show (X : ℝ) < (Y : ℝ) from hXle.trans_lt hzlt)
  have hs3 : s^3 ≤ z := (le_div_iff₀ hT).mpr (calc
    _ ≤ s^3*s := mul_le_mul_of_nonneg_left hTpow (by positivity)
    _ = y := by rw [hy_eq]; ring)
  have hprod := mul_nonneg (show 0 ≤ s-3 by linarith) (sq_nonneg s)
  have hsq : s^2 ≤ (X : ℝ) := by nlinarith only [hs, hs3, hXhi, hprod]
  have hX3 : 3 ≤ X := by
    have he : (3 : ℝ) ≤ (X : ℝ) := by nlinarith only [hs, hsq, sq_nonneg (s-3)]
    exact_mod_cast he
  have hsLog : Real.log (s^2) = L/2 := by
    dsimp [s, L]
    rw [Real.log_pow, Real.log_rpow hy]
    norm_num
    ring
  have hZ1 : 1 ≤ z := by nlinarith only [hs, hs3, hprod, sq_nonneg (s-3)]
  have hShort : (1+(X : ℝ))/y ≤ 2/T := by
    have hh : (1+(X : ℝ)) ≤ 2*z := by linarith only [hXle, hZ1]
    calc
      _ ≤ 2*z/y := div_le_div_of_nonneg_right hh hy.le
      _ = _ := by dsimp [z]; field_simp [hy.ne', hT.ne']
  let B := c*y/T^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE (m : ℕ) (hm : m ∈ Icc X Y) : |moebiusPrefix m| ≤ B := by
    obtain ⟨hXm, hmY⟩ := mem_Icc.mp hm
    have hml : (X : ℝ) ≤ m := by exact_mod_cast hXm
    have hmR : (m : ℝ) ≤ y := by dsimp [y]; exact_mod_cast hmY
    have hlogm : L/2 ≤ Real.log (m : ℝ) := by
      rw [← hsLog]
      exact Real.log_le_log (by positivity) (hsq.trans hml)
    have hd : 0 < (L/2)^(2*b) := by positivity
    have hden := pow_le_pow_left₀ (by positivity : 0 ≤ L/2) hlogm (2*b)
    calc
      _ ≤ C*(m : ℝ)/(Real.log (m : ℝ))^(2*b) := hRate m (hX3.trans hXm)
      _ ≤ C*(m : ℝ)/(L/2)^(2*b) := div_le_div_of_nonneg_left (by positivity) hd hden
      _ ≤ C*y/(L/2)^(2*b) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmR hC.le) hd.le
      _ = B := by
        dsimp [B, c, T]
        rw [Nat.mul_comm 2 b, pow_mul, div_pow, div_pow]
        field_simp [hL0.ne']
  have hLong : B/((X : ℝ)+1) ≤ c/T := calc
    _ ≤ B/z := div_le_div_of_nonneg_left hB hz hXhi.le
    _ = _ := by dsimp [B, z]; field_simp [hy.ne', hT.ne']
  have hFirst : |moebiusMoment Y (fun _ => 1)| ≤ (2+4*c)/T := by
    apply (moebiusMoment_one_le_of_prefix X Y hXY B hB hE).trans
    change (1+(X : ℝ))/y+4*B/((X : ℝ)+1) ≤ _
    linarith only [hShort, hLong, show (2+4*c)/T = 2/T+4*(c/T) by ring,
      show 4*B/((X : ℝ)+1) = 4*(B/((X : ℝ)+1)) by ring]
  have hLM : L+1 ≤ 2*L := by linarith
  have hA : (1+(X : ℝ))/y + 4*B/((X : ℝ)+1) ≤ (2+4*c)/T := by
    linarith only [hShort, hLong, show (2+4*c)/T = 2/T+4*(c/T) by ring,
      show 4*B/((X : ℝ)+1) = 4*(B/((X : ℝ)+1)) by ring]
  have hSecond : |moebiusMoment Y (fun r => Real.log (r : ℝ)) + 1| ≤ K*L/T := by
    apply (moebiusMoment_log_error_of_prefix X Y hXY B hB hE).trans
    change (L+1)*((1+(X : ℝ))/y+4*B/((X : ℝ)+1))+2*(X : ℝ)/y+
      4*(1+L)*B/((X : ℝ)+1) ≤ _
    have hXX : (X : ℝ)/y ≤ 1/T := calc
      _ ≤ z/y := div_le_div_of_nonneg_right hXle hy.le
      _ = _ := by dsimp [z]; field_simp [hy.ne', hT.ne']
    calc
      _ ≤ (2*L)*((2+4*c)/T) + 2*(1/T) + (8*L)*(c/T) := by
        have ha : (L+1)*((1+(X : ℝ))/y+4*B/((X : ℝ)+1)) ≤ (2*L)*((2+4*c)/T) :=
          mul_le_mul hLM hA (by positivity) (by positivity)
        have hb : 2*(X : ℝ)/y ≤ 2*(1/T) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hXX (by norm_num)
        have hc' : 4*(1+L)*B/((X : ℝ)+1) ≤ (8*L)*(c/T) := by
          rw [mul_div_assoc]
          exact mul_le_mul (show 4*(1+L) ≤ 8*L by linarith only [hL])
            hLong (by positivity) (by positivity)
        exact add_le_add (add_le_add ha hb) hc'
      _ ≤ K*L/T := by
        have h := mul_le_mul_of_nonneg_right (show 1 ≤ L by linarith) (by positivity : 0 ≤ 2/T)
        dsimp [K]
        convert add_le_add_left h (2*L*((2+4*c)/T)+(8*L)*(c/T)) using 1 <;> ring
  have hK : (2+4*c)/T ≤ K*L/T := by
    apply div_le_div_of_nonneg_right _ hT.le
    have he := mul_le_mul_of_nonneg_left (show 1 ≤ L by linarith) (show 0 ≤ K by dsimp [K]; positivity)
    dsimp [K] at he ⊢
    linarith only [he, hc]
  have hnorm : K*L/T = K/L^k := by
    simp only [T, b, pow_succ]
    field_simp [hL0.ne']
  change _ ≤ K/L^k ∧ _ ≤ K/L^k
  rw [← hnorm]
  exact ⟨hFirst.trans hK, hSecond⟩

#print axioms moebius_moments_log_rate

end RoughFifthSwitch
