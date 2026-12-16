import RoughFifthLongCoprime
import RoughFifthLongDual

open Finset Filter

namespace RoughFifthSwitch

private theorem central_row_bounds {N m k : ℕ} (hm : 0 < m)
    (hk : k ∈ rowIntegers N m) : N < 3*(m*k) ∧ 3*(m*k) < 2*N := by
  have hm3 : 0 < 3*m := by positivity
  have h := mem_Icc.mp hk
  have hlo := (Nat.div_lt_iff_lt_mul hm3).mp (show N/(3*m) < k from h.1)
  have hhi := (Nat.le_div_iff_mul_le hm3).mp h.2
  rw [Nat.mul_comm k (3*m),Nat.mul_assoc] at hlo hhi
  omega

/-- A fixed modulus determines the divisor in each participating semiprime row.
The remaining variable is the complementary factor k and the reflection is N−mk. -/
private theorem modulus_row (N a m : ℕ) (ha : 0 < a) (hm : 0 < m) :
    (∑ w ∈ (rowIntegers N a).filter (fun w => a.Coprime w),
      ∑ d ∈ w.divisors.filter (fun d => a*d = m),
        (Real.log (w/d : ℕ)/Real.log (w : ℝ))*primeIndicator (N-a*w)) =
    if a ∣ m then
      ∑ k ∈ rowIntegers N m,
        if a.Coprime ((m/a)*k) then
          (Real.log (k : ℝ)/Real.log (((m/a)*k : ℕ) : ℝ))*primeIndicator (N-m*k)
        else 0
    else 0 := by
  classical
  by_cases ham : a ∣ m
  · obtain ⟨d,rfl⟩ := ham
    have hd : 0 < d := Nat.pos_of_mul_pos_left hm
    rw [ite_eq_left (dvd_mul_right a d),Nat.mul_div_cancel_left d ha]
    let F := fun k p : ℕ => if a.Coprime (d*k) then
      (Real.log (k : ℝ)/Real.log ((d*k : ℕ) : ℝ))*primeIndicator p else 0
    change _ = ∑ k ∈ rowIntegers N (a*d), F k (N-(a*d)*k)
    rw [← short_reflected_row_sum ha hd F, sum_filter, sum_filter]
    apply sum_congr rfl
    intro w hw
    have hw0 : w ≠ 0 := ((Nat.zero_lt_succ _).trans_le (mem_Icc.mp hw).1).ne'
    by_cases hdw : d ∣ w
    · have hset : w.divisors.filter (fun t => a*t = a*d) = {d} := by
        ext t
        simp only [mem_filter,Nat.mem_divisors,mem_singleton]
        constructor
        · exact fun h => Nat.eq_of_mul_eq_mul_left ha h.2
        · rintro rfl
          exact ⟨⟨hdw,hw0⟩,rfl⟩
      rw [hset]
      simp only [sum_singleton,ite_eq_left hdw,F,Nat.mul_div_cancel' hdw]
    · have hset : w.divisors.filter (fun t => a*t = a*d) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have hx := mem_filter.mp ht
        exact hdw ((Nat.eq_of_mul_eq_mul_left ha hx.2) ▸ (Nat.mem_divisors.mp hx.1).1)
      rw [hset]
      simp only [sum_empty,ite_self,ite_eq_right hdw]
  · rw [ite_eq_right ham]
    apply sum_eq_zero
    intro w _
    apply sum_eq_zero
    intro d hd
    exact (ham ⟨d,(mem_filter.mp hd).2.symm⟩).elim

theorem longModulusMass_eq_progression (N m : ℕ) (cut : ℕ → ℕ → Prop) (hm : 0 < m) :
    longModulusMass N cut m =
      ∑ k ∈ rowIntegers N m, primeIndicator (N-m*k) *
        ∑ uv ∈ switchPairs N cut,
          let a := uv.1*uv.2
          if a ∣ m ∧ a.Coprime ((m/a)*k) then
            Real.log (k : ℝ)/Real.log (((m/a)*k : ℕ) : ℝ) else 0 := by
  classical
  unfold longModulusMass
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro uv huv
  let a := uv.1*uv.2
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
  have ha : 0 < a := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
  rw [modulus_row N a m ha hm]
  by_cases h : a ∣ m
  · rw [ite_eq_left h]
    apply sum_congr rfl
    intro k _
    change (if a.Coprime ((m/a)*k) then _ else _) = _ * (if a ∣ m ∧ a.Coprime ((m/a)*k) then _ else _)
    by_cases hk : a.Coprime ((m/a)*k)
    · rw [ite_eq_left hk,ite_eq_left ⟨h,hk⟩]
      exact mul_comm _ _
    · rw [ite_eq_right hk,ite_eq_right (fun hh => hk hh.2),mul_zero]
  · dsimp only [a] at h ⊢
    simp [h]

/-- In a contributing row k≥2 forces 3m<N. A prime reflection of the composite
mk is coprime to mk in the central window, so each surviving modulus is reduced. -/
theorem longModulusMass_eq_zero_of_outside (N m : ℕ) (cut : ℕ → ℕ → Prop)
    (hm : 0 < m) (hout : N ≤ 3*m ∨ ¬m.Coprime N) : longModulusMass N cut m = 0 := by
  classical
  rw [longModulusMass_eq_progression N m cut hm]
  apply sum_eq_zero
  intro k hk
  have hb := central_row_bounds hm hk
  have hk0 : 0 < k := (Nat.zero_lt_succ _).trans_le (mem_Icc.mp hk).1
  by_cases hk1 : k = 1
  · simp [hk1]
  have hk2 : 2 ≤ k := by omega
  have hlarge := Nat.mul_le_mul_left m hk2
  rcases hout with hn | hco
  · omega
  · by_cases hp : (N-m*k).Prime
    · by_cases hm1 : m = 1
      · exact (hco (hm1 ▸ Nat.coprime_one_left _)).elim
      have hc : ¬(m*k).Prime := by
        intro h
        rcases (Nat.dvd_prime h).mp (dvd_mul_right m k) with h1 | heq
        · exact hm1 h1
        · omega
      exact (hco (Nat.coprime_mul_iff_left.mp
        (composite_reflection_coprime hb.1 hb.2 hc hp)).1).elim
    · simp [primeIndicator,hp]

theorem long_modulus_sum_eq_reduced (N D : ℕ) (cut : ℕ → ℕ → Prop) :
    (∑ m ∈ Ioc D N, (ArithmeticFunction.moebius m : ℝ)*longModulusMass N cut m) =
      ∑ m ∈ (Ioc D N).filter (fun m => 3*m < N ∧ m.Coprime N ∧ Squarefree m),
        (ArithmeticFunction.moebius m : ℝ)*longModulusMass N cut m := by
  classical
  rw [sum_filter]
  apply sum_congr rfl
  intro m hm
  by_cases h : 3*m < N ∧ m.Coprime N ∧ Squarefree m
  · rw [ite_eq_left h]
  rw [ite_eq_right h]
  by_cases hs : Squarefree m
  · have hout : N ≤ 3*m ∨ ¬m.Coprime N := by
      by_cases hlt : 3*m < N
      · exact Or.inr (fun hc => h ⟨hlt,hc,hs⟩)
      · exact Or.inl (Nat.le_of_not_gt hlt)
    rw [longModulusMass_eq_zero_of_outside N m cut (Nat.zero_le D |>.trans_lt (mem_Ioc.mp hm).1) hout,mul_zero]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

#print axioms longModulusMass_eq_progression
#print axioms longModulusMass_eq_zero_of_outside
#print axioms long_modulus_sum_eq_reduced

private theorem fifth_root_pow_large_factor_count_le {N m : ℕ} (hm : 0 < m) :
    (Nat.nthRoot 5 N+1)^(m.primeFactors.filter (fun p => N < p^5)).card ≤ m := by
  let P := m.primeFactors.filter (fun p => N < p^5)
  let s := Nat.nthRoot 5 N + 1
  have hprod : (∏ p ∈ P, p) ∣ m :=
    (prod_dvd_prod_of_subset P m.primeFactors id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  have hP : s^P.card ≤ ∏ p ∈ P, p := by
    rw [← prod_const]
    apply Finset.prod_le_prod
    intro p hp
    exact Nat.succ_le_of_lt ((Nat.nthRoot_lt_iff (by decide : 5 ≠ 0)).mpr (mem_filter.mp hp).2)
  exact hP.trans (Nat.le_of_dvd hm hprod)

private theorem large_primeFactors_card_lt {N m j : ℕ} (hm : 0 < m) (hj : 0 < j)
    (hlevel : m^5 ≤ N^j) : (m.primeFactors.filter (fun p => N < p^5)).card < j := by
  let s := Nat.nthRoot 5 N+1
  have hs : 0 < s := Nat.succ_pos _
  by_contra! h
  have hsm : s^j ≤ m := (Nat.pow_le_pow_right hs h).trans (fifth_root_pow_large_factor_count_le hm)
  have hNs : N < s^5 := Nat.lt_pow_nthRoot_add_one (by decide) N
  have hgt : N^j < (s^j)^5 := by
    rw [← pow_mul, Nat.mul_comm j 5, pow_mul]
    exact Nat.pow_lt_pow_left hNs hj.ne'
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hsm 5).trans hlevel)) hgt

/-- Every m≤N has at most four distinct prime factors above the fifth root of N. -/
theorem large_primeFactors_card_le_four {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (m.primeFactors.filter (fun p => N < p^5)).card ≤ 4 :=
  Nat.le_of_lt_succ (large_primeFactors_card_lt hm (j := 5) (by decide) (Nat.pow_le_pow_left hmN 5))

private theorem modulus_pair_card_le_choose {N m : ℕ} (cut : ℕ → ℕ → Prop)
    (hm : 0 < m) (hrough : ∀ u a, cut u a → N < u^5) :
    ((switchPairs N cut).filter (fun uv => uv.1*uv.2 ∣ m)).card ≤
      (m.primeFactors.filter (fun p => N < p^5)).card.choose 2 := by
  classical
  let S := (switchPairs N cut).filter (fun uv => uv.1*uv.2 ∣ m)
  let P := m.primeFactors.filter (fun p => N < p^5)
  let pair := fun uv : ℕ × ℕ => ({uv.1,uv.2} : Finset ℕ)
  have ordered {uv : ℕ × ℕ} (h : uv ∈ S) : uv.1 < uv.2 :=
    (mem_filter.mp (mem_filter.mp h).1).2.1
  have hinj : Set.InjOn pair (S : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    have hxy (t : ℕ) : (t = x.1 ∨ t = x.2) ↔ (t = y.1 ∨ t = y.2) := by
      simpa only [pair,mem_insert,mem_singleton] using (Finset.ext_iff.mp he t)
    have h₁ := (hxy x.1).mp (Or.inl rfl)
    have h₂ := (hxy x.2).mp (Or.inr rfl)
    have hx' := ordered hx
    have hy' := ordered hy
    exact Prod.ext (by omega) (by omega)
  have hsub : S.image pair ⊆ P.powersetCard 2 := by
    intro T hT
    obtain ⟨uv,huv,rfl⟩ := mem_image.mp hT
    obtain ⟨hpairs,hd⟩ := mem_filter.mp huv
    obtain ⟨hmemb,hlt,hcut,_⟩ := mem_filter.mp hpairs
    obtain ⟨hu,hv⟩ := mem_product.mp hmemb
    have hU := hrough _ _ hcut
    have hV := hU.trans_le (Nat.pow_le_pow_left hlt.le 5)
    have hmem {p : ℕ} (hp : p.Prime) (hdvd : p ∣ m) (hsize : N < p^5) : p ∈ P :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hdvd,hm.ne'⟩,hsize⟩
    apply mem_powersetCard.mpr
    refine ⟨?_,by simp [pair,hlt.ne]⟩
    intro t ht
    rcases (show t = uv.1 ∨ t = uv.2 by simpa [pair] using ht) with rfl | rfl
    · exact hmem (mem_filter.mp hu).2 ((dvd_mul_right _ _).trans hd) hU
    · exact hmem (mem_filter.mp hv).2 ((dvd_mul_left _ _).trans hd) hV
  change S.card ≤ P.card.choose 2
  rw [← card_image_of_injOn hinj, ← card_powersetCard]
  exact card_le_card hsub

/-- Up to N^(3/5) a modulus has at most one switching row, and up to N^(4/5)
it has at most three. The threshold endpoints are included. -/
theorem modulus_pair_card_by_level {N m j : ℕ} (cut : ℕ → ℕ → Prop)
    (hm : 0 < m) (hlevel : m^5 ≤ N^(j+1)) (hrough : ∀ u a, cut u a → N < u^5) :
    ((switchPairs N cut).filter (fun uv => uv.1*uv.2 ∣ m)).card ≤ j.choose 2 :=
  (modulus_pair_card_le_choose cut hm hrough).trans
    (Nat.choose_le_choose 2 (Nat.le_of_lt_succ (large_primeFactors_card_lt hm (Nat.succ_pos j) hlevel)))

/-- Each retained modulus is generated by at most six eligible ordered prime pairs u<v. -/
theorem modulus_pair_card_le_six {N m : ℕ} (cut : ℕ → ℕ → Prop)
    (hm : 0 < m) (hmN : m ≤ N) (hrough : ∀ u a, cut u a → N < u^5) :
    ((switchPairs N cut).filter (fun uv => uv.1*uv.2 ∣ m)).card ≤ 6 :=
  modulus_pair_card_by_level (j := 4) cut hm (Nat.pow_le_pow_left hmN 5) hrough

/-- A majorant by the actual number of primes in the progression, with the
row multiplicity at the modulus's own scale. -/
theorem longModulusMass_le_prime_count_by_level {N m j : ℕ} (cut : ℕ → ℕ → Prop)
    (hm : 0 < m) (hlevel : m^5 ≤ N^(j+1)) (hrough : ∀ u a, cut u a → N < u^5) :
    longModulusMass N cut m ≤
      (j.choose 2 : ℝ) * (((rowIntegers N m).filter (fun k => 2 ≤ k ∧ (N-m*k).Prime)).card : ℝ) := by
  classical
  rw [longModulusMass_eq_progression N m cut hm]
  let S := (switchPairs N cut).filter (fun uv => uv.1*uv.2 ∣ m)
  have hcard : (S.card : ℝ) ≤ (j.choose 2 : ℝ) := by
    exact_mod_cast modulus_pair_card_by_level cut hm hlevel hrough
  rw [show (j.choose 2 : ℝ)*(((rowIntegers N m).filter (fun k => 2 ≤ k ∧ (N-m*k).Prime)).card : ℝ) =
    ∑ k ∈ rowIntegers N m, if 2 ≤ k ∧ (N-m*k).Prime then (j.choose 2 : ℝ) else 0 by
      rw [← sum_filter, sum_const,nsmul_eq_mul,mul_comm]]
  apply sum_le_sum
  intro k hk
  have hk0 : 0 < k := (Nat.zero_lt_succ _).trans_le (mem_Icc.mp hk).1
  by_cases hk1 : k = 1
  · simp [hk1]
  have hk2 : 2 ≤ k := by omega
  by_cases hp : (N-m*k).Prime
  · have hkp : 2 ≤ k ∧ (N-m*k).Prime := ⟨hk2,hp⟩
    simp only [primeIndicator,ite_eq_left hp,one_mul,ite_eq_left hkp]
    apply le_trans ?_ hcard
    rw [show (S.card : ℝ) = ∑ uv ∈ switchPairs N cut,
        if uv.1*uv.2 ∣ m then (1 : ℝ) else 0 by rw [← sum_filter]; simp [S]]
    apply sum_le_sum
    intro uv _
    let a := uv.1*uv.2
    change (if a ∣ m ∧ a.Coprime ((m/a)*k) then _ else _) ≤ if a ∣ m then _ else _
    by_cases ha : a ∣ m
    · rw [ite_eq_left ha]
      split_ifs with h
      · have hd : 0 < m/a := Nat.div_pos (Nat.le_of_dvd hm ha) (Nat.pos_of_dvd_of_pos ha hm)
        have hle := Nat.le_mul_of_pos_left k hd
        have hw : (1 : ℝ) < ((m/a*k : ℕ) : ℝ) := by exact_mod_cast (show 1 < m/a*k by omega)
        apply (div_le_one (Real.log_pos hw)).mpr
        exact Real.log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hle)
      · norm_num
    · simp [ha]
  · simp [primeIndicator,hp]

theorem longModulusMass_le_six_prime_count {N m : ℕ} (cut : ℕ → ℕ → Prop)
    (hm : 0 < m) (hmN : m ≤ N) (hrough : ∀ u a, cut u a → N < u^5) :
    longModulusMass N cut m ≤
      6 * (((rowIntegers N m).filter (fun k => 2 ≤ k ∧ (N-m*k).Prime)).card : ℝ) := by
  simpa only [show (4 : ℕ).choose 2 = 6 from rfl, Nat.cast_ofNat] using
    (longModulusMass_le_prime_count_by_level (j := 4) cut hm (Nat.pow_le_pow_left hmN 5) hrough)

#print axioms large_primeFactors_card_le_four
#print axioms modulus_pair_card_by_level
#print axioms modulus_pair_card_le_six
#print axioms longModulusMass_le_prime_count_by_level
#print axioms longModulusMass_le_six_prime_count

/-- On the uppermost band m≥N^(4/5), k is smaller than either prime in
every eligible row. For squarefree m the coprimality filter disappears.
The participating pairs then depend on m alone throughout its prime progression. -/
theorem longModulusMass_upper_band {N m : ℕ} (cut : ℕ → ℕ → Prop)
    (hm : 0 < m) (hs : Squarefree m) (hlevel : N^4 ≤ m^5)
    (hrough : ∀ u a, cut u a → N < u^5) :
    longModulusMass N cut m =
      ∑ k ∈ rowIntegers N m, primeIndicator (N-m*k) *
        ∑ uv ∈ (switchPairs N cut).filter (fun uv => uv.1*uv.2 ∣ m),
          Real.log (k : ℝ)/Real.log (((m/(uv.1*uv.2))*k : ℕ) : ℝ) := by
  classical
  rw [longModulusMass_eq_progression N m cut hm]
  apply sum_congr rfl
  intro k hk
  have hb := central_row_bounds hm hk
  have hmk : m*k < N := by omega
  have hNp : 0 < N := by omega
  have hkPow : k^5 < N := by
    by_contra! h
    have hbad := (Nat.mul_le_mul hlevel h).trans_lt
      (show m^5*k^5 < N^5 by rw [← mul_pow]; exact Nat.pow_lt_pow_left hmk (by decide))
    rw [show N^4*N = N^5 by ring] at hbad
    exact (Nat.lt_irrefl _) hbad
  have hk0 : 0 < k := (Nat.zero_lt_succ _).trans_le (mem_Icc.mp hk).1
  congr 1
  rw [sum_filter]
  apply sum_congr rfl
  intro uv huv
  let a := uv.1*uv.2
  obtain ⟨hmem,hlt,hcut,_⟩ := mem_filter.mp huv
  obtain ⟨hu,hv⟩ := mem_product.mp hmem
  have hU := hrough _ _ hcut
  have hku : k < uv.1 := by
    by_contra! h
    exact (not_le_of_gt (hkPow.trans hU)) (Nat.pow_le_pow_left h 5)
  change (if a ∣ m ∧ a.Coprime ((m/a)*k) then _ else _) = (if a ∣ m then _ else _)
  by_cases had : a ∣ m
  · have had' : a.Coprime (m/a) := Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' had])
    have hpk {p : ℕ} (hp : p.Prime) (hkp : k < p) : p.Coprime k :=
      hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hkp) (Nat.le_of_dvd hk0 h))
    have hak : a.Coprime k := Nat.coprime_mul_iff_left.mpr
      ⟨hpk (mem_filter.mp hu).2 hku,hpk (mem_filter.mp hv).2 (hku.trans hlt)⟩
    rw [ite_eq_left ⟨had,Nat.coprime_mul_iff_right.mpr ⟨had',hak⟩⟩,ite_eq_left had]
  · rw [ite_eq_right (fun h => had h.1),ite_eq_right had]

#print axioms longModulusMass_upper_band

/-- The reduced support for Red A's actual count at its specified cutoff. -/
theorem red_count_short_reduced_modulus_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |(∑ t ∈ switchBox N (redCut N), primeIndicator (reflected N t)) -
        shortPrimeModel N (shortSwitchLevel N) (redCut N) -
        ∑ m ∈ (Ioc (shortSwitchLevel N) N).filter
          (fun m => 3*m < N ∧ m.Coprime N ∧ Squarefree m),
          (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (redCut N) m| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  filter_upwards [red_count_short_model_modulus_error ε hε] with N hN
  simpa only [long_modulus_sum_eq_reduced N (shortSwitchLevel N) (redCut N)] using hN

#print axioms red_count_short_reduced_modulus_error

/-- Uniformly in two cutoffs below a fixed square-root sublevel, Red A's signed
band equals the increment of the short model up to o(N/log² N). -/
theorem red_modulus_band_subHalf {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D₁ D₂ : ℕ, D₁ ≤ D₂ → (D₂ : ℝ) ≤ (N : ℝ)^θ →
      |(∑ m ∈ Ioc D₁ D₂, (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (redCut N) m) -
        (shortPrimeModel N D₂ (redCut N)-shortPrimeModel N D₁ (redCut N))| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  let e := ε/4
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [switchCount_model_plus_long_subHalf hθ hhalf e he,
    long_block_modulus_error_eventually_le e he,eventually_ge_atTop (32 : ℕ)] with N hSplit hMod hN
  intro D₁ D₂ hle hD
  let cut := redCut N
  let F := ∑ t ∈ switchBox N cut, primeIndicator (reflected N t)
  let x := (N : ℝ)/(Real.log (N : ℝ))^2
  let S := fun D => shortPrimeModel N D cut
  let L := fun D => divisorPrimeBlock N cut (fun a d => D < a*d)
  let f := fun m : ℕ => (ArithmeticFunction.moebius m : ℝ)*longModulusMass N cut m
  let T := fun D => ∑ m ∈ Ioc D N, f m
  have hc (u a : ℕ) (h : cut u a) : N < u^5 ∧ a^2 ≤ N :=
    ⟨rough_red_cutoff (by omega) h.1,h.2.2.2⟩
  have happrox (D : ℕ) (hd : D ≤ D₂) : |F-(S D + L D)| ≤ e*x ∧ |L D-T D| ≤ e*x :=
    ⟨hSplit D cut ((by exact_mod_cast hd : (D : ℝ) ≤ D₂).trans hD) hc,
      hMod D cut (fun u a ha => ⟨(hc u a ha).1,(Nat.le_self_pow (by decide : 2 ≠ 0) a).trans (hc u a ha).2⟩)⟩
  obtain ⟨h₁,h₂⟩ := happrox D₁ hle
  obtain ⟨h₃,h₄⟩ := happrox D₂ le_rfl
  have hDN := (Nat.le_self_pow (by decide : 2 ≠ 0) D₂).trans (square_of_subHalf_level hhalf.le (by omega) hD)
  have hsum : (∑ m ∈ Ioc D₁ D₂, f m) + T D₂ = T D₁ := Finset.sum_Ioc_consecutive f hle hDN
  change |(∑ m ∈ Ioc D₁ D₂, f m) - (S D₂-S D₁)| ≤ ε*x
  rw [eq_sub_of_add_eq hsum]
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  dsimp only [e] at h₁ h₂ h₃ h₄
  constructor <;> linarith

#print axioms red_modulus_band_subHalf

/-- Absolute cancellation in the part of Blue's signed long sum accessible
to Bombieri–Vinogradov. Uniform in the upper endpoint, for each fixed θ<1/2. -/
theorem blue_modulus_band_subHalf_of_prefix {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2)
    (ε : ℝ) (hε : 0 < ε)
    (hPrefix : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^j) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D : ℕ, shortSwitchLevel N ≤ D →
      (D : ℝ) ≤ (N : ℝ)^θ →
      |∑ m ∈ Ioc (shortSwitchLevel N) D,
        (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (blueCut N) m| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  let e := ε/5
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [blue_count_main_modulus_error e he hPrefix,
    blue_model_density_above_short_level e he hPrefix,
    switchSingularMain_density_eventually_le e he,
    switchCount_model_plus_long_subHalf hθ hhalf e he,long_block_modulus_error_eventually_le e he,
    eventually_ge_atTop (32 : ℕ)] with N hBase hModel hMain hSplit hMod hN
  intro hEven D hLo hD
  let cut := blueCut N
  let x := (N : ℝ)/(Real.log (N : ℝ))^2
  let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
  let F := ∑ t ∈ switchBox N cut, primeIndicator (reflected N t)
  let M := switchSingularMain N cut C₂
  let H := (2*C₂*singularFactor N)*shortCentralDensity N cut
  let S := shortPrimeModel N D cut
  let L := divisorPrimeBlock N cut (fun a d => D < a*d)
  let f := fun m : ℕ => (ArithmeticFunction.moebius m : ℝ)*longModulusMass N cut m
  let T := ∑ m ∈ Ioc D N, f m
  let A := ∑ m ∈ Ioc (shortSwitchLevel N) N, f m
  have hc (u a : ℕ) (h : cut u a) : N < u^5 ∧ a^2 ≤ N :=
    ⟨h.1,blueCut_square (by omega) h⟩
  have hSq : D^2 ≤ N := square_of_subHalf_level hhalf.le (by omega) hD
  have hDN := (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans hSq
  have h₀ : |F-M-A| ≤ e*x := hBase hEven
  have h₁ : |F-(S+L)| ≤ e*x := hSplit D cut hD hc
  have h₂ : |S-H| ≤ e*x := hModel hEven D hLo hSq
  have h₃ : |M-H| ≤ e*x := hMain hEven cut hc
  have h₄ : |L-T| ≤ e*x := hMod D cut (fun u a ha =>
    ⟨(hc u a ha).1,(Nat.le_self_pow (by decide : 2 ≠ 0) a).trans (hc u a ha).2⟩)
  have hsum : (∑ m ∈ Ioc (shortSwitchLevel N) D, f m) + T = A := by
    exact Finset.sum_Ioc_consecutive f hLo hDN
  change |∑ m ∈ Ioc (shortSwitchLevel N) D, f m| ≤ ε*x
  rw [eq_sub_of_add_eq hsum]
  rw [abs_le] at h₀ h₁ h₂ h₃ h₄ ⊢
  dsimp only [e] at h₀ h₁ h₂ h₃ h₄
  constructor <;> linarith

#print axioms blue_modulus_band_subHalf_of_prefix

end RoughFifthSwitch
