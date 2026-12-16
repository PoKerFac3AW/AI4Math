import RoughFifthMangoldt

open Finset

namespace RoughFifthSwitch

private theorem triple_above_level {N u v w : ℕ} (hu : N < u^5)
    (hv : N < v^5) (hw : N < w^5) : N < (u*v*w)^2 := by
  let k := Nat.nthRoot 5 N + 1
  have hk : N < k^5 := Nat.lt_pow_nthRoot_add_one (by decide) N
  have hku : k ≤ u := Nat.succ_le_of_lt ((Nat.nthRoot_lt_iff (by decide : 5 ≠ 0)).mpr hu)
  have hkv : k ≤ v := Nat.succ_le_of_lt ((Nat.nthRoot_lt_iff (by decide : 5 ≠ 0)).mpr hv)
  have hkw : k ≤ w := Nat.succ_le_of_lt ((Nat.nthRoot_lt_iff (by decide : 5 ≠ 0)).mpr hw)
  have hkp : k^3 ≤ u*v*w := by
    rw [show k^3 = k*k*k by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hku hkv) hkw
  calc
    N < k^5 := hk
    _ ≤ k^6 := Nat.pow_le_pow_right (by dsimp [k]; omega) (by decide)
    _ = (k^3)^2 := by ring
    _ ≤ (u*v*w)^2 := Nat.pow_le_pow_left hkp 2

/-- At the square-root level the modulus determines both large prime
factors, as well as the remaining divisor. -/
theorem modulus_unique {N u v d u' v' d' : ℕ}
    (hu : u.Prime) (hv : v.Prime) (hu' : u'.Prime) (hv' : v'.Prime)
    (huv : u < v) (huv' : u' < v') (hU : N < u^5) (hU' : N < u'^5)
    (hd : 0 < d) (hlevel : (u*v*d)^2 ≤ N) (heq : u*v*d = u'*v'*d') :
    (u, v, d) = (u', v', d') := by
  have hV : N < v^5 := hU.trans_le (Nat.pow_le_pow_left huv.le 5)
  have hV' : N < v'^5 := hU'.trans_le (Nat.pow_le_pow_left huv'.le 5)
  have hprime {p : ℕ} (hp : p.Prime) (hp_big : N < p^5) (hpm : p ∣ u*v*d) :
      p = u ∨ p = v := by
    rcases hp.dvd_mul.mp hpm with hpab | hpd
    · rcases hp.dvd_mul.mp hpab with hpu | hpv
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hu).mp hpu)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hv).mp hpv)
    · have hpdle := Nat.le_of_dvd hd hpd
      have hle : u*v*p ≤ u*v*d := Nat.mul_le_mul_left _ hpdle
      exact False.elim (not_lt_of_ge ((Nat.pow_le_pow_left hle 2).trans hlevel)
        (triple_above_level hU hV hp_big))
  have hleft := hprime hu' hU' (heq ▸ ((dvd_mul_right u' v').trans (dvd_mul_right _ d')))
  have hright := hprime hv' hV' (heq ▸ ((dvd_mul_left v' u').trans (dvd_mul_right _ d')))
  have heqU : u' = u := by omega
  have heqV : v' = v := by omega
  subst u'
  subst v'
  have heqD := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu.pos hv.pos) heq
  subst d'
  rfl

def switchModulus (row : (ℕ × ℕ) × ℕ) : ℕ :=
  row.1.1 * row.1.2 * row.2

noncomputable def shortDivisorRows (N D : ℕ) (cut : ℕ → ℕ → Prop) :
    Finset ((ℕ × ℕ) × ℕ) := by
  classical
  exact ((switchPairs N cut).product (Icc 1 D)).filter fun row =>
    switchModulus row ≤ D ∧ (switchModulus row).Coprime N

/-- The square-root modulus constraint prevents repeated use of any
individual arithmetic-progression remainder. -/
theorem switchModulus_injOn (N D : ℕ) (cut : ℕ → ℕ → Prop)
    (hD : D^2 ≤ N) (hrough : ∀ u a, cut u a → N < u^5) :
    Set.InjOn switchModulus (shortDivisorRows N D cut : Set ((ℕ × ℕ) × ℕ)) := by
  classical
  have hdata {row : (ℕ × ℕ) × ℕ} (hrow : row ∈ shortDivisorRows N D cut) :
      row.1.1.Prime ∧ row.1.2.Prime ∧ row.1.1 < row.1.2 ∧
        N < row.1.1^5 ∧ 0 < row.2 ∧ switchModulus row ≤ D := by
    obtain ⟨hprod, hmod, _⟩ := mem_filter.mp hrow
    obtain ⟨hpair, hd⟩ := mem_product.mp hprod
    obtain ⟨hprimes, huv, hcut, _⟩ := mem_filter.mp hpair
    obtain ⟨hu, hv⟩ := mem_product.mp hprimes
    exact ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2, huv,
      hrough _ _ hcut, (mem_Icc.mp hd).1, hmod⟩
  intro row hrow row' hrow' heq
  obtain ⟨⟨u, v⟩, d⟩ := row
  obtain ⟨⟨u', v'⟩, d'⟩ := row'
  obtain ⟨hu, hv, huv, hU, hd, hmod⟩ := hdata hrow
  obtain ⟨hu', hv', huv', hU', _, _⟩ := hdata hrow'
  have hlevel : (u*v*d)^2 ≤ N := (Nat.pow_le_pow_left hmod 2).trans hD
  have h := modulus_unique hu hv hu' hv' huv huv' hU hU' hd hlevel heq
  simpa only [Prod.mk.injEq, and_assoc] using h

/-- Transfer a rowwise error to a single sum over the reduced moduli
available to Bombieri–Vinogradov. The multiplier in front of that sum is one. -/
theorem shortDivisorRows_abs_sum_le (N D : ℕ) (cut : ℕ → ℕ → Prop)
    (E : ((ℕ × ℕ) × ℕ) → ℝ) (B : ℕ → ℝ)
    (hD : D^2 ≤ N) (hrough : ∀ u a, cut u a → N < u^5)
    (hB : ∀ m, 0 ≤ B m)
    (hE : ∀ row ∈ shortDivisorRows N D cut, |E row| ≤ B (switchModulus row)) :
    |∑ row ∈ shortDivisorRows N D cut, E row| ≤
      ∑ m ∈ (Icc 1 D).filter (fun m => m.Coprime N), B m := by
  classical
  let R := shortDivisorRows N D cut
  have hpos {row : (ℕ × ℕ) × ℕ} (hr : row ∈ R) : 1 ≤ switchModulus row := by
    obtain ⟨hprod, _⟩ := mem_filter.mp hr
    obtain ⟨hpair, hd⟩ := mem_product.mp hprod
    obtain ⟨hprimes, _⟩ := mem_filter.mp hpair
    obtain ⟨hu, hv⟩ := mem_product.mp hprimes
    have hu0 := (mem_filter.mp hu).2.pos
    have hv0 := (mem_filter.mp hv).2.pos
    have hd0 : 0 < row.2 := (mem_Icc.mp hd).1
    exact Nat.mul_pos (Nat.mul_pos hu0 hv0) hd0
  have hs : R.image switchModulus ⊆ (Icc 1 D).filter (fun m => m.Coprime N) := by
    intro m hm
    obtain ⟨row, hr, rfl⟩ := mem_image.mp hm
    have hm' := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos hr, hm'.1⟩, hm'.2⟩
  calc
    _ ≤ ∑ row ∈ R, |E row| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ row ∈ R, B (switchModulus row) := sum_le_sum hE
    _ = ∑ m ∈ R.image switchModulus, B m :=
      (sum_image (switchModulus_injOn N D cut hD hrough)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => hB m)

#print axioms modulus_unique
#print axioms switchModulus_injOn
#print axioms shortDivisorRows_abs_sum_le




noncomputable def mangoldtDivisorWeight (w d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * Real.log (w / d : ℕ) / Real.log (w : ℝ)

theorem normalizedMangoldt_eq_divisor_sum (w : ℕ) :
    normalizedMangoldt w = ∑ d ∈ w.divisors, mangoldtDivisorWeight w d := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f w)
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply,
    ArithmeticFunction.intCoe_apply, Nat.sum_divisorsAntidiagonal
      (fun i j => (ArithmeticFunction.moebius i : ℝ) * Real.log (j : ℝ))] at h
  simpa only [normalizedMangoldt, mangoldtDivisorWeight, ← sum_div] using
    (congrArg (fun x : ℝ => x / Real.log (w : ℝ)) h).symm

noncomputable def divisorWeightedBox (N : ℕ) (cut : ℕ → ℕ → Prop)
    (keep : ℕ → ℕ → Prop) : ℝ := by
  classical
  exact ∑ uv ∈ switchPairs N cut, ∑ w ∈ rowIntegers N (uv.1*uv.2),
    (∑ d ∈ w.divisors.filter (fun d => keep (uv.1*uv.2) d), mangoldtDivisorWeight w d) *
      normalizedMangoldt (N-uv.1*uv.2*w)

/-- The actual doubly weighted box splits at a cutoff on the progression
modulus, before any approximation of the prime sums. -/
theorem weightedBox_eq_divisor_blocks (N D : ℕ) (cut : ℕ → ℕ → Prop) :
    weightedBox N cut = divisorWeightedBox N cut (fun a d => a*d ≤ D) +
      divisorWeightedBox N cut (fun a d => D < a*d) := by
  classical
  unfold weightedBox divisorWeightedBox
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro uv _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [← add_mul, normalizedMangoldt_eq_divisor_sum]
  congr 1
  simpa only [not_le] using
    (sum_filter_add_sum_filter_not w.divisors
      (fun d => uv.1 * uv.2 * d ≤ D) (mangoldtDivisorWeight w)).symm

private theorem mem_rowIntegers_iff {N a w : ℕ} (ha : 0 < a) :
    w ∈ rowIntegers N a ↔ N < 3*a*w ∧ 3*a*w < 2*N := by
  have hd : 0 < 3*a := by positivity
  have hlo : N/(3*a)+1 ≤ w ↔ N < 3*a*w :=
    Nat.succ_le_iff.trans (by rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm w])
  have hhi : w ≤ (2*N-1)/(3*a) ↔ 3*a*w ≤ 2*N-1 := by
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm w]
  rw [rowIntegers, mem_Icc, hlo, hhi]
  omega

theorem row_multiples_eq_image {N a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    (rowIntegers N a).filter (fun w => d ∣ w) =
      (rowIntegers N (a*d)).image (fun k => d*k) := by
  have had := Nat.mul_pos ha hd
  ext w
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hw, k, rfl⟩
    exact ⟨k, (mem_rowIntegers_iff had).mpr (by
      simpa only [Nat.mul_assoc] using (mem_rowIntegers_iff ha).mp hw), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(mem_rowIntegers_iff ha).mpr (by
      simpa only [Nat.mul_assoc] using (mem_rowIntegers_iff had).mp hk), dvd_mul_right d k⟩

/-- The divisor contribution from one pair maps to the exact progression
with modulus a*d in the reflected window. -/
theorem short_reflected_row_sum {N a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (F : ℕ → ℕ → ℝ) :
    (∑ w ∈ (rowIntegers N a).filter (fun w => d ∣ w), F (w/d) (N-a*w)) =
      ∑ k ∈ rowIntegers N (a*d), F k (N-(a*d)*k) := by
  rw [row_multiples_eq_image ha hd, sum_image]
  · apply sum_congr rfl
    intro k _
    rw [Nat.mul_div_cancel_left k hd, Nat.mul_assoc]
  · intro x hx y hy h
    exact Nat.eq_of_mul_eq_mul_left hd h

theorem reflected_row_modEq {N m k : ℕ} (hm : 0 < m) (hk : k ∈ rowIntegers N m) :
    (N-m*k) ≡ N [MOD m] := by
  have hle : m*k ≤ N := by
    have hhi := ((mem_rowIntegers_iff hm).mp hk).2
    rw [Nat.mul_assoc] at hhi
    omega
  have hzero : m*k ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m k)
  simpa only [Nat.sub_zero] using Nat.ModEq.sub hle (Nat.zero_le N) Nat.ModEq.rfl hzero

#print axioms weightedBox_eq_divisor_blocks
#print axioms short_reflected_row_sum
#print axioms reflected_row_modEq


/-- Reindex the long divisor block by the complementary factor k = w/d.
The reflection stays in the same interval and the complementary factor
satisfies 3*D*k < 2*N. -/
theorem long_divisor_row_eq_complement (N D a : ℕ) (ha : 0 < a) (F : ℕ → ℕ → ℝ) :
    (∑ w ∈ rowIntegers N a, ∑ d ∈ w.divisors.filter (fun d => D < a*d), F w d) =
      ∑ k ∈ (Icc 1 N).filter (fun k => 3*D*k < 2*N),
        ∑ d ∈ (rowIntegers N (a*k)).filter (fun d => D < a*d), F (d*k) d := by
  classical
  let A := (rowIntegers N a).sigma (fun w => w.divisors.filter (fun d => D < a*d))
  let K := (Icc 1 N).filter (fun k => 3*D*k < 2*N)
  let B := K.sigma (fun k => (rowIntegers N (a*k)).filter (fun d => D < a*d))
  have hprod (d k : ℕ) : 3*a*(d*k) = 3*(a*k)*d := by ring
  have hForward (x : Σ _ : ℕ, ℕ) (hx : x ∈ A) : (⟨x.1/x.2, x.2⟩ : Σ _ : ℕ, ℕ) ∈ B := by
    obtain ⟨hw, hfd⟩ := mem_sigma.mp hx
    obtain ⟨hd, hD⟩ := mem_filter.mp hfd
    obtain ⟨hdvd, hw0⟩ := Nat.mem_divisors.mp hd
    let k := x.1/x.2
    have hwEq : x.2*k = x.1 := Nat.mul_div_cancel' hdvd
    have hk : 0 < k := by
      refine Nat.pos_of_ne_zero (fun hk0 => hw0 ?_)
      rw [hk0, Nat.mul_zero] at hwEq
      exact hwEq.symm
    have hwN : x.1 ≤ N := by
      have hwle := Nat.le_mul_of_pos_left x.1 ha
      have hhi := ((mem_rowIntegers_iff ha).mp hw).2
      rw [Nat.mul_assoc] at hhi
      omega
    have hkN : k ≤ N := (Nat.div_le_self ..).trans hwN
    have hb : 3*D*k < 2*N := calc
      _ < 3*(a*x.2)*k := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hD (by decide)) hk
      _ = 3*a*x.1 := by rw [← hwEq]; ring
      _ < _ := ((mem_rowIntegers_iff ha).mp hw).2
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hk, hkN⟩, hb⟩, mem_filter.mpr ⟨?_, hD⟩⟩
    apply (mem_rowIntegers_iff (Nat.mul_pos ha hk)).mpr
    rw [← hprod, hwEq]
    exact (mem_rowIntegers_iff ha).mp hw
  have hBack (x : Σ _ : ℕ, ℕ) (hx : x ∈ B) : (⟨x.2*x.1, x.2⟩ : Σ _ : ℕ, ℕ) ∈ A := by
    obtain ⟨hk, hfd⟩ := mem_sigma.mp hx
    obtain ⟨hd, hD⟩ := mem_filter.mp hfd
    have hk0 : 0 < x.1 := (mem_Icc.mp (mem_filter.mp hk).1).1
    have hd0 : 0 < x.2 := (Nat.succ_le_succ (Nat.zero_le _)).trans (mem_Icc.mp hd).1
    refine mem_sigma.mpr ⟨?_, mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _, (Nat.mul_pos hd0 hk0).ne'⟩, hD⟩⟩
    apply (mem_rowIntegers_iff ha).mpr
    rw [hprod]
    exact (mem_rowIntegers_iff (Nat.mul_pos ha hk0)).mp hd
  simp only [sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1/x.2, x.2⟩) (fun x _ => ⟨x.2*x.1, x.2⟩)
    hForward hBack ?_ ?_ ?_
  · intro x hx
    have hdvd := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hx).2).1).1
    exact congrArg (fun w : ℕ => (⟨w, x.2⟩ : Σ _ : ℕ, ℕ)) (Nat.mul_div_cancel' hdvd)
  · intro x hx
    have hd := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hx).2).1).1
    have hd0 : 0 < x.2 := (Nat.succ_le_succ (Nat.zero_le _)).trans hd
    exact congrArg (fun k : ℕ => (⟨k, x.2⟩ : Σ _ : ℕ, ℕ)) (Nat.mul_div_cancel_left x.1 hd0)
  · intro x hx
    have hdvd := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hx).2).1).1
    rw [Nat.mul_div_cancel' hdvd]

#print axioms long_divisor_row_eq_complement


/-- The remaining sector of the actual weighted box is a Möbius–prime
correlation with the complementary factor k in a shorter range. -/
theorem long_weightedRow_eq_moebiusPrime (N D a : ℕ) (ha : 0 < a) :
    (∑ w ∈ rowIntegers N a,
      (∑ d ∈ w.divisors.filter (fun d => D < a*d), mangoldtDivisorWeight w d) *
        normalizedMangoldt (N-a*w)) =
      ∑ k ∈ (Icc 1 N).filter (fun k => 3*D*k < 2*N),
        ∑ d ∈ (rowIntegers N (a*k)).filter (fun d => D < a*d),
          ((ArithmeticFunction.moebius d : ℝ) * Real.log (k : ℝ) /
            Real.log (d*k : ℕ)) * normalizedMangoldt (N-(a*k)*d) := by
  simp_rw [sum_mul]
  rw [long_divisor_row_eq_complement N D a ha
    (fun w d => mangoldtDivisorWeight w d * normalizedMangoldt (N-a*w))]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro d hd
  have hd0 : 0 < d :=
    (Nat.succ_le_succ (Nat.zero_le _)).trans (mem_Icc.mp (mem_filter.mp hd).1).1
  simp only [mangoldtDivisorWeight, Nat.mul_div_cancel_left k hd0]
  rw [show a*(d*k) = (a*k)*d by ring]

/-- A rough third factor in either switch row has at most two prime
factors, with multiplicity. -/
theorem row_rough_card_le_two {N u v w : ℕ} (huv : u ≤ v) (hu : N < u^5)
    (hrow : w ∈ rowIntegers N (u*v)) (hrough : N < w.minFac^5) :
    w.primeFactorsList.length ≤ 2 := by
  let k := Nat.nthRoot 5 N + 1
  have hk : N < k^5 := Nat.lt_pow_nthRoot_add_one (by decide) N
  have hk0 : 0 < k := Nat.succ_pos _
  have hku : k ≤ u := Nat.succ_le_of_lt ((Nat.nthRoot_lt_iff (by decide : 5 ≠ 0)).mpr hu)
  have ha : 0 < u*v := Nat.mul_pos (hk0.trans_le hku) (hk0.trans_le (hku.trans huv))
  have ha' : k^2 ≤ u*v := by
    rw [pow_two]
    exact Nat.mul_le_mul hku (hku.trans huv)
  have hw0 : 0 < w := (Nat.succ_le_succ (Nat.zero_le _)).trans (mem_Icc.mp hrow).1
  have hwk : w < k^3 := by
    by_contra! h
    have h3 : 3*k^5 ≤ 3*(u*v)*w := calc
      _ = 3*k^2*k^3 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 3 ha') h
    have hHi := ((mem_rowIntegers_iff ha).mp hrow).2
    omega
  have hFac : k ≤ w.minFac :=
    Nat.succ_le_of_lt ((Nat.nthRoot_lt_iff (by decide : 5 ≠ 0)).mpr hrough)
  have hProd : k^w.primeFactorsList.length ≤ w := by
    calc
      _ ≤ w.primeFactorsList.prod := List.pow_length_le_prod _ _ (fun p hp =>
        hFac.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
          (Nat.dvd_of_mem_primeFactorsList hp)))
      _ = w := Nat.prod_primeFactorsList hw0.ne'
  by_contra! h
  exact not_lt_of_ge ((Nat.pow_le_pow_right hk0 (show 3 ≤ w.primeFactorsList.length from h)).trans hProd) hwk

#print axioms long_weightedRow_eq_moebiusPrime
#print axioms row_rough_card_le_two


/-- For a modulus up to the square-root level the central reflected primes
can occur only in the reduced residue class. -/
theorem reflected_prime_coprime_of_square_level {N m k : ℕ}
    (hN : 10 ≤ N) (hm : 0 < m) (hlevel : m^2 ≤ N)
    (hk : k ∈ rowIntegers N m) (hp : (N-m*k).Prime) : m.Coprime N := by
  have h3m : 3*m < N := by
    by_cases h : m ≤ 3
    · omega
    · have h4 : 3 < m := lt_of_not_ge h
      exact (Nat.mul_lt_mul_of_pos_right h4 hm).trans_le (by simpa only [pow_two] using hlevel)
  have hHi := ((mem_rowIntegers_iff hm).mp hk).2
  rw [Nat.mul_assoc] at hHi
  have hpbig : m < N-m*k := by omega
  have hg_dvd : m.gcd N ∣ N-m*k :=
    Nat.dvd_sub (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left m N).trans (dvd_mul_right m k))
  rcases (Nat.dvd_prime hp).mp hg_dvd with hG | hG
  · exact hG
  · have hle := Nat.le_of_dvd hm (Nat.gcd_dvd_left m N)
    exact False.elim (not_lt_of_ge (by simpa only [hG] using hle) hpbig)

theorem reflected_primeIndicator_zero_of_noncoprime {N m k : ℕ}
    (hN : 10 ≤ N) (hm : 0 < m) (hlevel : m^2 ≤ N)
    (hk : k ∈ rowIntegers N m) (hcop : ¬m.Coprime N) :
    primeIndicator (N-m*k) = 0 := by
  have hn : ¬(N-m*k).Prime := fun h => hcop (reflected_prime_coprime_of_square_level hN hm hlevel hk h)
  simp [primeIndicator, hn]

#print axioms reflected_prime_coprime_of_square_level
#print axioms reflected_primeIndicator_zero_of_noncoprime

end RoughFifthSwitch

