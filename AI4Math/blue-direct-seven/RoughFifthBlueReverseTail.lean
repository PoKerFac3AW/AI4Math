import RoughFifthBlueReverseShort
import RoughFifthBlueRowSign

open Finset Filter ArithmeticFunction

namespace RoughFifthSwitch

noncomputable abbrev reverseLevel (N : ℕ) := ⌊(N:ℝ)^(1/4:ℝ)⌋₊

noncomputable def reverseTailRow (n D : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => D < d), mangoldtDivisorWeight n d

def aboveCutoffSemiprime (n D : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ D < p ∧ D < q ∧ n = p*q

private theorem two_primes_not_power {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬IsPrimePow (p*q) := by
  intro h
  obtain ⟨s,k,hs,_,he⟩ := (isPrimePow_nat_iff _).mp h
  have h₁ := hp.dvd_of_dvd_pow (he ▸ dvd_mul_right p q : p ∣ s^k)
  have h₂ := hq.dvd_of_dvd_pow (he ▸ dvd_mul_left q p : q ∣ s^k)
  exact hne (((Nat.prime_dvd_prime_iff_eq hp hs).mp h₁).trans
    ((Nat.prime_dvd_prime_iff_eq hq hs).mp h₂).symm)

private theorem semiprime_small_product {n D : ℕ} (h : aboveCutoffSemiprime n D) :
    smallPrimeProduct n D = 1 := by
  obtain ⟨p,q,hp,hq,_,hDp,hDq,rfl⟩ := h
  have hset : (p*q).primeFactors.filter (· ≤ D) = ∅ := by
    ext s
    simp only [mem_filter,notMem_empty,iff_false]
    rintro ⟨hm,hsD⟩
    obtain ⟨hs,hdiv,_⟩ := Nat.mem_primeFactors.mp hm
    rcases hs.dvd_mul.mp hdiv with h | h
    · exact hDp.not_ge ((Nat.prime_dvd_prime_iff_eq hs hp).mp h ▸ hsD)
    · exact hDq.not_ge ((Nat.prime_dvd_prime_iff_eq hs hq).mp h ▸ hsD)
  simp [smallPrimeProduct,hset]

/-- Every distinct semiprime with both prime factors above the cutoff makes
an exact contribution of minus one to the reflected long divisor sum. -/
theorem reflected_above_cutoff_semiprime_eq_neg_one {n D : ℕ} (hD : 1 ≤ D)
    (h : aboveCutoffSemiprime n D) : reverseTailRow n D = -1 := by
  have hR := semiprime_small_product h
  obtain ⟨p,q,hp,hq,hne,_,_,rfl⟩ := h
  have hgt : 1 < p*q := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hq.pos)
  have hId := long_divisor_row_identity (Y := D) hgt
  dsimp only at hId
  rw [hR] at hId
  have hEmpty : (1:ℕ).divisors.filter (fun d => D < d) = ∅ := by
    ext d; simp [Nat.divisors_one]; omega
  rw [hEmpty] at hId
  have hlog := Real.log_pos (by exact_mod_cast hgt : 1 < ((p*q:ℕ):ℝ))
  rw [Nat.cast_mul] at hlog
  simpa [reverseTailRow,normalizedMangoldt,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    (two_primes_not_power hp hq hne),hlog.ne'] using hId

/-- The positive contributions possibly left after discarding rows of nonpositive sign.
The remaining signs inside an overflow row are kept intact. -/
noncomputable def reverseOverflowBlock (N D : ℕ) : ℝ := by
  classical
  exact ∑ uv ∈ switchPairs N (blueCut N), ∑ w ∈ rowPrimes N (uv.1*uv.2),
    let n := N-uv.1*uv.2*w
    if D < smallPrimeProduct n D then reverseTailRow n D else 0

/-- Number of genuine prime-row reflections that are products of two
distinct primes both above the reflected cutoff. -/
noncomputable def reverseSemiprimeCount (N D : ℕ) : ℕ := by
  classical
  exact ∑ uv ∈ switchPairs N (blueCut N),
    ((rowPrimes N (uv.1*uv.2)).filter (fun w => aboveCutoffSemiprime (N-uv.1*uv.2*w) D)).card

theorem reverse_long_le_overflow_minus_semiprimes (N D : ℕ) (hN : 4 ≤ N) (hD : 1 ≤ D) :
    reverseDivisorBlock N (fun d => D < d) ≤ reverseOverflowBlock N D - (reverseSemiprimeCount N D : ℝ) := by
  classical
  unfold reverseDivisorBlock reverseOverflowBlock reverseSemiprimeCount
  rw [Nat.cast_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro uv huv
  let a := uv.1*uv.2
  let S := rowPrimes N a
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
  have ha : 0 < a := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
  have hcard : (((S.filter (fun w => aboveCutoffSemiprime (N-a*w) D)).card : ℕ):ℝ) =
      ∑ w ∈ S, if aboveCutoffSemiprime (N-a*w) D then (1:ℝ) else 0 := by
    rw [← sum_filter]; simp
  rw [hcard,← sum_sub_distrib]
  apply sum_le_sum
  intro w hw
  let n := N-a*w
  obtain ⟨_,_,hHi⟩ := (mem_rowPrimes ha).mp hw
  rw [Nat.mul_assoc] at hHi
  have hn : 1 ≤ n := by dsimp [n]; omega
  change (∑ d ∈ @Finset.filter ℕ (fun d => D < d) (fun _ => Classical.propDecidable _) n.divisors,
    mangoldtDivisorWeight n d) ≤
      (if D < smallPrimeProduct n D then reverseTailRow n D else 0) -
      (if aboveCutoffSemiprime n D then (1:ℝ) else 0)
  have hf : @Finset.filter ℕ (fun d => D < d) (fun _ => Classical.propDecidable _) n.divisors =
      n.divisors.filter (fun d => D < d) := by ext d; simp
  rw [hf]
  change reverseTailRow n D ≤ _
  by_cases hs : aboveCutoffSemiprime n D
  · rw [ite_eq_left hs,semiprime_small_product hs,ite_eq_right (not_lt.mpr hD),
      reflected_above_cutoff_semiprime_eq_neg_one hD hs]; norm_num
  · rw [ite_eq_right hs,sub_zero]
    by_cases h : D < smallPrimeProduct n D
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact long_divisor_row_nonpos hn (le_of_not_gt h)

/-- The original one-sided estimate follows from averaging the retained
signed overflow rows against this explicit negative population. -/
theorem blue_count_main_le_overflow_minus_semiprimes (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N)
          (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) ≤
        reverseOverflowBlock N (reverseLevel N) - (reverseSemiprimeCount N (reverseLevel N):ℝ) +
          ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  filter_upwards [blue_reverse_count_minus_main_long ε hε,eventually_ge_atTop (4:ℕ)] with N hClose hN hEven
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hD : 1 ≤ reverseLevel N := (Nat.le_floor_iff (by positivity)).mpr (by
    simpa only [Nat.cast_one] using (Real.one_le_rpow hN1 (by norm_num : 0 ≤ (1/4:ℝ))))
  have h := (abs_le.mp (hClose hEven)).2
  have ht := reverse_long_le_overflow_minus_semiprimes N (reverseLevel N) hN hD
  dsimp only [reverseLevel] at ht ⊢
  linarith only [h,ht]

/-- For the exact count, bounds on the upper tail at the original rough-window
scale are equivalent to the official Blue estimate. -/
theorem blue_official_upper_iff_reverse_long :
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N)
          (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) ≤ ε*((roughWindow N).card:ℝ)) ↔
     (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
        reverseDivisorBlock N (fun d => reverseLevel N < d) ≤ ε*((roughWindow N).card:ℝ))) := by
  let F := fun N => (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
    switchSingularMain N (blueCut N) (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1)
  let G := fun N => reverseDivisorBlock N (fun d => reverseLevel N < d)
  let W := fun N => ((roughWindow N).card:ℝ)
  obtain ⟨c,hc,hM⟩ := roughWindow_mass_eventually
  have close (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop, Even N → |F N-G N| ≤ δ*W N := by
    filter_upwards [hM,blue_reverse_count_minus_main_long (δ*c) (mul_pos hδ hc),
      eventually_ge_atTop (4:ℕ)] with N hM hE hN hEven
    refine (hE hEven).trans ?_
    have hL := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ)<N)
    have h := mul_le_mul_of_nonneg_left (hM hEven) hδ.le
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    dsimp only [W]
    linarith only [h]
  change (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → F N ≤ ε*W N) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → G N ≤ ε*W N)
  constructor <;> intro h ε hε
  · filter_upwards [h (ε/2) (half_pos hε),close (ε/2) (half_pos hε)] with N hF hC hEven
    linarith only [hF hEven,(abs_le.mp (hC hEven)).1]
  · filter_upwards [h (ε/2) (half_pos hε),close (ε/2) (half_pos hε)] with N hG hC hEven
    linarith only [hG hEven,(abs_le.mp (hC hEven)).2]

#print axioms reflected_above_cutoff_semiprime_eq_neg_one
#print axioms reverse_long_le_overflow_minus_semiprimes
#print axioms blue_count_main_le_overflow_minus_semiprimes
#print axioms blue_official_upper_iff_reverse_long

end RoughFifthSwitch
