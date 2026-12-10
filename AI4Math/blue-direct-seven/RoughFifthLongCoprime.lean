import RoughFifthMainComparison

open Finset Filter

namespace RoughFifthSwitch

private theorem divisor_card_mul_prime {p j : ℕ} (hp : p.Prime) :
    (p*j).divisors.card ≤ 2*j.divisors.card := by
  classical
  have hsub : (p*j).divisors ⊆ j.divisors ∪ j.divisors.image (fun t => p*t) := by
    intro d hd
    obtain ⟨hdiv,hne⟩ := Nat.mem_divisors.mp hd
    have hj : j ≠ 0 := fun hj => hne (by simp [hj])
    by_cases hpd : p ∣ d
    · obtain ⟨t,rfl⟩ := hpd
      exact mem_union_right _ (mem_image.mpr ⟨t,Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hdiv,hj⟩,rfl⟩)
    · exact mem_union_left _ (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdiv,hj⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (by omega)))

/-- Total divisor multiplicity of the multiples of p in one switching row. -/
theorem prime_multiple_divisors_in_row (N a p : ℕ) (ha : 0 < a) (hp : p.Prime) :
    (∑ w ∈ (rowIntegers N a).filter (fun w => p ∣ w), (w.divisors.card : ℝ)) ≤
      (2*(N : ℝ)/((a : ℝ)*p))*(1+Real.log (N : ℝ))^2 := by
  classical
  let S := (rowIntegers N a).filter (fun w => p ∣ w)
  let F := fun j : ℕ => (j.divisors.card : ℝ)/(j : ℝ)
  let C := 2*(N : ℝ)/((a : ℝ)*p)
  have hcp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hca : 0 < (a : ℝ) := by exact_mod_cast ha
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrow {w : ℕ} (hw : w ∈ S) :
      0 < w/p ∧ a*p*(w/p) ≤ N ∧ p*(w/p) = w := by
    obtain ⟨hr,hd⟩ := mem_filter.mp hw
    have he := Nat.mul_div_cancel' hd
    have hlow : 0 < w := (Nat.zero_lt_succ _).trans_le (mem_Icc.mp hr).1
    have hi := (Nat.le_div_iff_mul_le (by positivity : 0 < 3*a)).mp (mem_Icc.mp hr).2
    rw [show w*(3*a) = 3*(a*w) by ring] at hi
    refine ⟨Nat.pos_of_mul_pos_left (he.symm ▸ hlow), ?_, he⟩
    rw [Nat.mul_assoc, he]
    omega
  have hInj : Set.InjOn (fun w : ℕ => w/p) S := by
    intro x hx y hy he
    exact (hrow hx).2.2.symm.trans ((congrArg (fun j => p*j) he).trans (hrow hy).2.2)
  have hSubset : S.image (fun w => w/p) ⊆ Icc 1 N := by
    intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨(hrow hw).1,(Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hp.pos)).trans
      (hrow hw).2.1⟩
  have hSum : (∑ j ∈ Icc 1 N, F j) ≤ (1+Real.log (N : ℝ))^2 := by
    have h := OAI.LargePrimeGaps.sum_divisorMultiplicity_reciprocal_le 2 N
    simp only [OAI.LargePrimeGaps.divisorMultiplicity_two] at h
    have hh : 0 ≤ (harmonic N : ℝ) := by
      rw [harmonic_eq_interval]
      exact sum_nonneg (fun _ _ => by positivity)
    exact h.trans (pow_le_pow_left₀ hh (harmonic_le_one_add_log N) 2)
  calc
    _ ≤ ∑ w ∈ S, C*F (w/p) := by
      apply sum_le_sum
      intro w hw
      let j := w/p
      obtain ⟨hj,hN,he⟩ := hrow hw
      have hc : (w.divisors.card : ℝ) ≤ 2*(j.divisors.card : ℝ) := by
        have h := divisor_card_mul_prime (j := j) hp
        rw [show p*j = w from he] at h
        exact_mod_cast h
      have hjr : 0 < (j : ℝ) := by exact_mod_cast hj
      have hNr : (a : ℝ)*p*j ≤ (N : ℝ) := by exact_mod_cast hN
      apply hc.trans
      dsimp only [C,F]
      change 2*(j.divisors.card : ℝ) ≤ 2*(N : ℝ)/((a : ℝ)*p)*((j.divisors.card : ℝ)/(j : ℝ))
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hNr (Nat.cast_nonneg j.divisors.card : (0 : ℝ) ≤ _)]
    _ = C*(∑ j ∈ S.image (fun w => w/p), F j) := by rw [sum_image hInj,mul_sum]
    _ ≤ C*(∑ j ∈ Icc 1 N, F j) := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hSubset (fun _ _ _ => by dsimp [F]; positivity)) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum hC

/-- This counts every divisor of every overlapping third factor, including
all divisors discarded by the switching cutoff. -/
noncomputable def sharedFactorDivisorMass (N : ℕ) (cut : ℕ → ℕ → Prop) : ℝ :=
  ∑ uv ∈ switchPairs N cut,
    ∑ w ∈ (rowIntegers N (uv.1*uv.2)).filter (fun w => ¬ (uv.1*uv.2).Coprime w),
      (w.divisors.card : ℝ)

theorem sharedFactorDivisorMass_le (N : ℕ) (cut : ℕ → ℕ → Prop) (s : ℝ) (hs : 0 < s)
    (hcut : ∀ u a, cut u a → s ≤ (u : ℝ) ∧ a ≤ N) :
    sharedFactorDivisorMass N cut ≤ 16*(N : ℝ)*(1+Real.log (N : ℝ))^3/s := by
  classical
  let l := 1+Real.log (N : ℝ)
  let C := 4*(N : ℝ)*l^2/s
  have hRow (uv : ℕ × ℕ) (huv : uv ∈ switchPairs N cut) :
      (∑ w ∈ (rowIntegers N (uv.1*uv.2)).filter (fun w => ¬ (uv.1*uv.2).Coprime w),
        (w.divisors.card : ℝ)) ≤ C*(1/((uv.1*uv.2).totient : ℝ)) := by
    obtain ⟨hm, hlt, hc, _⟩ := mem_filter.mp huv
    obtain ⟨hu, hv⟩ := mem_product.mp hm
    have hpu := (mem_filter.mp hu).2
    have hpv := (mem_filter.mp hv).2
    let a := uv.1*uv.2
    have ha : 0 < a := Nat.mul_pos hpu.pos hpv.pos
    have hS := (hcut _ _ hc).1
    have hSv : s ≤ (uv.2 : ℝ) := hS.trans (by exact_mod_cast hlt.le)
    have hpart :
        (∑ w ∈ (rowIntegers N a).filter (fun w => ¬ a.Coprime w), (w.divisors.card : ℝ)) ≤
        (∑ w ∈ (rowIntegers N a).filter (fun w => uv.1 ∣ w), (w.divisors.card : ℝ)) +
        (∑ w ∈ (rowIntegers N a).filter (fun w => uv.2 ∣ w), (w.divisors.card : ℝ)) := by
      simp only [sum_filter, ← sum_add_distrib]
      apply sum_le_sum
      intro w _
      by_cases h₁ : uv.1 ∣ w <;> by_cases h₂ : uv.2 ∣ w
      all_goals simp [a, Nat.coprime_mul_iff_left, hpu.coprime_iff_not_dvd,
        hpv.coprime_iff_not_dvd, h₁, h₂]
    have ht : 0 < (a.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
    have hra : 0 < (a : ℝ) := by exact_mod_cast ha
    have hcomp {p : ℕ} (hsp : s ≤ (p : ℝ)) :
        2*(N : ℝ)/((a : ℝ)*p)*l^2 ≤ (2*(N : ℝ)*l^2/s)*(1/(a.totient : ℝ)) := by
      have hden := mul_le_mul (show (a.totient : ℝ) ≤ a by exact_mod_cast Nat.totient_le a)
        hsp hs.le hra.le
      calc
        _ = (2*(N : ℝ)*l^2)/((a : ℝ)*p) := by ring
        _ ≤ (2*(N : ℝ)*l^2)/((a.totient : ℝ)*s) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos ht hs) hden
        _ = _ := by ring
    exact hpart.trans ((add_le_add ((prime_multiple_divisors_in_row N a uv.1 ha hpu).trans (hcomp hS))
      ((prime_multiple_divisors_in_row N a uv.2 ha hpv).trans (hcomp hSv))).trans_eq
        (by dsimp only [C]; ring))
  calc
    _ ≤ ∑ uv ∈ switchPairs N cut, C*(1/((uv.1*uv.2).totient : ℝ)) := sum_le_sum hRow
    _ = _ := (mul_sum ..).symm
    C*(∑ uv ∈ switchPairs N cut, 1/((uv.1*uv.2).totient : ℝ)) ≤ C*(4*l) :=
      mul_le_mul_of_nonneg_left (switchPairs_totient_reciprocal_le N cut
        (fun u a hc => (hcut u a hc).2)) (by dsimp [C]; positivity)
    _ = _ := by dsimp only [C,l]; ring

#print axioms prime_multiple_divisors_in_row
#print axioms sharedFactorDivisorMass_le

noncomputable def coprimeThirdDivisorBlock (N : ℕ) (cut keep : ℕ → ℕ → Prop) : ℝ := by
  classical
  exact ∑ uv ∈ switchPairs N cut,
    let a := uv.1*uv.2
    ∑ w ∈ (rowIntegers N a).filter (fun w => a.Coprime w),
      (∑ d ∈ w.divisors.filter (fun d => keep a d), mangoldtDivisorWeight w d) *
        primeIndicator (N-a*w)

private theorem abs_divisor_weight_le_one {w d : ℕ} (hd : d ∈ w.divisors) :
    |mangoldtDivisorWeight w d| ≤ 1 := by
  obtain ⟨hdv,hw⟩ := Nat.mem_divisors.mp hd
  by_cases hw1 : w = 1
  · simp [mangoldtDivisorWeight,hw1]
  have hd0 := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hw)
  have hj : 0 < w/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hw) hdv) hd0
  have hlog := Real.log_pos (show (1 : ℝ) < w by exact_mod_cast (show 1 < w by omega))
  have hb := Real.log_le_log (show (0 : ℝ) < (w/d : ℕ) by exact_mod_cast hj)
    (show ((w/d : ℕ) : ℝ) ≤ w by exact_mod_cast Nat.div_le_self w d)
  have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  rw [mangoldtDivisorWeight,abs_div,abs_mul,abs_of_pos hlog,
    abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (div_le_one hlog).mpr ((mul_le_of_le_one_left
    (Real.log_natCast_nonneg _) hμ).trans hb)

theorem divisorPrimeBlock_coprimeThird_error (N : ℕ) (cut keep : ℕ → ℕ → Prop) :
    |divisorPrimeBlock N cut keep-coprimeThirdDivisorBlock N cut keep| ≤
      sharedFactorDivisorMass N cut := by
  classical
  let F := fun a w : ℕ =>
    (∑ d ∈ w.divisors.filter (fun d => keep a d), mangoldtDivisorWeight w d) *
      primeIndicator (N-a*w)
  have hF (a w : ℕ) : |F a w| ≤ w.divisors.card := by
    have h₁ : |∑ d ∈ w.divisors.filter (fun d => keep a d), mangoldtDivisorWeight w d| ≤
        w.divisors.card := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _d ∈ w.divisors.filter (fun d => keep a d), (1 : ℝ) :=
          sum_le_sum (fun _ hd => abs_divisor_weight_le_one (mem_filter.mp hd).1)
        _ ≤ (w.divisors.card : ℝ) := by
          simp only [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_le_card (filter_subset (fun d => keep a d) w.divisors)
    by_cases hp : (N-a*w).Prime
    · simpa [F,primeIndicator,hp] using h₁
    · simp [F,primeIndicator,hp]
  unfold divisorPrimeBlock coprimeThirdDivisorBlock
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro uv _
  let a := uv.1*uv.2
  have hsplit := sum_filter_add_sum_filter_not (rowIntegers N a) (fun w => a.Coprime w) (F a)
  change |(∑ w ∈ rowIntegers N a, F a w) -
    (∑ w ∈ (rowIntegers N a).filter (fun w => a.Coprime w), F a w)| ≤ _
  rw [← hsplit,add_sub_cancel_left]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun w _ => hF a w))

/-- For both official boxes, imposing coprimality of the third factor
with the semiprime row costs o(N/log² N), for any divisor cutoff. -/
theorem coprimeThird_error_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ cut keep : ℕ → ℕ → Prop,
      (∀ u a, cut u a → N < u^5 ∧ a ≤ N) →
      |divisorPrimeBlock N cut keep-coprimeThirdDivisorBlock N cut keep| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop (1 : ℝ)
  have hSmall := hCast.eventually
    ((isLittleO_log_rpow_rpow_atTop 5 (show 0 < (1/5 : ℝ) by norm_num)).bound
      (show 0 < ε/128 by positivity))
  filter_upwards [hLog,hSmall,eventually_ge_atTop (1 : ℕ)] with N hLog hSmall hN
  intro cut keep hcut
  let n := (N : ℝ)
  let l := Real.log n
  let s := n^(1/5 : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hN
  have hs : 0 < s := Real.rpow_pos_of_pos hn _
  have hl : 1 ≤ l := hLog
  have hl0 := zero_lt_one.trans_le hl
  have hr : l^5 ≤ (ε/128)*s := by
    change ‖l^(5 : ℝ)‖ ≤ (ε/128)*‖s‖ at hSmall
    simpa only [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg hl0.le _),Real.norm_of_nonneg hs.le] using hSmall
  have hbound := sharedFactorDivisorMass_le N cut s hs (fun u a hc => by
    obtain ⟨hu,ha⟩ := hcut u a hc
    refine ⟨?_,ha⟩
    apply (pow_le_pow_iff_left₀ hs.le (Nat.cast_nonneg u) (by decide : 5 ≠ 0)).mp
    dsimp only [s]
    rw [← Real.rpow_natCast (n^(1/5 : ℝ)) 5, ← Real.rpow_mul hn.le]
    norm_num
    dsimp only [n]
    exact_mod_cast hu.le)
  apply ((divisorPrimeBlock_coprimeThird_error N cut keep).trans hbound).trans
  change 16*n*(1+l)^3/s ≤ ε*(n/l^2)
  have hl₃ := pow_le_pow_left₀ (by linarith : 0 ≤ 1+l) (show 1+l ≤ 2*l by linarith) 3
  calc
    _ ≤ 16*n*(2*l)^3/s := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl₃ (by positivity)) hs.le
    _ = (128*l^5/s)*(n/l^2) := by field_simp [hl0.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr (by linarith only [hr]))
      (by positivity)

#print axioms divisorPrimeBlock_coprimeThird_error
#print axioms coprimeThird_error_eventually_le

/-- In the coprime rows the sign belongs to the full modulus uv*d.
The inner weight includes the actual reflected-prime test. -/
noncomputable def longModulusMass (N : ℕ) (cut : ℕ → ℕ → Prop) (m : ℕ) : ℝ := by
  classical
  exact ∑ uv ∈ switchPairs N cut,
    let a := uv.1*uv.2
    ∑ w ∈ (rowIntegers N a).filter (fun w => a.Coprime w),
      ∑ d ∈ w.divisors.filter (fun d => a*d = m),
        (Real.log (w/d : ℕ)/Real.log (w : ℝ))*primeIndicator (N-a*w)

theorem longModulusMass_nonneg (N : ℕ) (cut : ℕ → ℕ → Prop) (m : ℕ) :
    0 ≤ longModulusMass N cut m := by
  unfold longModulusMass
  exact sum_nonneg (fun uv _ => sum_nonneg (fun w _ => sum_nonneg (fun d _ =>
    mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
      (by unfold primeIndicator; split <;> norm_num))))

theorem coprime_long_eq_modulus_sum (N D : ℕ) (cut : ℕ → ℕ → Prop) :
    coprimeThirdDivisorBlock N cut (fun a d => D < a*d) =
      ∑ m ∈ Ioc D N, (ArithmeticFunction.moebius m : ℝ)*longModulusMass N cut m := by
  classical
  unfold coprimeThirdDivisorBlock longModulusMass
  simp only [mul_sum]
  rw [sum_comm (s := Ioc D N) (t := switchPairs N cut)]
  apply sum_congr rfl
  intro uv huv
  obtain ⟨hm,hlt,_,_⟩ := mem_filter.mp huv
  obtain ⟨hu,hv⟩ := mem_product.mp hm
  have hpu := (mem_filter.mp hu).2
  have hpv := (mem_filter.mp hv).2
  have huvCo := hpu.coprime_iff_not_dvd.mpr
    (fun h => hlt.ne ((Nat.prime_dvd_prime_iff_eq hpu hpv).mp h))
  let a := uv.1*uv.2
  have ha : 0 < a := Nat.mul_pos hpu.pos hpv.pos
  have hMu : ArithmeticFunction.moebius a = 1 := by
    rw [show a = uv.1*uv.2 from rfl, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime huvCo,
      ArithmeticFunction.moebius_apply_prime hpu, ArithmeticFunction.moebius_apply_prime hpv]
    norm_num
  rw [sum_comm (s := Ioc D N) (t := (rowIntegers N a).filter (fun w => a.Coprime w))]
  apply sum_congr rfl
  intro w hw
  obtain ⟨hr,hco⟩ := mem_filter.mp hw
  have hi := (Nat.le_div_iff_mul_le (by positivity : 0 < 3*a)).mp (mem_Icc.mp hr).2
  rw [show w*(3*a) = 3*(a*w) by ring] at hi
  simp only [sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm (s := Ioc D N) (t := w.divisors)]
  apply sum_congr rfl
  intro d hd
  have had := Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hd).1 hco
  have he : ArithmeticFunction.moebius (a*d) = ArithmeticFunction.moebius d := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime had,hMu,one_mul]
  have hbound : a*d ≤ N := (Nat.mul_le_mul_left a (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1)).trans (by omega)
  by_cases hD : D < a*d
  · rw [sum_eq_single (a*d)]
    · simp only [show uv.1*uv.2 = a from rfl, hD, ite_true, he, mangoldtDivisorWeight]
      ring
    · intro m _ hm
      simp [show uv.1*uv.2 = a from rfl, Ne.symm hm]
    · exact fun h => (h (mem_Ioc.mpr ⟨hD,hbound⟩)).elim
  · rw [sum_eq_zero]
    · simp [show uv.1*uv.2 = a from rfl,hD]
    · intro m hm
      have hn : a*d ≠ m := fun he => hD (he ▸ (mem_Ioc.mp hm).1)
      simp [show uv.1*uv.2 = a from rfl,hn]

theorem long_block_modulus_error_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (cut : ℕ → ℕ → Prop),
      (∀ u a, cut u a → N < u^5 ∧ a ≤ N) →
      |divisorPrimeBlock N cut (fun a d => D < a*d) -
        ∑ m ∈ Ioc D N, (ArithmeticFunction.moebius m : ℝ)*longModulusMass N cut m| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  filter_upwards [coprimeThird_error_eventually_le ε hε] with N h D cut hcut
  rw [← coprime_long_eq_modulus_sum]
  exact h cut _ hcut

#print axioms longModulusMass_nonneg
#print axioms coprime_long_eq_modulus_sum
#print axioms long_block_modulus_error_eventually_le

private theorem replace_long_sum {x L M b : ℝ} (h : |x-L| ≤ b/2) (h' : |L-M| ≤ b/2) :
    |x-M| ≤ b := by
  rw [show x-M = (x-L)+(L-M) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h h').trans_eq (by ring))

theorem blue_count_main_modulus_error (ε : ℝ) (hε : 0 < ε)
    (hPrefix : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      |moebiusPrefix m| ≤ C*(m : ℝ)/(Real.log (m : ℝ))^j) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
      |(∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N) C₂ -
        ∑ m ∈ Ioc (shortSwitchLevel N) N,
          (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (blueCut N) m| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  filter_upwards [blue_count_minus_main_minus_long (ε/2) (half_pos hε) hPrefix,
    long_block_modulus_error_eventually_le (ε/2) (half_pos hε),eventually_ge_atTop (32 : ℕ)]
    with N hblue hmod hN hEven
  have hb := hmod (shortSwitchLevel N) (blueCut N) (fun u a hc =>
    ⟨hc.1,(Nat.le_self_pow (by decide : 2 ≠ 0) a).trans (blueCut_square (by omega) hc)⟩)
  dsimp only
  apply replace_long_sum (L := divisorPrimeBlock N (blueCut N) (fun a d => shortSwitchLevel N < a*d))
  · exact (hblue hEven).trans_eq (by ring)
  · exact hb.trans_eq (by ring)

theorem red_count_short_model_modulus_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |(∑ t ∈ switchBox N (redCut N), primeIndicator (reflected N t)) -
        shortPrimeModel N (shortSwitchLevel N) (redCut N) -
        ∑ m ∈ Ioc (shortSwitchLevel N) N,
          (ArithmeticFunction.moebius m : ℝ)*longModulusMass N (redCut N) m| ≤
        ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  filter_upwards [switchCount_model_plus_long_eventually_le (ε/2) (half_pos hε),
    long_block_modulus_error_eventually_le (ε/2) (half_pos hε),eventually_ge_atTop (32 : ℕ)]
    with N hred hmod hN
  have hc (u a : ℕ) (h : redCut N u a) : N < u^5 ∧ a^2 ≤ N :=
    ⟨rough_red_cutoff (by omega) h.1,h.2.2.2⟩
  have hb := hmod (shortSwitchLevel N) (redCut N) (fun u a h =>
    ⟨(hc u a h).1,(Nat.le_self_pow (by decide : 2 ≠ 0) a).trans (hc u a h).2⟩)
  let D := shortSwitchLevel N
  have hD : (D : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) := Nat.floor_le (by positivity)
  have h := hred D (redCut N) hD hc
  apply replace_long_sum (L := divisorPrimeBlock N (redCut N) (fun a d => D < a*d))
  · rw [sub_sub]
    exact h.trans_eq (by ring)
  · exact hb.trans_eq (by ring)

#print axioms blue_count_main_modulus_error
#print axioms red_count_short_model_modulus_error

end RoughFifthSwitch
