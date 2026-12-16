import RoughFifthBluePairedMoments

open Finset Filter

namespace RoughFifthSwitch

private noncomputable abbrev colD (N a p : ℕ) :=
  (Icc 1 (reverseLevel N)).filter (fun d => ¬p ∣ d ∧ (a*N).Coprime (p*d))
private abbrev window (N a : ℕ) := Ioc (N/(3*a)) ((2*N-1)/(3*a))

noncomputable def pairedPrimeActual (N a p : ℕ) : ℝ :=
  ∑ d ∈ colD N a p, (ArithmeticFunction.moebius d:ℝ) *
    ∑ w ∈ window N a, pairedColumnKernel N a p d w *
      (if p*d ∣ N-a*w then primeLogWeight w else 0)

private theorem paired_actual_model_eq (N a p : ℕ) :
    pairedPrimeActual N a p - ∑ w ∈ window N a, pairedPrimeModel N a p w =
      ∑ d ∈ colD N a p, (ArithmeticFunction.moebius d:ℝ)*pairedColumnDiscrepancy N a p d := by
  unfold pairedPrimeActual pairedPrimeModel pairedColumnDiscrepancy
  rw [sum_comm (s:=window N a) (t:=colD N a p),← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  ring

/-- The actual signed short-column contribution cancels in total even if
every pair (a,p) is assigned an independently chosen sign. -/
theorem blue_joint_paired_actual_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Y : ℕ, (Y:ℝ) ≤ (N:ℝ)^(1/100:ℝ) →
      (∑ uv ∈ switchPairs N (blueCut N), ∑ p ∈ Nat.primesLE Y,
        |pairedPrimeActual N (uv.1*uv.2) p|) ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  filter_upwards [blue_joint_weighted_prime_columns (ε/2) (half_pos hε),
    blue_joint_paired_models_negligible (ε/2) (half_pos hε)] with N hE hM hEven Y hY
  have hpoint (a p : ℕ) :
      |pairedPrimeActual N a p| ≤ (∑ w ∈ window N a, |pairedPrimeModel N a p w|) +
        ∑ d ∈ colD N a p, |pairedColumnDiscrepancy N a p d| := by
    have h := paired_actual_model_eq N a p
    rw [show pairedPrimeActual N a p = _ from eq_add_of_sub_eq' h]
    apply (abs_add_le ..).trans (add_le_add (abs_sum_le_sum_abs ..) ((abs_sum_le_sum_abs ..).trans ?_))
    apply sum_le_sum
    intro d _
    rw [abs_mul]
    have hμ : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
    exact (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans_eq (one_mul _)
  refine (sum_le_sum (fun uv _ => sum_le_sum (fun p _ => hpoint (uv.1*uv.2) p))).trans ?_
  simp_rw [sum_add_distrib]
  exact (add_le_add (hM hEven Y hY) (hE Y hY)).trans_eq (by ring)

/-- A whole prime row, conditioned on p dividing the reflected integer.
This identity connects the analytic column estimate to the actual long tail. -/
theorem blue_paired_actual_reflected_rows :
    ∀ᶠ N : ℕ in atTop, ∀ uv ∈ switchPairs N (blueCut N), ∀ p : ℕ, p.Prime → p ≤ reverseLevel N →
      let a := uv.1*uv.2
      (∑ w ∈ (rowPrimes N a).filter (fun w => p ∣ N-a*w),
        (normalizedMangoldt (N-a*w) - reverseTailRow (N-a*w) (reverseLevel N))) =
        pairedPrimeActual N a p := by
  classical
  filter_upwards [blue_reverse_quarter_support,eventually_ge_atTop (81:ℕ)] with N hSup hN uv huv p hp hpD
  let a := uv.1*uv.2
  let D := reverseLevel N
  let μ := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
  have ha : 0 < a := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
  have hD : (D:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hr : rowPrimes N a = (window N a).filter Nat.Prime := by
    ext w; simp only [rowPrimes,window,mem_filter,mem_Icc,mem_Ioc,Nat.succ_le_iff]
  have hrow (w : ℕ) (hw : w ∈ rowPrimes N a) :
      (if p ∣ N-a*w then normalizedMangoldt (N-a*w)-reverseTailRow (N-a*w) D else 0) =
        ∑ d ∈ colD N a p, μ d * (pairedColumnKernel N a p d w *
          (if p*d ∣ N-a*w then primeLogWeight w else 0)) := by
    let n := N-a*w
    obtain ⟨hwP,_,hhi⟩ := (mem_rowPrimes ha).mp hw
    rw [Nat.mul_assoc] at hhi
    have hn : 1 < n := by dsimp [n]; omega
    have hlnw : Real.log (w:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hwP.one_lt)).ne'
    by_cases hpn : p ∣ n
    · have heq := fixed_prime_tail_interval (D:=D) hn hp hpD hpn
      rw [ite_eq_left hpn]
      change normalizedMangoldt n - (∑ d ∈ n.divisors.filter (D < ·), mangoldtDivisorWeight n d) = _
      rw [heq,sub_sub_cancel]
      have hset : (Icc 1 D).filter (fun d => d ∣ n ∧ ¬p ∣ d) = (colD N a p).filter (fun d => p*d ∣ n) := by
        ext d
        simp only [colD,mem_filter]
        constructor
        · rintro ⟨hd,hdn,hnd⟩
          have hdD := (mem_Icc.mp hd).2
          have hcp := hSup uv huv w hw p hp.pos ((by exact_mod_cast hpD : (p:ℝ) ≤ D).trans hD) hpn
          have hcd := hSup uv huv w hw d (mem_Icc.mp hd).1 ((by exact_mod_cast hdD : (d:ℝ) ≤ D).trans hD) hdn
          exact ⟨⟨hd,hnd,Nat.coprime_mul_iff_right.mpr ⟨hcp,hcd⟩⟩,
            (hp.coprime_iff_not_dvd.mpr hnd).mul_dvd_of_dvd_of_dvd hpn hdn⟩
        · rintro ⟨⟨hd,hnd,_⟩,hm⟩
          exact ⟨hd,(dvd_mul_left d p).trans hm,hnd⟩
      rw [hset,sum_filter]
      apply sum_congr rfl
      intro d hd
      by_cases hpd : p*d ∣ n
      · have hdn := (dvd_mul_left d p).trans hpd
        have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
        have hdn0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
        have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (show n ≠ 0 by omega)
        have hln : Real.log (n:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
        simp only [ite_eq_left hpd,ite_eq_left (show p*d ∣ N-a*w from hpd),
          primeLogWeight,ite_eq_left hwP,pairedColumnKernel,reverseKernel]
        change (μ d*(if p*d ≤ D then Real.log (p:ℝ) else Real.log ((n/d:ℕ):ℝ)))/Real.log (n:ℝ) =
          μ d*((if p*d ≤ D then Real.log (p:ℝ)/(Real.log (n:ℝ)*Real.log (w:ℝ))
            else (1-Real.log (d:ℝ)/Real.log (n:ℝ))/Real.log (w:ℝ))*Real.log (w:ℝ))
        by_cases hcut : p*d ≤ D
        · simp only [ite_eq_left hcut]; field_simp
        · simp only [ite_eq_right hcut,Nat.cast_div hdn hdn0,Real.log_div hn0 hdn0]; field_simp
      · simp [hpd,show ¬ p*d ∣ N-a*w from hpd]
    · rw [ite_eq_right hpn]
      symm
      apply sum_eq_zero
      intro d _
      simp [show ¬ p*d ∣ N-a*w from fun h => hpn ((dvd_mul_right p d).trans h)]
  dsimp only
  rw [sum_filter]
  change (∑ w ∈ rowPrimes N a, _) = _
  rw [sum_congr rfl hrow,hr,sum_filter]
  unfold pairedPrimeActual
  simp_rw [mul_sum]
  rw [sum_comm (s:=colD N a p) (t:=window N a)]
  apply sum_congr rfl
  intro w _
  by_cases h : w.Prime
  · rw [ite_eq_left h]
  · simp [h,primeLogWeight]

#print axioms blue_joint_paired_actual_negligible
#print axioms blue_paired_actual_reflected_rows

private theorem small_prime_power_sum {n Y : ℕ} (hY : Y < n) :
    (∑ p ∈ Nat.primesLE Y, if p ∣ n then normalizedMangoldt n else 0) ≤
      normalizedMangoldt n-primeIndicator n := by
  classical
  rw [← sum_filter]
  let S := (Nat.primesLE Y).filter (· ∣ n)
  by_cases hp : n.Prime
  · have hs : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨hm,hd⟩ := mem_filter.mp h
      obtain ⟨hpy,hp'⟩ := Nat.mem_primesLE.mp hm
      exact (hpy.trans_lt hY).ne ((Nat.prime_dvd_prime_iff_eq hp' hp).mp hd)
    change (∑ _ ∈ S, _) ≤ _
    simpa only [hs,sum_empty] using (show (0:ℝ) ≤ _ from (normalized_error n).1)
  · simp only [primeIndicator,ite_eq_right hp,sub_zero]
    by_cases hpow : IsPrimePow n
    · obtain ⟨q,k,hq,_,he⟩ := (isPrimePow_nat_iff _).mp hpow
      have hs : S ⊆ {q} := by
        intro p hm
        obtain ⟨hm,hd⟩ := mem_filter.mp hm
        have hp' := Nat.prime_of_mem_primesLE hm
        exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp' hq).mp (hp'.dvd_of_dvd_pow (he ▸ hd)))
      have hpos : 0 ≤ normalizedMangoldt n := by
        simpa only [primeIndicator,ite_eq_right hp,sub_zero] using (normalized_error n).1
      exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hpos)).trans_eq (sum_singleton ..)
    · simp only [normalizedMangoldt,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow,zero_div,sum_const_zero,
        le_refl]

/-- For the actual long reflected tail, every whole p-divisibility progression
has negligible signed mass, jointly in the small prime and in the prime pair.
A reflected prime power is charged to at most one base prime. -/
theorem blue_joint_small_prime_long_tails (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Y : ℕ, (Y:ℝ) ≤ (N:ℝ)^(1/100:ℝ) →
      (∑ uv ∈ switchPairs N (blueCut N), ∑ p ∈ Nat.primesLE Y,
        let a := uv.1*uv.2
        |∑ w ∈ (rowPrimes N a).filter (fun w => p ∣ N-a*w),
          reverseTailRow (N-a*w) (reverseLevel N)|) ≤ ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  classical
  filter_upwards [blue_joint_paired_actual_negligible (ε/2) (half_pos hε),
    blue_paired_actual_reflected_rows,weightedBox_budget_eventually_le (ε/2) (half_pos hε),
    eventually_ge_atTop (81:ℕ)] with N hA hEq hBud hN hEven Y hY
  let P := switchPairs N (blueCut N)
  let Z := fun a p : ℕ => ∑ w ∈ (rowPrimes N a).filter (fun w => p ∣ N-a*w), normalizedMangoldt (N-a*w)
  let E := fun n => normalizedMangoldt n-primeIndicator n
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hND : Y ≤ reverseLevel N := Nat.le_floor (hY.trans
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/100:ℝ) ≤ 1/4)))
  have hY2 : Y^2 ≤ N := by
    have hy := hY.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/100:ℝ) ≤ 1/2))
    have h := pow_le_pow_left₀ (Nat.cast_nonneg Y) hy 2
    rw [← Real.rpow_natCast ((N:ℝ)^(1/2:ℝ)) 2,← Real.rpow_mul (Nat.cast_nonneg _)] at h
    norm_num at h
    exact_mod_cast h
  have hz (uv) (huv : uv ∈ P) : (∑ p ∈ Nat.primesLE Y, Z (uv.1*uv.2) p) ≤
      ∑ w ∈ rowPrimes N (uv.1*uv.2), E (N-uv.1*uv.2*w) := by
    dsimp only [Z]
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro w hw
    apply small_prime_power_sum
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    have ha := Nat.mul_pos (mem_filter.mp hu).2.pos (mem_filter.mp hv).2.pos
    have hh := ((mem_rowPrimes ha).mp hw).2.2
    rw [Nat.mul_assoc] at hh
    have hcent : N ≤ 3*(N-uv.1*uv.2*w) := by omega
    by_contra! h
    have h3 : N ≤ 3*Y := hcent.trans (Nat.mul_le_mul_left 3 h)
    have hy4 : 4 ≤ Y := by omega
    have h4 := Nat.mul_le_mul_right Y hy4
    nlinarith
  have hsmall : ((N.sqrt*Nat.log 2 N : ℕ):ℝ) ≤ (ε/2)*((N:ℝ)/(Real.log (N:ℝ))^2) := by
    rw [← mul_div_assoc]
    apply le_trans _ hBud
    exact_mod_cast Nat.mul_le_mul_left N.sqrt
      (Nat.le_add_right (Nat.log 2 N) ((thirdFactorBound N).sqrt*Nat.log 2 (thirdFactorBound N)))
  have hzall : (∑ uv ∈ P, ∑ p ∈ Nat.primesLE Y, Z (uv.1*uv.2) p) ≤
      (ε/2)*((N:ℝ)/(Real.log (N:ℝ))^2) := by
    refine (sum_le_sum hz).trans ?_
    have box := blue_sum_eq_rows N (by omega) (fun t => E (reflected N t))
    exact le_trans (le_of_eq box.symm) ((reflected_mangoldt_error N (blueCut N)).2.trans hsmall)
  have hrow (uv) (huv : uv ∈ P) (p) (hp : p ∈ Nat.primesLE Y) :
      |∑ w ∈ (rowPrimes N (uv.1*uv.2)).filter (fun w => p ∣ N-uv.1*uv.2*w),
        reverseTailRow (N-uv.1*uv.2*w) (reverseLevel N)| ≤ Z (uv.1*uv.2) p + |pairedPrimeActual N (uv.1*uv.2) p| := by
    obtain ⟨hpy,hprime⟩ := Nat.mem_primesLE.mp hp
    have he := hEq uv huv p hprime (hpy.trans hND)
    dsimp only at he
    rw [sum_sub_distrib] at he
    have hpos : 0 ≤ Z (uv.1*uv.2) p := sum_nonneg (fun w _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg _))
    change Z (uv.1*uv.2) p - _ = _ at he
    rw [show (∑ w ∈ (rowPrimes N (uv.1*uv.2)).filter (fun w => p ∣ N-uv.1*uv.2*w),
      reverseTailRow (N-uv.1*uv.2*w) (reverseLevel N)) = Z (uv.1*uv.2) p - pairedPrimeActual N (uv.1*uv.2) p from by linarith only [he]]
    exact (abs_sub ..).trans_eq (by rw [abs_of_nonneg hpos])
  refine (sum_le_sum (fun uv huv => sum_le_sum (hrow uv huv))).trans ?_
  simp_rw [sum_add_distrib]
  exact (add_le_add hzall (hA hEven Y hY)).trans_eq (by ring)

#print axioms blue_joint_small_prime_long_tails

end RoughFifthSwitch
