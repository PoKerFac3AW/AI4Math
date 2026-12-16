import Mathlib

open Finset ArithmeticFunction

-- Prime-power fibers follow the method in PrimitiveInducedDiscrepancy.lean,
-- with the exponent counted over the full prefix instead of a central window.
private theorem sum_bad_mangoldt (d t : ℕ) (hd : 0 < d) :
    (∑ r ∈ (Ioc 0 t).filter (fun r => ¬r.Coprime d), vonMangoldt r) ≤
      (Nat.log 2 (t+1) : ℝ) * Real.log d := by
  classical
  let K := (Ioc 0 t).filter (fun r => ¬r.Coprime d)
  let T := K.filter IsPrimePow
  let L := Nat.log 2 (t+1)
  have repr (r : ℕ) (hr : r ∈ T) :
      r.minFac ∈ d.primeFactors ∧ ∃ a ∈ Icc 1 L, r.minFac^a = r := by
    obtain ⟨hrK,hpow⟩ := mem_filter.mp hr
    obtain ⟨hrI,hbad⟩ := mem_filter.mp hrK
    obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff r).mp hpow
    rw [Nat.pow_minFac ha.ne',hp.minFac_eq]
    have hpd : p ∣ d := by
      by_contra h
      exact hbad ((hp.coprime_iff_not_dvd.mpr h).pow_left a)
    have hL : a ≤ L := Nat.le_log_of_pow_le Nat.one_lt_two
      ((Nat.pow_le_pow_left hp.two_le a).trans ((mem_Ioc.mp hrI).2.trans (Nat.le_succ _)))
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩,a,mem_Icc.mpr ⟨ha,hL⟩,rfl⟩
  have fiber (p : ℕ) (hp : p ∈ d.primeFactors) :
      (∑ r ∈ T.filter (fun r => r.minFac=p), vonMangoldt r) ≤ (L:ℝ)*Real.log p := by
    have hsub : T.filter (fun r => r.minFac=p) ⊆ (Icc 1 L).image (fun a => p^a) := by
      intro r hr
      obtain ⟨hT,he⟩ := mem_filter.mp hr
      simpa only [← he,mem_image] using (repr r hT).2
    have hc : (T.filter (fun r => r.minFac=p)).card ≤ L :=
      (card_le_card hsub).trans (card_image_le.trans (by simp [Nat.card_Icc]))
    calc
      _ = ∑ _r ∈ T.filter (fun r => r.minFac=p), Real.log (p:ℝ) := by
        apply sum_congr rfl
        intro r hr
        obtain ⟨hT,he⟩ := mem_filter.mp hr
        rw [vonMangoldt_apply,ite_eq_left (mem_filter.mp hT).2,he]
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_natCast_nonneg _)
  have hlog : (∑ p ∈ d.primeFactors, Real.log (p:ℝ)) ≤ Real.log (d:ℝ) := by
    rw [← Real.log_prod (s := d.primeFactors) (f := fun p : ℕ => (p:ℝ))
      (fun p hp => (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero : (p:ℝ) ≠ 0))]
    rw [← Nat.cast_prod]
    apply Real.log_le_log
    · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    · exact_mod_cast Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  change (∑ r ∈ K, vonMangoldt r) ≤ _
  calc
    _ = ∑ r ∈ T, vonMangoldt r := by
      symm
      exact sum_subset (filter_subset _ _) (fun r hr hout =>
        vonMangoldt_eq_zero_iff.mpr (fun h => hout (mem_filter.mpr ⟨hr,h⟩)))
    _ = ∑ p ∈ d.primeFactors, ∑ r ∈ T.filter (fun r => r.minFac=p), vonMangoldt r :=
      (sum_fiberwise_of_maps_to (fun r hr => (repr r hr).1) _).symm
    _ ≤ ∑ p ∈ d.primeFactors, (L:ℝ)*Real.log p := sum_le_sum fiber
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

private theorem changeLevel_at_zero {m : ℕ} (hm : m=0) (h : m ∣ 0)
    (χ : DirichletCharacter ℂ m) (r : ℕ) :
    DirichletCharacter.changeLevel h χ (r : ZMod 0) = χ (r : ZMod m) := by
  subst m
  rw [DirichletCharacter.changeLevel_self]

theorem meshConductorCorrection :
    ∀ (d t : ℕ) (χ : DirichletCharacter ℂ d),
      ‖∑ r ∈ Finset.Ioc 0 t, (χ (r : ZMod d) - χ.primitiveCharacter (r : ZMod χ.conductor)) *
        ((ArithmeticFunction.vonMangoldt r : ℝ) : ℂ)‖ ≤
      4 * (Real.sqrt ((t : ℝ) + 1) * (Real.log ((d : ℝ) * ((t : ℝ) + 2) + 2)) ^ 2) := by
  classical
  intro d t χ
  by_cases hd : d = 0
  · subst d
    have hzero : χ.conductor = 0 :=
      DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mpr rfl
    have he (r : ℕ) : χ (r : ZMod 0) = χ.primitiveCharacter (r : ZMod χ.conductor) := by
      rw [← changeLevel_at_zero hzero χ.conductor_dvd_level χ.primitiveCharacter r,
        DirichletCharacter.changeLevel_primitiveCharacter]
    simp only [he,sub_self,zero_mul,sum_const_zero,norm_zero]
    positivity
  let _ : NeZero d := ⟨hd⟩
  have est (r : ℕ) : ‖(χ (r : ZMod d) - χ.primitiveCharacter (r : ZMod χ.conductor)) *
      (vonMangoldt r : ℂ)‖ ≤ if ¬ r.Coprime d then vonMangoldt r else 0 := by
    by_cases hc : r.Coprime d
    · have he : χ.primitiveCharacter (r : ZMod χ.conductor) = χ (r : ZMod d) := by
        simpa using χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)
      simp [he,hc]
    · have he : χ (r : ZMod d) = 0 := by
        simpa using (χ.apply_eq_zero_iff (r:ℤ)).mpr (fun h => hc (Nat.isCoprime_iff_coprime.mp h))
      rw [ite_eq_left hc,he,zero_sub,norm_mul,norm_neg,Complex.norm_real,
        Real.norm_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one _)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun r _ => est r)).trans
  rw [← sum_filter]
  apply (sum_bad_mangoldt d t (Nat.pos_of_ne_zero hd)).trans
  let B := Real.log ((d:ℝ)*((t:ℝ)+2)+2)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have ht : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  have hBd : Real.log (d:ℝ) ≤ B := Real.log_le_log (zero_lt_one.trans_le hd1) (by
    nlinarith only [ht,hd1,mul_nonneg (sub_nonneg.mpr hd1) ht])
  have hBt : Real.log ((t+1:ℕ):ℝ) ≤ B := Real.log_le_log (by positivity) (by
    push_cast; nlinarith only [ht,hd1,mul_nonneg (sub_nonneg.mpr hd1) ht])
  have hB : 0 ≤ B := (Real.log_natCast_nonneg d).trans hBd
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<(2:ℕ)^Nat.log 2 (t+1))
    (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero t) :
      ((2:ℕ)^Nat.log 2 (t+1) : ℝ) ≤ ((t+1:ℕ):ℝ))
  have htwo : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    linarith only [h]
  have hk : (Nat.log 2 (t+1):ℝ) ≤ 2*B := by
    push_cast at hlog
    rw [Real.log_pow] at hlog
    push_cast at hBt
    have h := (mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (Nat.log 2 (t+1)))).trans
      (hlog.trans hBt)
    linarith only [h]
  have hs : 1 ≤ Real.sqrt ((t:ℝ)+1) := calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith only [ht])
  change _ ≤ 4 * (Real.sqrt ((t:ℝ)+1) * B^2)
  have hprod := mul_le_mul hk hBd (Real.log_natCast_nonneg d) (by positivity : 0 ≤ 2*B)
  nlinarith only [hprod,mul_le_mul_of_nonneg_right hs (sq_nonneg B),sq_nonneg B]

#print axioms meshConductorCorrection
