import RoughFifthBlueCrossingSieve
import RoughFifthBlueBalanceScale

open Filter Finset
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux

namespace RoughFifthSwitch

private def upperPrimeHalf (D : ℕ) := (Nat.primesLE D).filter (fun q => D < 2*q)
private def primeBand (D p : ℕ) := (Nat.primesLE D).filter (fun q => D < p*q)

private theorem half_log_recip (D : ℕ) :
    (∑ q ∈ upperPrimeHalf D, Real.log (q:ℝ)/q) ≤ 2*Real.log 4 := by
  by_cases hD : D = 0
  · simp [hD,upperPrimeHalf, Real.log_nonneg (by norm_num : (1:ℝ)≤4)]
  have hpos : 0 < (D:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
  have htheta : (∑ q ∈ upperPrimeHalf D, Real.log (q:ℝ)) ≤ Real.log 4*(D:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => Real.log_natCast_nonneg q)).trans
      ((Chebyshev.theta_eq_sum_primesLE_log D).symm.le.trans (Chebyshev.theta_le_log4_mul_x hpos.le))
  apply (le_of_mul_le_mul_right _ hpos)
  rw [sum_mul]
  calc
    _ ≤ ∑ q ∈ upperPrimeHalf D, 2*Real.log (q:ℝ) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hmem,hhi⟩ := mem_filter.mp hq
      have hq0 : (0:ℝ) < q := by exact_mod_cast (Nat.mem_primesLE.mp hmem).2.pos
      have hh : (D:ℝ) ≤ 2*(q:ℝ) := by exact_mod_cast hhi.le
      rw [div_mul_eq_mul_div,div_le_iff₀ hq0]
      linarith only [mul_le_mul_of_nonneg_left hh (Real.log_natCast_nonneg q)]
    _ = 2*∑ q ∈ upperPrimeHalf D, Real.log (q:ℝ) := (mul_sum ..).symm
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left htheta (by norm_num : (0:ℝ)≤2)]

private theorem band_log_recip (k D : ℕ) :
    (∑ q ∈ primeBand D (2^k), Real.log (q:ℝ)/q) ≤ (k:ℝ)*(2*Real.log 4) := by
  induction k generalizing D with
  | zero =>
    have h : primeBand D (2^0) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hq,hbig⟩ := mem_filter.mp hq
      simp only [pow_zero,one_mul,not_lt_of_ge (Nat.mem_primesLE.mp hq).1] at hbig
    rw [h]; simp
  | succ k ih =>
    let T := primeBand D (2^(k+1))
    let f := fun q : ℕ => Real.log (q:ℝ)/q
    have hn (q : ℕ) : 0 ≤ f q := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have hhi : T.filter (fun q => D < 2*q) ⊆ upperPrimeHalf D := by
      intro q h
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    have hlo : T.filter (fun q => ¬ D < 2*q) ⊆ primeBand (D/2) (2^k) := by
      intro q h
      obtain ⟨ht,hq⟩ := mem_filter.mp h
      obtain ⟨hm,hb⟩ := mem_filter.mp ht
      have hqD : q ≤ D/2 := by omega
      apply mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqD,(Nat.mem_primesLE.mp hm).2⟩,?_⟩
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
      simpa only [pow_succ, Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hb
    have hh := (sum_le_sum_of_subset_of_nonneg hhi (fun q _ _ => hn q)).trans (half_log_recip D)
    have hl := (sum_le_sum_of_subset_of_nonneg hlo (fun q _ _ => hn q)).trans (ih (D/2))
    have he := sum_filter_add_sum_filter_not T (fun q => D < 2*q) f
    change (∑ q ∈ T, f q) ≤ ((k+1:ℕ):ℝ)*(2*Real.log 4)
    rw [← he,Nat.cast_add,Nat.cast_one]
    linarith only [hh,hl]

/-- Uniform in p. Crossing forces q into (D/p,D], with at most log₂(p)+1
dyadic bins. The logarithm in the numerator is subsequently summed over p. -/
theorem crossing_q_reciprocal {D p : ℕ} (hD : 1 < D) (hp : p.Prime) (hsmall : p^2 ≤ D) :
    (∑ q ∈ primeBand D p, 1/(q:ℝ)) ≤ 16*Real.log (p:ℝ)/Real.log (D:ℝ) := by
  let k := Nat.log 2 p
  let L := Real.log (D:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hD)
  have hk : 2^k ≤ p := Nat.pow_log_le_self _ hp.ne_zero
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : (k:ℝ)*Real.log 2 ≤ Real.log (p:ℝ) := by
    have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^k) (show (2:ℝ)^k ≤ p by exact_mod_cast hk)
    simpa only [Real.log_pow] using hh
  have hlog2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ p by exact_mod_cast hp.two_le)
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have hsub : primeBand D p ⊆ primeBand D (2^(k+1)) := by
    intro q h
    obtain ⟨hq,hh⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hq,hh.trans_le (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide) p).le)⟩
  have hband := (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ =>
    div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q))).trans (band_log_recip (k+1) D)
  rw [h4,Nat.cast_add,Nat.cast_one] at hband
  apply (le_div_iff₀ hL).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ q ∈ primeBand D p, 2*(Real.log (q:ℝ)/q) := by
      apply sum_le_sum
      intro q h
      obtain ⟨hq,hcross⟩ := mem_filter.mp h
      have hpq : p ≤ q := by
        by_contra! hh
        exact hcross.not_ge ((Nat.mul_le_mul_left p hh.le).trans (by simpa [pow_two] using hsmall))
      have hqq := hcross.trans_le (Nat.mul_le_mul_right q hpq)
      have hd := Real.log_le_log (by exact_mod_cast (Nat.zero_lt_one.trans hD) : (0:ℝ)<D)
        (show (D:ℝ) ≤ (q:ℝ)^2 by exact_mod_cast (show D ≤ q^2 by simpa only [pow_two] using hqq.le))
      rw [Real.log_pow] at hd
      change 1/(q:ℝ)*L ≤ _
      rw [← mul_div_assoc,div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right (by simpa [L] using hd) (Nat.cast_nonneg q)
    _ = 2*∑ q ∈ primeBand D p, Real.log (q:ℝ)/q := (mul_sum ..).symm
    _ ≤ _ := by linarith only [hlog,hlog2,hband]

private def originalPrimes (N : ℕ) := (Nat.primesLE N).filter (fun u => N < u^5)

private theorem original_recip (N : ℕ) (hN : 1 < N) :
    (∑ u ∈ originalPrimes N, 1/(u:ℝ)) ≤ 10 := by
  let L := Real.log (N:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  apply le_of_mul_le_mul_right _ hL
  rw [sum_mul]
  have hw := (sum_le_sum_of_subset_of_nonneg (show originalPrimes N ⊆ Nat.primesLE N from filter_subset _ _)
    (fun u _ _ => div_nonneg (Real.log_natCast_nonneg u) (Nat.cast_nonneg u))).trans
    (CentralSelberg.weighted_harmonic N hN.le)
  change ∑ u ∈ originalPrimes N, Real.log (u:ℝ)/u ≤ 2*L at hw
  calc
    _ ≤ ∑ u ∈ originalPrimes N, 5*(Real.log (u:ℝ)/u) := by
      apply sum_le_sum
      intro u hu
      have h := Real.log_le_log (by exact_mod_cast (Nat.zero_lt_one.trans hN) : (0:ℝ)<N)
        (show (N:ℝ) ≤ (u:ℝ)^5 by exact_mod_cast (mem_filter.mp hu).2.le)
      rw [Real.log_pow] at h
      rw [← mul_div_assoc,div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right (by simpa [L] using h) (Nat.cast_nonneg u)
    _ = 5*∑ u ∈ originalPrimes N, Real.log (u:ℝ)/u := (mul_sum ..).symm
    _ ≤ _ := by linarith only [hw]

private def aProducts (N : ℕ) := (((originalPrimes N).product (originalPrimes N)).image
  (fun x => x.1*x.2))

private def bProducts (D Y : ℕ) := ((Nat.primesLE Y).sigma (primeBand D)).image
  (fun x => x.1*x.2)

private theorem a_reciprocal (N : ℕ) (hN : 1 < N) :
    (∑ a ∈ aProducts N, 1/(a:ℝ)) ≤ 100 := by
  let U := originalPrimes N
  have h := sum_image_le_of_nonneg (s:=U.product U) (g:=fun x => x.1*x.2)
    (f:=fun a : ℕ => 1/(a:ℝ)) (fun _ _ => by positivity)
  have hU := original_recip N hN
  have he : (∑ x ∈ U ×ˢ U, 1/((x.1*x.2:ℕ):ℝ)) = (∑ u ∈ U, 1/(u:ℝ))^2 := by
    rw [pow_two,sum_mul_sum,sum_product]
    simp only [Nat.cast_mul,one_div,mul_inv_rev,mul_comm]
  refine h.trans ?_
  rw [show (∑ x ∈ U.product U, (fun a : ℕ => 1/(a:ℝ)) (x.1*x.2)) = _ from he]
  exact (pow_le_pow_left₀ (sum_nonneg (fun u _ => by positivity)) hU 2).trans_eq (by norm_num)

private theorem b_reciprocal (D Y : ℕ) (hD : 1 < D) (hY : 1 ≤ Y) (hsmall : Y^2 ≤ D) :
    (∑ b ∈ bProducts D Y, 1/(b:ℝ)) ≤ 32*Real.log (Y:ℝ)/Real.log (D:ℝ) := by
  have h := sum_image_le_of_nonneg (s:=(Nat.primesLE Y).sigma (primeBand D))
    (g:=fun x => x.1*x.2) (f:=fun b : ℕ => 1/(b:ℝ)) (fun _ _ => by positivity)
  refine h.trans ?_
  rw [sum_sigma]
  calc
    _ = ∑ p ∈ Nat.primesLE Y, (1/(p:ℝ))*∑ q ∈ primeBand D p, 1/(q:ℝ) := by
      simp only [mul_sum, Nat.cast_mul,one_div,mul_inv_rev,mul_comm]
    _ ≤ ∑ p ∈ Nat.primesLE Y, (1/(p:ℝ))*(16*Real.log (p:ℝ)/Real.log (D:ℝ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpy,hprime⟩ := Nat.mem_primesLE.mp hp
      exact mul_le_mul_of_nonneg_left (crossing_q_reciprocal hD hprime ((Nat.pow_le_pow_left hpy 2).trans hsmall))
        (by positivity)
    _ = (16/Real.log (D:ℝ))*∑ p ∈ Nat.primesLE Y, Real.log (p:ℝ)/p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ (16/Real.log (D:ℝ))*(2*Real.log (Y:ℝ)) :=
      mul_le_mul_of_nonneg_left (CentralSelberg.weighted_harmonic Y hY)
        (div_nonneg (by norm_num) (Real.log_natCast_nonneg _))
    _ = _ := by ring

private theorem product_reciprocal (A B : Finset ℕ) :
    (∑ i ∈ A.product B, 1/((i.1:ℝ)*(i.2:ℝ))) =
      (∑ a ∈ A,1/(a:ℝ))*(∑ b ∈ B,1/(b:ℝ)) := by
  change (∑ i ∈ A ×ˢ B, _) = _
  rw [sum_mul_sum,sum_product]
  simp only [one_div,mul_inv_rev,mul_comm]

#print axioms crossing_q_reciprocal


private theorem ordered_of_box {N : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N)) :
    OrderedPrimes t := by
  classical
  obtain ⟨h,huv,hvw,_⟩ := mem_filter.mp ht
  obtain ⟨hu,hvw'⟩ := mem_product.mp h
  obtain ⟨hv,hw⟩ := mem_product.mp hvw'
  exact ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,(mem_filter.mp hw).2,huv,hvw⟩

private theorem original_product_mem {N : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N)) :
    t.1*t.2.1 ∈ aProducts N := by
  classical
  obtain ⟨h,huv,_,hcut,_⟩ := mem_filter.mp ht
  obtain ⟨hu,hvw'⟩ := mem_product.mp h
  obtain ⟨hv,_⟩ := mem_product.mp hvw'
  have primeMem {p : ℕ} (hp : p ∈ (Icc 2 N).filter Nat.Prime) (h : N < p^5) :
      p ∈ originalPrimes N :=
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_Icc.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩,h⟩
  exact mem_image.mpr ⟨(t.1,t.2.1),mem_product.mpr ⟨primeMem hu hcut.1,
    primeMem hv (hcut.1.trans_le (Nat.pow_le_pow_left huv.le 5))⟩,rfl⟩

/-- Filter the original rows directly. Each witness is an ordered prime
factorization of the actual reflected integer, checked at the official D. -/
noncomputable def selectedCrossingRows (N : ℕ) (S : Finset Triple) (keep : Triple → Prop) :
    Finset Triple := by
  classical
  exact S.filter (fun t => ∃ x ∈ crossingRepresentations N {t}, keep x)

private theorem crossing_row_unit {N : ℕ} {t x : Triple} (hx : x ∈ crossingRepresentations N {t}) :
    0 ≤ reverseTailRow (reflected N t) (reverseLevel N) ∧
      reverseTailRow (reflected N t) (reverseLevel N) ≤ 1 := by
  classical
  obtain ⟨hm,hpq,hDr,hcross,himg⟩ := mem_filter.mp hx
  obtain ⟨hp,hqr⟩ := mem_product.mp hm
  obtain ⟨hq,hr⟩ := mem_product.mp hqr
  obtain ⟨hpD,hpP⟩ := Nat.mem_primesLE.mp hp
  obtain ⟨hqD,hqP⟩ := Nat.mem_primesLE.mp hq
  have hrP := (Nat.mem_primesLE.mp hr).2
  have he : product x = reflected N t := by simpa using himg
  have hn : x.2.2 ≤ product x := Nat.le_mul_of_pos_left _ (Nat.mul_pos hpP.pos hqP.pos)
  have hl := Real.log_pos (by exact_mod_cast hrP.one_lt.trans_le hn : (1:ℝ) < product x)
  rw [← he,show reverseTailRow (product x) (reverseLevel N) = _ from
    reverse_tail_crossing_triple hpP hqP hrP hpq.ne hpD hqD hDr hcross]
  exact ⟨div_nonneg (Real.log_natCast_nonneg _) hl.le,(div_le_one hl).mpr
    (Real.log_le_log (by exact_mod_cast hrP.pos) (by exact_mod_cast hn))⟩

theorem selectedCrossingRows_subset (N : ℕ) (S : Finset Triple) (keep : Triple → Prop) :
    selectedCrossingRows N S keep ⊆ S := by
  classical
  exact filter_subset _ _

private noncomputable def pairRows (N : ℕ) (S : Finset Triple) (i : ℕ × ℕ) : Finset Triple := by
  classical
  exact S.filter (fun t => t.1*t.2.1=i.1 ∧ ∃ x ∈ crossingRepresentations N {t},x.1*x.2.1=i.2)

/-- Transfer any cover by reflected multiplier pairs to the original signed sum. -/
theorem selected_crossing_sum_bounds {N : ℕ} {S : Finset Triple} (hS : S ⊆ switchBox N (blueCut N))
    (keep : Triple → Prop) (P : Finset (ℕ × ℕ))
    (hmap : ∀ t ∈ S, ∀ x ∈ crossingRepresentations N {t}, keep x →
      (t.1*t.2.1,x.1*x.2.1) ∈ P) :
    0 ≤ (∑ t ∈ selectedCrossingRows N S keep, reverseTailRow (reflected N t) (reverseLevel N)) ∧
      (∑ t ∈ selectedCrossingRows N S keep, reverseTailRow (reflected N t) (reverseLevel N)) ≤
        ∑ i ∈ P, ((crossingFiber N i.1 i.2).card:ℝ) := by
  classical
  let T := selectedCrossingRows N S keep
  have unit (t) (ht : t ∈ T) : 0 ≤ reverseTailRow (reflected N t) (reverseLevel N) ∧
      reverseTailRow (reflected N t) (reverseLevel N) ≤ 1 := by
    obtain ⟨_,x,hx,_⟩ := mem_filter.mp ht
    exact crossing_row_unit hx
  have hsub : T ⊆ P.biUnion (pairRows N S) := by
    intro t ht
    obtain ⟨ht,x,hx,hk⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨_,hmap t ht x hx hk,mem_filter.mpr ⟨ht,rfl,x,hx,rfl⟩⟩
  have hcard (i) : (pairRows N S i).card ≤ (crossingFiber N i.1 i.2).card := by
    apply card_le_card_of_injOn (fun t : Triple => t.2.2)
    · intro t ht
      obtain ⟨ht,ha,hb⟩ := mem_filter.mp ht
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨hS ht,ha,hb⟩,rfl⟩
    · intro t ht s hs he
      obtain ⟨ht,ha,_⟩ := mem_filter.mp ht
      obtain ⟨hs,hb,_⟩ := mem_filter.mp hs
      apply product_injOn (ordered_of_box (hS ht)) (ordered_of_box (hS hs))
      change t.2.2=s.2.2 at he
      simp only [product,ha,hb,he]
  refine ⟨sum_nonneg (fun t ht => (unit t ht).1),?_⟩
  calc
    _ ≤ ∑ _ ∈ T, (1:ℝ) := sum_le_sum (fun t ht => (unit t ht).2)
    _ = (T.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun i _ => hcard i)))

noncomputable def smallCrossingRows (N Y : ℕ) (S : Finset Triple) : Finset Triple :=
  selectedCrossingRows N S (fun x => x.1 ≤ Y)

private theorem small_row_bounds {N : ℕ} {S : Finset Triple} (hS : S ⊆ switchBox N (blueCut N)) (Y : ℕ) :
    let P := (aProducts N).product (bProducts (reverseLevel N) Y)
    0 ≤ (∑ t ∈ smallCrossingRows N Y S, reverseTailRow (reflected N t) (reverseLevel N)) ∧
      (∑ t ∈ smallCrossingRows N Y S, reverseTailRow (reflected N t) (reverseLevel N)) ≤
        ∑ i ∈ P, ((crossingFiber N i.1 i.2).card:ℝ) := by
  classical
  apply selected_crossing_sum_bounds hS
  intro t ht x hx hpY
  obtain ⟨hm,_,_,hcross,_⟩ := mem_filter.mp hx
  obtain ⟨hp,hqr⟩ := mem_product.mp hm
  obtain ⟨hq,_⟩ := mem_product.mp hqr
  exact mem_product.mpr ⟨original_product_mem (hS ht),
    mem_image.mpr ⟨⟨x.1,x.2.1⟩,mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨hpY,(Nat.mem_primesLE.mp hp).2⟩,
      mem_filter.mpr ⟨hq,hcross⟩⟩,rfl⟩⟩

private theorem tendsto_level : Tendsto reverseLevel atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))

/-- Uniform estimate for the original rows at all cutoffs Y up to √D. -/
theorem blue_small_crossing_sum_bound :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Y : ℕ, 1 ≤ Y → Y^2 ≤ reverseLevel N →
      ∀ S ⊆ switchBox N (blueCut N),
      (∑ t ∈ smallCrossingRows N Y S, reverseTailRow (reflected N t) (reverseLevel N)) ≤
        (75829248*3200*Real.log (Y:ℝ)/Real.log (reverseLevel N:ℝ))*blueSingularScale N := by
  classical
  filter_upwards [blue_crossing_sector_bound, eventually_ge_atTop (2:ℕ),
    tendsto_level.eventually_ge_atTop 2] with N hsector hN hD he Y hY hsmall S hS
  let D := reverseLevel N
  let P := (aProducts N).product (bProducts D Y)
  let F := ∑ t ∈ smallCrossingRows N Y S, reverseTailRow (reflected N t) D
  let L := Real.log (N:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN : (1:ℝ) < N)
  have hs := (small_row_bounds hS Y).2
  have hb := b_reciprocal D Y hD hY hsmall
  have ha := a_reciprocal N hN
  have hp : (∑ i ∈ P,1/((i.1:ℝ)*(i.2:ℝ))) ≤ 3200*Real.log (Y:ℝ)/Real.log (D:ℝ) := by
    rw [product_reciprocal]
    exact (mul_le_mul ha hb (sum_nonneg (fun _ _ => by positivity)) (by norm_num)).trans_eq (by ring)
  have hF := (mul_le_mul_of_nonneg_right hs (sq_nonneg L)).trans (hsector he P)
  have hsg : 0 ≤ singularFactor N := by
    apply prod_nonneg
    intro p hp'
    have hh : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp').2
    exact div_nonneg (by linarith) (by linarith)
  have hF' := hF.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  change F ≤ (75829248*3200*Real.log (Y:ℝ)/Real.log (D:ℝ))*(singularFactor N*(N:ℝ)/L^2)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  exact hF'.trans_eq (by ring)

#print axioms selected_crossing_sum_bounds
#print axioms blue_small_crossing_sum_bound


noncomputable def smallPrimeLimit (D : ℕ) := ⌊Real.exp (Real.sqrt (Real.log (D:ℝ)))⌋₊

private theorem small_limit_props (D : ℕ) (h : 4 ≤ Real.log (D:ℝ)) (hD : 0 < D) :
    1 ≤ smallPrimeLimit D ∧ (smallPrimeLimit D)^2 ≤ D ∧
    Real.log (smallPrimeLimit D:ℝ) ≤ Real.sqrt (Real.log (D:ℝ)) := by
  let L := Real.log (D:ℝ)
  let s := Real.sqrt L
  let Y := smallPrimeLimit D
  have hf : (Y:ℝ) ≤ Real.exp s := Nat.floor_le (Real.exp_pos _).le
  have hY : 1 ≤ Y := Nat.le_floor (show ((1:ℕ):ℝ) ≤ Real.exp s by
    simpa only [Nat.cast_one,Real.exp_zero] using Real.exp_le_exp.mpr (show 0 ≤ s from Real.sqrt_nonneg L))
  have hsq : s^2 = L := Real.sq_sqrt (by linarith only [h] : 0 ≤ Real.log (D:ℝ))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg L
  have hs2 : 2 ≤ s := by
    apply (Real.le_sqrt (by norm_num) (by linarith only [h] : 0 ≤ Real.log (D:ℝ))).mpr
    norm_num [L]; exact h
  have hlog : Real.log (Y:ℝ) ≤ s := (Real.log_le_iff_le_exp (by exact_mod_cast (Nat.zero_lt_one.trans_le hY))).mpr hf
  have h2 : 2*s ≤ L := by nlinarith only [hsq, mul_nonneg (sub_nonneg.mpr hs2) hs0]
  have hle : Real.log ((Y:ℝ)^2) ≤ Real.log (D:ℝ) := by
    rw [Real.log_pow]
    change 2*Real.log (Y:ℝ) ≤ L
    linarith only [hlog,h2]
  exact ⟨hY,by exact_mod_cast (Real.log_le_log_iff (by positivity : 0 < (Y:ℝ)^2)
    (by exact_mod_cast hD : (0:ℝ)<D)).mp hle,hlog⟩

private theorem log_level_tendsto :
    Tendsto (fun N : ℕ => Real.log (reverseLevel N:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp tendsto_level)

/-- The smallest reflected prime can grow up to exp(√log D). Its full
positive contribution is negligible on the official scale, uniformly
after any previous removals. -/
theorem blue_small_crossing_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ S ⊆ switchBox N (blueCut N),
      (∑ t ∈ smallCrossingRows N (smallPrimeLimit (reverseLevel N)) S,
        reverseTailRow (reflected N t) (reverseLevel N)) ≤ ε*((roughWindow N).card:ℝ) := by
  obtain ⟨c,_,hc,_,hscale⟩ := blue_window_comparable_to_singular_scale
  let K : ℝ := 75829248*3200
  let δ := ε*c
  have hδ : 0 < δ := mul_pos hε hc
  have hs := Real.tendsto_sqrt_atTop.comp log_level_tendsto
  filter_upwards [blue_small_crossing_sum_bound, hscale, log_level_tendsto.eventually_ge_atTop 4,
    tendsto_level.eventually_ge_atTop 2,hs.eventually_ge_atTop (K/δ)] with N hb hm hL hD hs he S hS
  let D := reverseLevel N
  let L := Real.log (D:ℝ)
  let s := Real.sqrt L
  let Y := smallPrimeLimit D
  have hD0 : 0 < D := by omega
  obtain ⟨hY,hY2,hYlog⟩ := small_limit_props D hL hD0
  change K/δ ≤ s at hs
  have hKs : K ≤ δ*s := by simpa only [mul_comm] using (div_le_iff₀ hδ).mp hs
  have hs2 : s^2=L := Real.sq_sqrt (Real.log_natCast_nonneg _)
  have hLp : 0 < L := by change 4 ≤ L at hL; linarith only [hL]
  have hratio : K*Real.log (Y:ℝ)/L ≤ δ := by
    apply (div_le_iff₀ hLp).mpr
    calc
      _ ≤ K*s := mul_le_mul_of_nonneg_left hYlog (by norm_num [K])
      _ ≤ (δ*s)*s := mul_le_mul_of_nonneg_right hKs (Real.sqrt_nonneg L)
      _ = δ*L := by rw [mul_assoc,← pow_two,hs2]
  have hsg : 0 ≤ blueSingularScale N := by
    unfold blueSingularScale
    have hloc : 0 ≤ singularFactor N := by
      apply prod_nonneg
      intro p hp
      have hp' : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    positivity
  exact (hb he Y hY hY2 S hS).trans ((mul_le_mul_of_nonneg_right hratio hsg).trans (by
    simpa only [δ,mul_assoc] using mul_le_mul_of_nonneg_left (hm he).1 hε.le))

/-- A cover for all original multiplier pairs with a small crossing prime.
Its total reciprocal mass, with any fixed sieve constant, is negligible. -/
theorem blue_small_multiplier_cover (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ P : Finset (ℕ × ℕ),
      (∀ t ∈ switchBox N (blueCut N), ∀ p q : ℕ, p.Prime → q.Prime →
        p ≤ smallPrimeLimit (reverseLevel N) → q ≤ reverseLevel N → reverseLevel N < p*q →
        (t.1*t.2.1,p*q) ∈ P) ∧
      K*(∑ i ∈ P,1/((i.1:ℝ)*(i.2:ℝ)))*blueSingularScale N ≤ ε*((roughWindow N).card:ℝ) := by
  classical
  obtain ⟨c,_,hc,_,hscale⟩ := blue_window_comparable_to_singular_scale
  let C := K*3200
  let δ := ε*c
  have hδ : 0 < δ := mul_pos hε hc
  have hs := Real.tendsto_sqrt_atTop.comp log_level_tendsto
  filter_upwards [eventually_ge_atTop (2:ℕ), hscale, log_level_tendsto.eventually_ge_atTop 4,
    tendsto_level.eventually_ge_atTop 2,hs.eventually_ge_atTop (C/δ)] with N hN hm hL hD hs he
  let D := reverseLevel N
  let L := Real.log (D:ℝ)
  let s := Real.sqrt L
  let Y := smallPrimeLimit D
  have hD0 : 0 < D := by omega
  obtain ⟨hY,hY2,hYlog⟩ := small_limit_props D hL hD0
  change C/δ ≤ s at hs
  have hKs : C ≤ δ*s := by simpa only [mul_comm] using (div_le_iff₀ hδ).mp hs
  have hs2 : s^2=L := Real.sq_sqrt (Real.log_natCast_nonneg _)
  have hLp : 0 < L := by change 4 ≤ L at hL; linarith only [hL]
  have hratio : C*Real.log (Y:ℝ)/L ≤ δ := by
    apply (div_le_iff₀ hLp).mpr
    calc
      _ ≤ C*s := mul_le_mul_of_nonneg_left hYlog (by dsimp [C]; positivity)
      _ ≤ (δ*s)*s := mul_le_mul_of_nonneg_right hKs (Real.sqrt_nonneg L)
      _ = δ*L := by rw [mul_assoc,← pow_two,hs2]
  have hsg : 0 ≤ blueSingularScale N := by
    unfold blueSingularScale
    have hloc : 0 ≤ singularFactor N := by
      apply prod_nonneg
      intro p hp
      have hp' : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    positivity
  let P := (aProducts N).product (bProducts D Y)
  refine ⟨P,?_,?_⟩
  · intro t ht p q hp hq hpy hqd hcross
    exact mem_product.mpr ⟨original_product_mem ht,mem_image.mpr ⟨⟨p,q⟩,
      mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨hpy,hp⟩,mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hqd,hq⟩,hcross⟩⟩,rfl⟩⟩
  · have hrec : (∑ i ∈ P,1/((i.1:ℝ)*(i.2:ℝ))) ≤ 3200*Real.log (Y:ℝ)/L := by
      rw [product_reciprocal]
      exact (mul_le_mul (a_reciprocal N hN) (b_reciprocal D Y hD hY hY2)
        (sum_nonneg (fun _ _ => by positivity)) (by norm_num)).trans_eq (by ring)
    have hcoef := (mul_le_mul_of_nonneg_left hrec hK).trans
      ((show K*(3200*Real.log (Y:ℝ)/L) = C*Real.log (Y:ℝ)/L by dsimp [C]; ring).le.trans hratio)
    exact (mul_le_mul_of_nonneg_right hcoef hsg).trans (by
      simpa only [δ,mul_assoc] using mul_le_mul_of_nonneg_left (hm he).1 hε.le)

noncomputable def afterSmallCrossings (N : ℕ) :=
  let S := afterUpperCrossings N
  S \ smallCrossingRows N (smallPrimeLimit (reverseLevel N)) S

theorem blue_frozen_iff_after_small_crossings :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ afterSmallCrossings N, reverseTailRow (reflected N t) (reverseLevel N)) ≤
        ε*((roughWindow N).card:ℝ) := by
  classical
  apply blue_frozen_iff_after_upper_crossings.trans
  let S := afterUpperCrossings
  let U := fun N => smallCrossingRows N (smallPrimeLimit (reverseLevel N)) (S N)
  let F := fun N t => reverseTailRow (reflected N t) (reverseLevel N)
  have hS (N) : S N ⊆ switchBox N (blueCut N) := sdiff_subset.trans sdiff_subset
  have heq (N) : (∑ t ∈ afterSmallCrossings N,F N t) + ∑ t ∈ U N,F N t = ∑ t ∈ S N,F N t :=
    sum_sdiff (selectedCrossingRows_subset N (S N) (fun x => x.1 ≤ smallPrimeLimit (reverseLevel N)))
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with N h he
    have hpos := (small_row_bounds (hS N) (smallPrimeLimit (reverseLevel N))).1
    change 0 ≤ ∑ t ∈ U N,F N t at hpos
    linarith only [h he,heq N,hpos]
  · intro h ε hε
    filter_upwards [h (ε/2) (half_pos hε),blue_small_crossing_negligible (ε/2) (half_pos hε)] with N h hU he
    linarith only [h he,hU he _ (hS N),heq N]

#print axioms blue_small_crossing_negligible
#print axioms blue_frozen_iff_after_small_crossings


/-- Primes in (E/B,E] above √D. E need not equal the official threshold. -/
private def windowPrimes (D E B : ℕ) := (primeBand E B).filter (fun q => D ≤ q^2)

private theorem window_reciprocal (D E B : ℕ) (hD : 1<D) (hB : 2≤B) :
    (∑ q ∈ windowPrimes D E B, 1/(q:ℝ)) ≤ 16*Real.log (B:ℝ)/Real.log (D:ℝ) := by
  let k := Nat.log 2 B
  have hlog : (k:ℝ)*Real.log 2 ≤ Real.log (B:ℝ) := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<2^k)
      (show (2:ℝ)^k ≤ B by exact_mod_cast Nat.pow_log_le_self 2 (show B ≠ 0 by omega))
    simpa only [Real.log_pow] using hh
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ B by exact_mod_cast hB)
  have hsub : windowPrimes D E B ⊆ primeBand E (2^(k+1)) := by
    intro q h
    obtain ⟨hm,hq⟩ := mem_filter.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨hm,hq.trans_le (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide) B).le)⟩
  have hs := (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ =>
    div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q))).trans (band_log_recip (k+1) E)
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  rw [h4,Nat.cast_add,Nat.cast_one] at hs
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast hD : (1:ℝ)<D))).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ q ∈ windowPrimes D E B, 2*(Real.log (q:ℝ)/q) := by
      apply sum_le_sum
      intro q hq
      have h := Real.log_le_log (by exact_mod_cast (Nat.zero_lt_one.trans hD) : (0:ℝ)<D)
        (show (D:ℝ) ≤ (q:ℝ)^2 by exact_mod_cast (mem_filter.mp hq).2)
      rw [Real.log_pow] at h
      rw [← mul_div_assoc,div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right (by simpa using h) (Nat.cast_nonneg _)
    _ = 2*∑ q ∈ windowPrimes D E B, Real.log (q:ℝ)/q := (mul_sum ..).symm
    _ ≤ _ := by linarith only [hs,h2,hlog]

private def primeAbove (D Y : ℕ) := (Nat.primesLE D).filter (fun p => Y<p)

private theorem above_reciprocal (D Y : ℕ) (hD : 1 ≤ D) (hY : 1 < Y) :
    (∑ p ∈ primeAbove D Y, 1/(p:ℝ)) ≤ 2*Real.log (D:ℝ)/Real.log (Y:ℝ) := by
  have hpos := Real.log_pos (by exact_mod_cast hY : (1:ℝ)<Y)
  apply (le_div_iff₀ hpos).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ primeAbove D Y, Real.log (p:ℝ)/p := by
      apply sum_le_sum
      intro p hp
      rw [div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (Nat.zero_lt_one.trans hY))
        (by exact_mod_cast (mem_filter.mp hp).2.le)) (Nat.cast_nonneg _)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _))).trans (CentralSelberg.weighted_harmonic D hD)

private def movingProducts (D Y B H : ℕ) := (((primeAbove D Y).sigma
  (fun p => windowPrimes D (H/p) B)).image (fun x => x.1*x.2))
private def lowProducts (D Y B : ℕ) := movingProducts D Y B (D*B)
private def highProducts (D Y : ℕ) := (((windowPrimes D D Y).product (windowPrimes D D Y)).image
  (fun x => x.1*x.2))

private theorem moving_products_recip (D Y B H : ℕ) (hD : 1<D) (hY : 1<Y) (hB : 2≤B) :
    (∑ b ∈ movingProducts D Y B H, 1/(b:ℝ)) ≤ 32*Real.log (B:ℝ)/Real.log (Y:ℝ) := by
  let U := primeAbove D Y
  let Q := fun p => windowPrimes D (H/p) B
  have hsum := sum_image_le_of_nonneg (s:=U.sigma Q) (g:=fun x => x.1*x.2)
    (f:=fun b : ℕ => 1/(b:ℝ)) (fun _ _ => by positivity)
  refine hsum.trans ?_
  rw [sum_sigma]
  let K := 16*Real.log (B:ℝ)/Real.log (D:ℝ)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (Real.log_natCast_nonneg _)
  calc
    _ = ∑ p ∈ U, (1/(p:ℝ))*∑ q ∈ Q p, 1/(q:ℝ) := by
      simp only [mul_sum,Nat.cast_mul,one_div,mul_inv_rev,mul_comm]
    _ ≤ ∑ p ∈ U, (1/(p:ℝ))*K := sum_le_sum (fun p _ =>
      mul_le_mul_of_nonneg_left (window_reciprocal D _ B hD hB) (by positivity))
    _ = (∑ p ∈ U,1/(p:ℝ))*K := (sum_mul ..).symm
    _ ≤ (2*Real.log (D:ℝ)/Real.log (Y:ℝ))*K := mul_le_mul_of_nonneg_right (above_reciprocal D Y hD.le hY) hK
    _ = _ := by
      have hd := (Real.log_pos (by exact_mod_cast hD : (1:ℝ)<D)).ne'
      dsimp [K]
      field_simp
      ring

private theorem low_products_recip (D Y B : ℕ) (hD : 1<D) (hY : 1<Y) (hB : 2≤B) :
    (∑ b ∈ lowProducts D Y B, 1/(b:ℝ)) ≤ 32*Real.log (B:ℝ)/Real.log (Y:ℝ) :=
  moving_products_recip D Y B (D*B) hD hY hB

private theorem high_products_recip (D Y : ℕ) (hD : 1<D) (hY : 2≤Y) :
    (∑ b ∈ highProducts D Y, 1/(b:ℝ)) ≤ (16*Real.log (Y:ℝ)/Real.log (D:ℝ))^2 := by
  let U := windowPrimes D D Y
  have hsum := sum_image_le_of_nonneg (s:=U.product U) (g:=fun x => x.1*x.2)
    (f:=fun b : ℕ => 1/(b:ℝ)) (fun _ _ => by positivity)
  refine hsum.trans ?_
  simp only [Nat.cast_mul]
  rw [product_reciprocal,← pow_two]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) (window_reciprocal D D Y hD hY) 2

private def atProductEdge (D Y B : ℕ) (x : Triple) : Prop :=
  (Y < x.1 ∧ x.1*x.2.1 ≤ D*B) ∨ D^2 < Y*(x.1*x.2.1)

private theorem edge_product_mem {N Y B : ℕ} {t x : Triple}
    (hx : x ∈ crossingRepresentations N {t})
    (hY : Y^2 ≤ reverseLevel N) (hB : 0<B) (h : atProductEdge (reverseLevel N) Y B x) :
    x.1*x.2.1 ∈ lowProducts (reverseLevel N) Y B ∪ highProducts (reverseLevel N) Y := by
  classical
  let D := reverseLevel N
  obtain ⟨hm,hpq,_,hc,_⟩ := mem_filter.mp hx
  obtain ⟨hp,hqr⟩ := mem_product.mp hm
  obtain ⟨hq,_⟩ := mem_product.mp hqr
  obtain ⟨hpD,hp'⟩ := Nat.mem_primesLE.mp hp
  have hqD := (Nat.mem_primesLE.mp hq).1
  have hq2 : D ≤ x.2.1^2 := by
    simpa only [pow_two] using hc.le.trans (Nat.mul_le_mul_right _ hpq.le)
  rcases h with ⟨hy,hprod⟩|hbig
  · apply mem_union_left
    have he : x.2.1 ≤ D*B/x.1 := (Nat.le_div_iff_mul_le hp'.pos).mpr (by rwa [Nat.mul_comm])
    have he' : D*B/x.1 < B*x.2.1 := (Nat.div_lt_iff_lt_mul hp'.pos).mpr (by
      have ht := Nat.mul_lt_mul_of_pos_right hc hB
      simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using ht)
    exact mem_image.mpr ⟨⟨x.1,x.2.1⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hp,hy⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨he,(Nat.mem_primesLE.mp hq).2⟩,he'⟩,hq2⟩⟩,rfl⟩
  · apply mem_union_right _ 
    have hDD : D*D < (Y*x.1)*D := calc
      _ < Y*(x.1*x.2.1) := by simpa only [pow_two] using hbig
      _ ≤ Y*(x.1*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqD)
      _ = _ := by ring
    have hDp : D < Y*x.1 := Nat.lt_of_mul_lt_mul_right hDD
    have hp2 : D ≤ x.1^2 := by
      have hyp : Y ≤ x.1 := by
        by_contra! hn
        exact hDp.not_ge ((Nat.mul_le_mul_left Y hn.le).trans (by simpa only [pow_two] using hY))
      simpa only [pow_two] using hDp.le.trans (Nat.mul_le_mul_right _ hyp)
    have hpm : x.1 ∈ windowPrimes D D Y := mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hDp⟩,hp2⟩
    have hqm : x.2.1 ∈ windowPrimes D D Y := mem_filter.mpr
      ⟨mem_filter.mpr ⟨hq,hDp.trans_le (Nat.mul_le_mul_left _ hpq.le)⟩,hq2⟩
    exact mem_image.mpr ⟨(x.1,x.2.1),mem_product.mpr ⟨hpm,hqm⟩,rfl⟩

noncomputable def productEdgeRows (N Y B : ℕ) (S : Finset Triple) :=
  selectedCrossingRows N S (atProductEdge (reverseLevel N) Y B)

private theorem edge_row_bounds {N Y B : ℕ} (hY : Y^2 ≤ reverseLevel N) (hB : 0<B)
    {S : Finset Triple} (hS : S ⊆ switchBox N (blueCut N)) :
    let D := reverseLevel N
    let P := (aProducts N).product (lowProducts D Y B ∪ highProducts D Y)
    0 ≤ (∑ t ∈ productEdgeRows N Y B S, reverseTailRow (reflected N t) D) ∧
      (∑ t ∈ productEdgeRows N Y B S, reverseTailRow (reflected N t) D) ≤
        ∑ i ∈ P, ((crossingFiber N i.1 i.2).card:ℝ) := by
  apply selected_crossing_sum_bounds hS
  intro t ht x hx h
  exact mem_product.mpr ⟨original_product_mem (hS ht),edge_product_mem hx hY hB h⟩


theorem blue_product_edge_bound :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Y B : ℕ, 2 ≤ Y → 2 ≤ B → Y^2 ≤ reverseLevel N →
      ∀ S ⊆ switchBox N (blueCut N),
      let D := reverseLevel N
      (∑ t ∈ productEdgeRows N Y B S, reverseTailRow (reflected N t) D) ≤
        (75829248*100*(32*Real.log (B:ℝ)/Real.log (Y:ℝ) +
          (16*Real.log (Y:ℝ)/Real.log (D:ℝ))^2))*blueSingularScale N := by
  filter_upwards [blue_crossing_sector_bound,eventually_ge_atTop (2:ℕ),
    tendsto_level.eventually_ge_atTop 2] with N hsector hN hD he Y B hY hB hsmall S hS
  let D := reverseLevel N
  let A := aProducts N
  let V := lowProducts D Y B
  let W := highProducts D Y
  let P := A.product (V∪W)
  let K := 32*Real.log (B:ℝ)/Real.log (Y:ℝ) + (16*Real.log (Y:ℝ)/Real.log (D:ℝ))^2
  let f := fun m : ℕ => 1/(m:ℝ)
  have hv := low_products_recip D Y B hD hY hB
  have hw := high_products_recip D Y hD hY
  have hVW : ∑ b ∈ V∪W,f b ≤ K := by
    have hh : (∑ b ∈ V ∪ W, f b) + ∑ b ∈ V ∩ W, f b =
        (∑ b ∈ V, f b) + ∑ b ∈ W, f b := sum_union_inter
    have hn : 0 ≤ ∑ b ∈ V∩W,f b := sum_nonneg (fun b _ => by dsimp [f]; positivity)
    dsimp only [K]
    change ∑ b ∈ V,f b ≤ _ at hv
    change ∑ b ∈ W,f b ≤ _ at hw
    linarith only [hh,hn,hv,hw]
  have hP : (∑ i ∈ P, 1/((i.1:ℝ)*(i.2:ℝ))) ≤ 100*K := by
    rw [product_reciprocal]
    exact mul_le_mul (a_reciprocal N hN) hVW (sum_nonneg (fun b _ => by positivity)) (by norm_num)
  have hr := (edge_row_bounds hsmall (show 0<B by omega) hS).2
  have htot := (mul_le_mul_of_nonneg_right hr (sq_nonneg (Real.log (N:ℝ)))).trans (hsector he P)
  have hloc : 0 ≤ singularFactor N := by
    apply prod_nonneg
    intro p hp
    have hp' : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  have htot' := htot.trans (mul_le_mul_of_nonneg_left hP (by positivity))
  change _ ≤ (75829248*100*K)*(singularFactor N*(N:ℝ)/(Real.log (N:ℝ))^2)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos (Real.log_pos (by exact_mod_cast hN : (1:ℝ)<N)))).mpr
  exact htot'.trans_eq (by ring)

noncomputable def lowerProductWidth (D : ℕ) := ⌊Real.exp (Real.sqrt (Real.sqrt (Real.log (D:ℝ))))⌋₊

private theorem floor_exp_logs {s : ℝ} (hs : 2 ≤ s) :
    let Y := ⌊Real.exp s⌋₊
    2 ≤ Y ∧ s/2 ≤ Real.log (Y:ℝ) ∧ Real.log (Y:ℝ) ≤ s := by
  let Y := ⌊Real.exp s⌋₊
  have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hY : 2 ≤ Y := Nat.le_floor (show ((2:ℕ):ℝ) ≤ Real.exp s from
    (Real.log_le_iff_le_exp (by norm_num)).mp (by norm_num; linarith only [hs,hlog2]))
  have hYpos : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  have hf : (Y:ℝ) ≤ Real.exp s := Nat.floor_le (Real.exp_pos _).le
  have hhi : Real.exp s ≤ 2*(Y:ℝ) := by
    have h := Nat.lt_floor_add_one (Real.exp s)
    change Real.exp s < (Y:ℝ)+1 at h
    have h2 : (2:ℝ) ≤ Y := by exact_mod_cast hY
    linarith only [h,h2]
  have h := Real.log_le_log (Real.exp_pos s) hhi
  rw [Real.log_exp,Real.log_mul (by norm_num) hYpos.ne'] at h
  exact ⟨hY,by linarith only [h,hlog2,hs],(Real.log_le_iff_le_exp hYpos).mpr hf⟩

theorem blue_product_edges_negligible (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ S ⊆ switchBox N (blueCut N),
      let D := reverseLevel N
      (∑ t ∈ productEdgeRows N (smallPrimeLimit D) (lowerProductWidth D) S,
        reverseTailRow (reflected N t) D) ≤ ε*((roughWindow N).card:ℝ) := by
  obtain ⟨c,_,hc,_,hscale⟩ := blue_window_comparable_to_singular_scale
  let K : ℝ := 75829248*100
  let δ := ε*c
  have hδ : 0<δ := mul_pos hε hc
  have hv := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp log_level_tendsto)
  filter_upwards [blue_product_edge_bound,hscale,log_level_tendsto.eventually_ge_atTop 4,
    tendsto_level.eventually_ge_atTop 2,hv.eventually_ge_atTop 2,hv.eventually_ge_atTop (320*K/δ)]
    with N hb hm hL hD hv2 hvK he S hS
  let D := reverseLevel N
  let L := Real.log (D:ℝ)
  let s := Real.sqrt L
  let v := Real.sqrt s
  let Y := smallPrimeLimit D
  let B := lowerProductWidth D
  change 2 ≤ v at hv2
  change 320*K/δ ≤ v at hvK
  have hs0 : 0 ≤ s := Real.sqrt_nonneg L
  have hv0 : 0 < v := by linarith only [hv2]
  have hvs : v^2=s := Real.sq_sqrt hs0
  have hs2 : 2 ≤ s := by nlinarith only [hvs,hv2,sq_nonneg (v-1)]
  have hsL : s^2=L := Real.sq_sqrt (Real.log_natCast_nonneg _)
  have hLp : 0<L := by change 4≤L at hL; linarith only [hL]
  obtain ⟨hY,hYlo,hYhi⟩ := floor_exp_logs hs2
  obtain ⟨hB,_,hBhi⟩ := floor_exp_logs hv2
  change s/2 ≤ Real.log (Y:ℝ) at hYlo
  change Real.log (Y:ℝ) ≤ s at hYhi
  change Real.log (B:ℝ) ≤ v at hBhi
  have hYp : 0 < Real.log (Y:ℝ) := by linarith only [hs2,hYlo]
  have hY2 := (small_limit_props D hL (by change 2≤D at hD; omega)).2.1
  have hlow : 32*Real.log (B:ℝ)/Real.log (Y:ℝ) ≤ 64/v := by
    apply (div_le_div_iff₀ hYp hv0).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hBhi hv0.le,hYlo,hvs]
  have hspos : 0 < s := by linarith only [hs2]
  have hhigh : (16*Real.log (Y:ℝ)/L)^2 ≤ 256/v := by
    have hh : 16*Real.log (Y:ℝ)/L ≤ 16/s := (div_le_div_iff₀ hLp hspos).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hYhi hspos.le,hsL])
    refine (pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) hYp.le) hLp.le) hh 2).trans ?_
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos hspos) hv0).mpr
    have h₁ : v ≤ s := by nlinarith only [hvs,hv2,sq_nonneg (v-1)]
    have h₂ : s ≤ s^2 := by nlinarith only [hs2,sq_nonneg (s-1)]
    linarith only [h₁,h₂]
  have hratio : K*(32*Real.log (B:ℝ)/Real.log (Y:ℝ) + (16*Real.log (Y:ℝ)/L)^2) ≤ δ := calc
    _ ≤ K*(64/v+256/v) := mul_le_mul_of_nonneg_left (add_le_add hlow hhigh) (by norm_num [K])
    _ = (320*K)/v := by ring
    _ ≤ δ := (div_le_iff₀ hv0).mpr (by linarith only [(div_le_iff₀ hδ).mp hvK])
  have hsg : 0 ≤ blueSingularScale N := by
    unfold blueSingularScale
    have hloc : 0 ≤ singularFactor N := by
      apply prod_nonneg
      intro p hp
      have hp' : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    positivity
  exact (hb he Y B hY hB hY2 S hS).trans ((mul_le_mul_of_nonneg_right hratio hsg).trans (by
    simpa only [δ,mul_assoc] using mul_le_mul_of_nonneg_left (hm he).1 hε.le))

noncomputable def afterProductEdges (N : ℕ) :=
  let D := reverseLevel N
  let S := afterSmallCrossings N
  S \ productEdgeRows N (smallPrimeLimit D) (lowerProductWidth D) S

theorem blue_frozen_iff_after_product_edges :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ afterProductEdges N, reverseTailRow (reflected N t) (reverseLevel N)) ≤
        ε*((roughWindow N).card:ℝ) := by
  classical
  apply blue_frozen_iff_after_small_crossings.trans
  let S := afterSmallCrossings
  let Y := fun N => smallPrimeLimit (reverseLevel N)
  let B := fun N => lowerProductWidth (reverseLevel N)
  let U := fun N => productEdgeRows N (Y N) (B N) (S N)
  let F := fun N t => reverseTailRow (reflected N t) (reverseLevel N)
  have hS (N) : S N ⊆ switchBox N (blueCut N) := sdiff_subset.trans (sdiff_subset.trans sdiff_subset)
  have heq (N) : (∑ t ∈ afterProductEdges N,F N t)+∑ t ∈ U N,F N t = ∑ t ∈ S N,F N t :=
    sum_sdiff (selectedCrossingRows_subset N (S N) (atProductEdge _ _ _))
  constructor
  · intro h ε hε
    filter_upwards [h ε hε,log_level_tendsto.eventually_ge_atTop 4,
      tendsto_level.eventually_ge_atTop 2] with N h hL hD he
    have hY2 := (small_limit_props _ hL (by omega)).2.1
    have hB0 : 0 < B N := Nat.le_floor (show ((1:ℕ):ℝ) ≤ Real.exp _ by
      simpa only [Nat.cast_one,Real.exp_zero] using Real.exp_le_exp.mpr
        (Real.sqrt_nonneg (Real.sqrt (Real.log (reverseLevel N:ℝ)))))
    have hpos := (edge_row_bounds hY2 hB0 (hS N)).1
    change 0 ≤ ∑ t ∈ U N,F N t at hpos
    linarith only [h he,heq N,hpos]
  · intro h ε hε
    filter_upwards [h (ε/2) (half_pos hε),blue_product_edges_negligible (ε/2) (half_pos hε)] with N h hU he
    linarith only [h he,hU he _ (hS N),heq N]

#print axioms blue_product_edge_bound
#print axioms blue_product_edges_negligible
#print axioms blue_frozen_iff_after_product_edges

theorem selected_crossing_mem {N : ℕ} {S : Finset Triple} {keep : Triple → Prop}
    {t : Triple} : t ∈ selectedCrossingRows N S keep ↔
      t ∈ S ∧ ∃ x ∈ crossingRepresentations N {t}, keep x := by
  classical
  unfold selectedCrossingRows
  exact mem_filter

/-- Exact support of a surviving triple reflection, on the original rows. -/
theorem surviving_crossing_range {N : ℕ} {t x : Triple} (ht : t ∈ afterProductEdges N)
    (hx : x ∈ crossingRepresentations N {t}) :
    let D := reverseLevel N
    let Y := smallPrimeLimit D
    let b := x.1*x.2.1
    Y < x.1 ∧ D*lowerProductWidth D < b ∧ Y*b ≤ D^2 := by
  classical
  obtain ⟨hs, hn⟩ := mem_sdiff.mp ht
  obtain ⟨hu, hsmall⟩ := mem_sdiff.mp hs
  have hp : smallPrimeLimit (reverseLevel N) < x.1 := by
    by_contra! hh
    exact hsmall (selected_crossing_mem.mpr ⟨hu,x,hx,hh⟩)
  have hkeep : ¬ atProductEdge (reverseLevel N) (smallPrimeLimit (reverseLevel N))
      (lowerProductWidth (reverseLevel N)) x := fun h => hn (selected_crossing_mem.mpr ⟨hs,x,hx,h⟩)
  exact ⟨hp,lt_of_not_ge (fun h => hkeep (Or.inl ⟨hp,h⟩)),
    le_of_not_gt (fun h => hkeep (Or.inr h))⟩

/-- Surviving positive triple rows have order-one weight throughout the
interior. This gives a pointwise comparison with their actual population. -/
theorem surviving_crossing_weight {N : ℕ} {t x : Triple} (ht : t ∈ afterProductEdges N)
    (hx : x ∈ crossingRepresentations N {t}) (hY : 2 ≤ smallPrimeLimit (reverseLevel N)) :
    (1:ℝ)/2 < reverseTailRow (reflected N t) (reverseLevel N) ∧
      reverseTailRow (reflected N t) (reverseLevel N) < 3/4 := by
  classical
  let D := reverseLevel N
  let b := x.1*x.2.1
  let n := product x
  have hsub : afterProductEdges N ⊆ switchBox N (blueCut N) :=
    sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))
  obtain ⟨_,_,_,_,_,_,hi⟩ := mem_filter.mp (hsub ht)
  have hbox : 3*product t < 2*N := by simpa only [product,mul_assoc] using hi
  obtain ⟨hm,hpq,hrD,hcross,himg⟩ := mem_filter.mp hx
  obtain ⟨hp,hqr⟩ := mem_product.mp hm
  obtain ⟨hq,hr⟩ := mem_product.mp hqr
  have hP := (Nat.mem_primesLE.mp hp).2
  have hQ := (Nat.mem_primesLE.mp hq).2
  have hR := (Nat.mem_primesLE.mp hr).2
  have hb : 0 < b := Nat.mul_pos hP.pos hQ.pos
  have hn : n = reflected N t := by simpa [n] using himg
  have hnN : n ≤ N := hn ▸ Nat.sub_le ..
  have hNn : N < 3*n := by rw [hn]; unfold reflected; omega
  let z := (N:ℝ) ^ (1/4:ℝ)
  have hz : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz4 : z^4 = (N:ℝ) := by
    dsimp only [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hD4 : D^4 ≤ N := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg ⌊z⌋₊) (Nat.floor_le hz) 4
    rw [hz4] at h
    exact_mod_cast h
  have hb4 : N < b^4 := by
    have hDz := Nat.lt_floor_add_one z
    have hDb : (⌊z⌋₊:ℝ)+1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hcross
    have h := pow_lt_pow_left₀ (hDz.trans_le hDb) hz (by decide : 4 ≠ 0)
    rw [hz4] at h
    exact_mod_cast h
  have h2b : 2*b ≤ D^2 :=
    (Nat.mul_le_mul_right b hY).trans (surviving_crossing_range ht hx).2.2
  have hb2 : b^2 < n := by
    have h := (Nat.pow_le_pow_left h2b 2).trans
      (show (D^2)^2 ≤ N by rwa [← pow_mul])
    rw [mul_pow] at h
    omega
  have hn1 : 1 < n := hR.one_lt.trans_le (Nat.le_mul_of_pos_left _ hb)
  have hl := Real.log_pos (by exact_mod_cast hn1 : (1:ℝ)<n)
  have hprod : Real.log (n:ℝ) = Real.log (b:ℝ) + Real.log (x.2.2:ℝ) := by
    change Real.log ((b*x.2.2:ℕ):ℝ) = _
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hR.ne_zero)]
  have hlower := Real.log_lt_log (by positivity : (0:ℝ) < (b:ℝ)^2)
    (show (b:ℝ)^2 < n by exact_mod_cast hb2)
  have hupper := Real.log_lt_log (by exact_mod_cast (Nat.zero_lt_one.trans hn1) : (0:ℝ) < n) (show (n:ℝ) < (b:ℝ)^4 by exact_mod_cast hnN.trans_lt hb4)
  rw [Real.log_pow] at hlower hupper
  norm_num only [Nat.cast_ofNat] at hlower hupper
  rw [← hn, show reverseTailRow n D = Real.log (x.2.2:ℝ)/Real.log (n:ℝ) from reverse_tail_crossing_triple
    hP hQ hR hpq.ne (Nat.mem_primesLE.mp hp).1 (Nat.mem_primesLE.mp hq).1 hrD hcross]
  exact ⟨(lt_div_iff₀ hl).mpr (by linarith only [hlower,hprod]),
    (div_lt_iff₀ hl).mpr (by linarith only [hupper,hprod])⟩

#print axioms surviving_crossing_range
#print axioms surviving_crossing_weight

/-- Compare the remaining signed sum to the number of genuine crossing
reflections. The complement retains every other sign and multiplicity. -/
theorem surviving_crossing_population_bounds (N : ℕ) (hY : 2 ≤ smallPrimeLimit (reverseLevel N)) :
    let S := afterProductEdges N
    let T := selectedCrossingRows N S (fun _ => True)
    let F := fun t => reverseTailRow (reflected N t) (reverseLevel N)
    let rest := ∑ t ∈ S \ T, F t
    rest + (T.card:ℝ)/2 ≤ ∑ t ∈ S, F t ∧
      (∑ t ∈ S, F t) ≤ rest + 3*(T.card:ℝ)/4 := by
  classical
  dsimp only
  let S := afterProductEdges N
  let T := selectedCrossingRows N S (fun _ => True)
  let F := fun t => reverseTailRow (reflected N t) (reverseLevel N)
  have hsum : (∑ t ∈ S \ T, F t) + ∑ t ∈ T, F t = ∑ t ∈ S, F t :=
    sum_sdiff (selectedCrossingRows_subset N S _)
  have hw (t) (ht : t ∈ T) : (1:ℝ)/2 < F t ∧ F t < 3/4 := by
    obtain ⟨hs,x,hx,_⟩ := selected_crossing_mem.mp ht
    exact surviving_crossing_weight hs hx hY
  have hlo := sum_le_sum (s:=T) (fun t ht => (hw t ht).1.le)
  have hhi := sum_le_sum (s:=T) (fun t ht => (hw t ht).2.le)
  simp only [sum_const, nsmul_eq_mul] at hlo hhi
  change (∑ t ∈ S \ T, F t) + (T.card:ℝ)/2 ≤ ∑ t ∈ S, F t ∧
    (∑ t ∈ S, F t) ≤ (∑ t ∈ S \ T, F t) + 3*(T.card:ℝ)/4
  constructor <;> linarith only [hsum,hlo,hhi]

#print axioms surviving_crossing_population_bounds

/-- One common finite set of coefficient pairs covers every ordered prime
multiplier crossing the quarter level, independently of the residual cofactor. -/
theorem blue_all_multiplier_cover {N : ℕ} (hN : 1 < N) (hD : 1 < reverseLevel N) :
    ∃ P : Finset (ℕ × ℕ),
      (∀ t ∈ switchBox N (blueCut N), ∀ p q : ℕ, p.Prime → q.Prime → p < q →
        q ≤ reverseLevel N → reverseLevel N < p*q → (t.1*t.2.1,p*q) ∈ P) ∧
      (∑ i ∈ P, 1/((i.1:ℝ)*(i.2:ℝ))) ≤ 28800 := by
  classical
  let D := reverseLevel N
  let V := bProducts D D.sqrt
  let W := highProducts D D
  let P := (aProducts N).product (V ∪ W)
  have hl := Real.log_pos (by exact_mod_cast hD : (1:ℝ) < D)
  have hs : 0 < D.sqrt := Nat.sqrt_pos.mpr (by change 2 ≤ D at hD; omega)
  have hv : (∑ b ∈ V, 1/(b:ℝ)) ≤ 32 := by
    refine (b_reciprocal D D.sqrt hD hs (Nat.sqrt_le' D)).trans ((div_le_iff₀ hl).mpr ?_)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hs)
      (by exact_mod_cast Nat.sqrt_le_self D)) (by norm_num)
  have hw : (∑ b ∈ W, 1/(b:ℝ)) ≤ 256 := (high_products_recip D D hD hD).trans_eq (by
    field_simp [hl.ne']; ring)
  have hVW : (∑ b ∈ V ∪ W, 1/(b:ℝ)) ≤ 288 := by
    have hh : (∑ b ∈ V ∪ W, 1/(b:ℝ)) + ∑ b ∈ V ∩ W, 1/(b:ℝ) =
        (∑ b ∈ V, 1/(b:ℝ)) + ∑ b ∈ W, 1/(b:ℝ) := sum_union_inter
    have hn : 0 ≤ ∑ b ∈ V ∩ W, 1/(b:ℝ) := sum_nonneg (fun _ _ => by positivity)
    linarith only [hv,hw,hh,hn]
  have hP : (∑ i ∈ P, 1/((i.1:ℝ)*(i.2:ℝ))) ≤ 28800 := by
    rw [product_reciprocal]
    exact (mul_le_mul (a_reciprocal N hN) hVW (sum_nonneg (fun _ _ => by positivity))
      (by norm_num)).trans_eq (by norm_num)
  refine ⟨P, ?_, hP⟩
  intro t ht p q hprime hqprime hpq hqd hc
  have hp := Nat.mem_primesLE.mpr ⟨hpq.le.trans hqd,hprime⟩
  have hq := Nat.mem_primesLE.mpr ⟨hqd,hqprime⟩
  refine mem_product.mpr ⟨original_product_mem ht,?_⟩
  by_cases hy : p ≤ D.sqrt
  · apply mem_union_left
    exact mem_image.mpr ⟨⟨p,q⟩,mem_sigma.mpr ⟨Nat.mem_primesLE.mpr
      ⟨hy,(Nat.mem_primesLE.mp hp).2⟩,mem_filter.mpr ⟨hq,hc⟩⟩,rfl⟩
  · apply mem_union_right _
    have hp2 : D ≤ p^2 := (lt_of_not_ge (fun h => hy (Nat.le_sqrt'.mpr h))).le
    have hd : 0 < D := by change 2 ≤ D at hD; omega
    have hmem (u : ℕ) (hu : u ∈ Nat.primesLE D) (hsq : D ≤ u^2) :
        u ∈ windowPrimes D D D := by
      have hh := Nat.mul_lt_mul_of_pos_right (Nat.mem_primesLE.mp hu).2.one_lt hd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,by simpa only [one_mul,Nat.mul_comm] using hh⟩,hsq⟩
    exact mem_image.mpr ⟨(p,q),mem_product.mpr
      ⟨hmem _ hp hp2,hmem _ hq (hp2.trans (Nat.pow_le_pow_left hpq.le 2))⟩,rfl⟩

/-- The entire population of positive three-prime crossings has bounded
weighted mass on the singular scale, uniformly over the original row set. -/
theorem blue_all_crossing_mass_bound :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ S ⊆ switchBox N (blueCut N),
      (∑ t ∈ selectedCrossingRows N S (fun _ => True),
        reverseTailRow (reflected N t) (reverseLevel N)) ≤
        (75829248*28800:ℝ)*blueSingularScale N := by
  classical
  filter_upwards [blue_crossing_sector_bound,eventually_ge_atTop (2:ℕ),
    tendsto_level.eventually_ge_atTop 2] with N hsector hN hD he S hS
  obtain ⟨P, hcover, hP⟩ := blue_all_multiplier_cover hN hD
  have hmap (t) (ht : t ∈ S) (x) (hx : x ∈ crossingRepresentations N {t}) (_ : True) :
      (t.1*t.2.1,x.1*x.2.1) ∈ P := by
    obtain ⟨hm,hpq,_,hc,_⟩ := mem_filter.mp hx
    obtain ⟨hp,hqr⟩ := mem_product.mp hm
    obtain ⟨hq,_⟩ := mem_product.mp hqr
    exact hcover t (hS ht) _ _ (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq).2 hpq
      (Nat.mem_primesLE.mp hq).1 hc
  have hrows := (selected_crossing_sum_bounds hS (fun _ => True) P hmap).2
  have h := (mul_le_mul_of_nonneg_right hrows (sq_nonneg (Real.log (N:ℝ)))).trans (hsector he P)
  have hloc : 0 ≤ singularFactor N := by
    apply prod_nonneg
    intro p hp
    have hp' : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  have h' := h.trans (mul_le_mul_of_nonneg_left hP (by positivity))
  unfold blueSingularScale
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos (Real.log_pos (by exact_mod_cast hN : (1:ℝ)<N)))).mpr
  exact h'.trans_eq (by ring)

#print axioms blue_all_crossing_mass_bound

/-- A common multiplier cover for crossing pairs whose two primes have ratio
at most B. The bound is uniform in the cofactor of their product. -/
theorem blue_close_multiplier_cover {N B : ℕ} (hN : 1 < N) (hD : 1 < reverseLevel N)
    (hB : 2 ≤ B) (hBD : B^2 ≤ reverseLevel N) :
    ∃ P : Finset (ℕ × ℕ),
      (∀ t ∈ switchBox N (blueCut N), ∀ p q : ℕ, p.Prime → q.Prime → p < q →
        q ≤ reverseLevel N → reverseLevel N < p*q → q ≤ p*B → (t.1*t.2.1,p*q) ∈ P) ∧
      (∑ i ∈ P, 1/((i.1:ℝ)*(i.2:ℝ))) ≤ 12800*Real.log (B:ℝ)/Real.log (reverseLevel N:ℝ) := by
  classical
  let D := reverseLevel N
  let U := (Nat.primesLE D).filter (fun p => D < p^4)
  let Q := fun p => windowPrimes D (p*B) B
  let V := (U.sigma Q).image (fun x => x.1*x.2)
  let L := Real.log (D:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hD)
  have hU : (∑ p ∈ U, 1/(p:ℝ)) ≤ 8 := by
    apply le_of_mul_le_mul_right _ hL
    rw [sum_mul]
    have hpL (p : ℕ) (hp : p ∈ U) : L ≤ 4*Real.log (p:ℝ) := by
      have h := Real.log_le_log (by exact_mod_cast (Nat.zero_lt_one.trans hD) : (0:ℝ)<D)
        (show (D:ℝ) ≤ (p:ℝ)^4 by exact_mod_cast (mem_filter.mp hp).2.le)
      simpa only [Real.log_pow, Nat.cast_ofNat] using h
    have hh := (sum_le_sum_of_subset_of_nonneg (show U ⊆ Nat.primesLE D from filter_subset ..)
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))).trans
      (CentralSelberg.weighted_harmonic D hD.le)
    calc
      _ ≤ ∑ p ∈ U, 4*(Real.log (p:ℝ)/p) := sum_le_sum (fun p hp => by
        rw [one_div,inv_mul_eq_div, mul_div_assoc']
        exact div_le_div_of_nonneg_right (hpL p hp) (Nat.cast_nonneg p))
      _ = 4*∑ p ∈ U, Real.log (p:ℝ)/p := (mul_sum ..).symm
      _ ≤ 8*L := by change ∑ p ∈ U, Real.log (p:ℝ)/p ≤ 2*L at hh; linarith only [hh]
  let K := 16*Real.log (B:ℝ)/L
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) hL.le
  have hV : (∑ b ∈ V, 1/(b:ℝ)) ≤ 8*K := by
    refine (sum_image_le_of_nonneg (s:=U.sigma Q) (g:=fun x => x.1*x.2)
      (f:=fun b : ℕ => 1/(b:ℝ)) (fun _ _ => by positivity)).trans ?_
    rw [sum_sigma]
    calc
      _ = ∑ p ∈ U, (1/(p:ℝ))*∑ q ∈ Q p, 1/(q:ℝ) := by
        simp only [mul_sum,Nat.cast_mul,one_div,mul_inv_rev,mul_comm]
      _ ≤ ∑ p ∈ U, (1/(p:ℝ))*K := sum_le_sum (fun p _ =>
        mul_le_mul_of_nonneg_left (window_reciprocal D (p*B) B hD hB) (by positivity))
      _ ≤ 8*K := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hU hK
  refine ⟨(aProducts N).product V, ?_, ?_⟩
  · intro t ht p q hp hq hpq hqd hcross hnear
    have hcross' : D < B*p^2 := hcross.trans_le ((Nat.mul_le_mul_left p hnear).trans_eq (by ring))
    have hsq := Nat.pow_lt_pow_left hcross' (by decide : 2 ≠ 0)
    have hfour : D < p^4 := by
      have h : D*D < D*p^4 := calc
        D*D = D^2 := (pow_two _).symm
        _ < (B*p^2)^2 := hsq
        _ = B^2*p^4 := by ring
        _ ≤ D*p^4 := Nat.mul_le_mul_right _ hBD
      exact Nat.lt_of_mul_lt_mul_left h
    have hwin : q ∈ Q p := mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hnear,hq⟩,
      (Nat.mul_lt_mul_of_pos_right hpq (show 0<B by omega)).trans_eq (Nat.mul_comm q B)⟩,
      (hcross.trans_le ((Nat.mul_le_mul_right q hpq.le).trans_eq (pow_two q).symm)).le⟩
    exact mem_product.mpr ⟨original_product_mem ht, mem_image.mpr ⟨⟨p,q⟩,
      mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpq.le.trans hqd,hp⟩,hfour⟩,hwin⟩,rfl⟩⟩
  · rw [product_reciprocal]
    exact (mul_le_mul (a_reciprocal N hN) hV (sum_nonneg (fun _ _ => by positivity)) (by norm_num)).trans_eq
      (by dsimp [K,L,D]; ring)

#print axioms blue_close_multiplier_cover

theorem blue_close_multiplier_cover_negligible (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ P : Finset (ℕ × ℕ),
      (∀ t ∈ switchBox N (blueCut N), ∀ p q : ℕ, p.Prime → q.Prime → p < q →
        q ≤ reverseLevel N → reverseLevel N < p*q → q ≤ p*smallPrimeLimit (reverseLevel N) →
        (t.1*t.2.1,p*q) ∈ P) ∧
      K*(∑ i ∈ P, 1/((i.1:ℝ)*(i.2:ℝ)))*blueSingularScale N ≤ ε*((roughWindow N).card:ℝ) := by
  obtain ⟨c,_,hc,_,hscale⟩ := blue_window_comparable_to_singular_scale
  let δ := ε*c
  have hδ : 0 < δ := mul_pos hε hc
  have hs := Real.tendsto_sqrt_atTop.comp log_level_tendsto
  filter_upwards [hscale,eventually_ge_atTop (2:ℕ),tendsto_level.eventually_ge_atTop 2,
    log_level_tendsto.eventually_ge_atTop 4,hs.eventually_ge_atTop 2,
    hs.eventually_ge_atTop (K*12800/δ)] with N hmass hN hD hL hs2 hsK he
  let D := reverseLevel N
  let L := Real.log (D:ℝ)
  let s := Real.sqrt L
  let B := smallPrimeLimit D
  obtain ⟨_,hBD,hBl⟩ := small_limit_props D hL (by change 2 ≤ D at hD; omega)
  obtain ⟨hB,_,_⟩ := floor_exp_logs hs2
  obtain ⟨P,hmem,hrec⟩ := blue_close_multiplier_cover hN hD (show 2 ≤ B from hB) hBD
  have hLp : 0 < L := Real.log_pos (by exact_mod_cast hD)
  have hsL : s^2 = L := Real.sq_sqrt hLp.le
  change K*12800/δ ≤ s at hsK
  have hKs : K*12800 ≤ δ*s := by simpa only [mul_comm] using (div_le_iff₀ hδ).mp hsK
  have hcoef : K*(12800*Real.log (B:ℝ)/L) ≤ δ := calc
    _ = (K*12800*Real.log (B:ℝ))/L := by ring
    _ ≤ δ := (div_le_iff₀ hLp).mpr (calc
      _ ≤ K*12800*s := mul_le_mul_of_nonneg_left hBl (by positivity)
      _ ≤ (δ*s)*s := mul_le_mul_of_nonneg_right hKs (Real.sqrt_nonneg _)
      _ = δ*L := by rw [mul_assoc, ← pow_two,hsL])
  have hsg : 0 ≤ blueSingularScale N := by
    have hloc : 0 ≤ singularFactor N := by
      apply prod_nonneg
      intro p hp
      have hp' : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    unfold blueSingularScale
    positivity
  exact ⟨P,hmem,(mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hrec hK).trans hcoef) hsg).trans
    (by simpa only [δ,mul_assoc] using mul_le_mul_of_nonneg_left (hmass he).1 hε.le)⟩

#print axioms blue_close_multiplier_cover_negligible

/-- Uniform over the location H of the multiplicative interval (H/B,H].
The original multiplier uv and both reflected primes retain their restrictions. -/
theorem blue_moving_multiplier_cover (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ H : ℕ, ∃ P : Finset (ℕ × ℕ),
      (∀ t ∈ switchBox N (blueCut N), ∀ p q : ℕ, p.Prime → q.Prime → p < q →
        q ≤ reverseLevel N → reverseLevel N < p*q → smallPrimeLimit (reverseLevel N) < p →
        p*q ≤ H → H < lowerProductWidth (reverseLevel N)*(p*q) → (t.1*t.2.1,p*q) ∈ P) ∧
      K*(∑ i ∈ P,1/((i.1:ℝ)*(i.2:ℝ)))*blueSingularScale N ≤ ε*((roughWindow N).card:ℝ) := by
  obtain ⟨c,_,hc,_,hscale⟩ := blue_window_comparable_to_singular_scale
  let δ := ε*c
  have hδ := mul_pos hε hc
  have hv := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp log_level_tendsto)
  filter_upwards [hscale,eventually_ge_atTop (2:ℕ),tendsto_level.eventually_ge_atTop 2,
    hv.eventually_ge_atTop 2,hv.eventually_ge_atTop (6400*K/δ)] with N hm hN hD hv2 hvK he H
  let D := reverseLevel N
  let s := Real.sqrt (Real.log (D:ℝ))
  let v := Real.sqrt s
  let Y := smallPrimeLimit D
  let B := lowerProductWidth D
  change 2 ≤ v at hv2
  change 6400*K/δ ≤ v at hvK
  have hv0 : 0 < v := by linarith only [hv2]
  have hvs : v^2=s := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs2 : 2 ≤ s := by nlinarith only [hvs,hv2,sq_nonneg (v-1)]
  obtain ⟨hY,hYlo,_⟩ := floor_exp_logs hs2
  obtain ⟨hB,_,hBhi⟩ := floor_exp_logs hv2
  change s/2 ≤ Real.log (Y:ℝ) at hYlo
  change Real.log (B:ℝ) ≤ v at hBhi
  have hYp : 0 < Real.log (Y:ℝ) := by linarith only [hs2,hYlo]
  let V := movingProducts D Y B H
  refine ⟨(aProducts N).product V,?_,?_⟩
  · intro t ht p q hp hq hpq hqD hcross hYp' hpqH hH
    have hqH : q ≤ H/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [mul_comm] using hpqH)
    have hHq : H/p < B*q := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [B,mul_assoc,mul_comm,mul_left_comm] using hH)
    have hsquare : D ≤ q^2 := by simpa only [pow_two] using hcross.le.trans (Nat.mul_le_mul_right q hpq.le)
    exact mem_product.mpr ⟨original_product_mem ht,mem_image.mpr ⟨⟨p,q⟩,mem_sigma.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpq.le.trans hqD,hp⟩,hYp'⟩,
       mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqH,hq⟩,hHq⟩,hsquare⟩⟩,rfl⟩⟩
  · have hlow : 32*Real.log (B:ℝ)/Real.log (Y:ℝ) ≤ 64/v := by
      apply (div_le_div_iff₀ hYp hv0).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hBhi hv0.le,hYlo,hvs]
    have hrec := (moving_products_recip D Y B H hD hY hB).trans hlow
    rw [product_reciprocal]
    have hprod := mul_le_mul (a_reciprocal N hN) hrec
      (sum_nonneg (fun b (_ : b ∈ V) => (show 0 ≤ 1/(b:ℝ) by positivity))) (by norm_num)
    have hcoef : K*(100*(64/v)) ≤ δ := by
      rw [show K*(100*(64/v)) = 6400*K/v by ring]
      exact (div_le_iff₀ hv0).mpr (by simpa only [mul_comm] using (div_le_iff₀ hδ).mp hvK)
    have hsg : 0 ≤ blueSingularScale N := by
      have hl : 0 ≤ singularFactor N := by
        apply prod_nonneg
        intro p hp
        have h : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
        exact div_nonneg (by linarith) (by linarith)
      unfold blueSingularScale
      positivity
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hprod hK).trans hcoef) hsg).trans
      (by simpa only [δ,mul_assoc] using mul_le_mul_of_nonneg_left (hm he).1 hε.le)

#print axioms blue_moving_multiplier_cover

/-- A fixed-power interval estimate. Split at Y=B^k. Small p costs log Y/log D
by the crossing condition, and larger p costs log B/log Y by the interval condition. -/
private theorem power_cofactor_cover {D k B H : ℕ} (hk : 2 ≤ k) (hB : 2 ≤ B)
    (hw : B^(k*k) ≤ D) :
    ∃ Q : Finset ℕ, (∀ p q : ℕ, p.Prime → q.Prime → p < q →
      q ≤ D → D < p*q → p*q ≤ H → H < B*(p*q) → p*q ∈ Q) ∧
      (∑ b ∈ Q,1/(b:ℝ)) ≤ 64/(k:ℝ) := by
  let Y := B^k
  have hk0 : 0 < k := by omega
  have hY : 1 < Y := Nat.one_lt_pow (by omega) (by omega)
  have hYD : Y^k ≤ D := by simpa only [Y,pow_mul] using hw
  have hsq : Y^2 ≤ D := (Nat.pow_le_pow_right (by omega) hk).trans hYD
  have hD : 1 < D := (Nat.one_lt_pow (by decide : 2≠0) hY).trans_le hsq
  let U := bProducts D Y
  let V := movingProducts D Y B H
  let f := fun b : ℕ => 1/(b:ℝ)
  refine ⟨U∪V,?_,?_⟩
  · intro p q hp hq hpq hqD hcross hpqH hH
    by_cases hy : p ≤ Y
    · exact mem_union_left _ (mem_image.mpr ⟨⟨p,q⟩,mem_sigma.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hy,hp⟩,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqD,hq⟩,hcross⟩⟩,rfl⟩)
    · have hqH := (Nat.le_div_iff_mul_le hp.pos).mpr (show q*p ≤ H by simpa only [mul_comm] using hpqH)
      have hHq := (Nat.div_lt_iff_lt_mul hp.pos).mpr (show H < (B*q)*p by simpa only [mul_assoc,mul_comm,mul_left_comm] using hH)
      have hsq' : D ≤ q^2 := by simpa only [pow_two] using hcross.le.trans (Nat.mul_le_mul_right q hpq.le)
      exact mem_union_right _ (mem_image.mpr ⟨⟨p,q⟩,mem_sigma.mpr
        ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpq.le.trans hqD,hp⟩,lt_of_not_ge hy⟩,
         mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqH,hq⟩,hHq⟩,hsq'⟩⟩,rfl⟩)
  · have hkp : (0:ℝ) < k := by exact_mod_cast hk0
    have hDp := Real.log_pos (by exact_mod_cast hD : (1:ℝ) < D)
    have hYp := Real.log_pos (by exact_mod_cast hY : (1:ℝ) < Y)
    have hlog := Real.log_le_log (by positivity : (0:ℝ) < (Y:ℝ)^k)
      (show (Y:ℝ)^k ≤ D by exact_mod_cast hYD)
    rw [Real.log_pow] at hlog
    have hu : (∑ b ∈ U,f b) ≤ 32/(k:ℝ) := (b_reciprocal D Y hD hY.le hsq).trans
      ((div_le_div_iff₀ hDp hkp).mpr (by linarith only [mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 32)]))
    have hYlog : Real.log (Y:ℝ) = (k:ℝ)*Real.log (B:ℝ) := by simp only [Y,Nat.cast_pow,Real.log_pow]
    have hv : (∑ b ∈ V,f b) ≤ 32/(k:ℝ) := (moving_products_recip D Y B H hD hY hB).trans
      ((div_le_div_iff₀ hYp hkp).mpr (by rw [hYlog]; exact le_of_eq (by ring)))
    have huveq : (∑ b ∈ U∪V,f b)+(∑ b ∈ U∩V,f b) = (∑ b ∈ U,f b)+(∑ b ∈ V,f b) := sum_union_inter
    have hn : 0 ≤ ∑ b ∈ U∩V,f b := sum_nonneg (fun b _ => by dsimp [f]; positivity)
    change (∑ b ∈ U∪V,f b) ≤ 64/(k:ℝ)
    calc
      _ ≤ (∑ b ∈ U,f b)+(∑ b ∈ V,f b) := by linarith only [huveq,hn]
      _ ≤ 32/(k:ℝ)+32/(k:ℝ) := add_le_add hu hv
      _ = _ := by ring

/-- Each original multiplier a=uv can choose its own window endpoint H(a). -/
theorem blue_row_power_window_cover {N k B : ℕ} (H : ℕ → ℕ)
    (hN : 1 < N) (hk : 2 ≤ k) (hB : 2 ≤ B) (hw : B^(k*k) ≤ reverseLevel N) :
    ∃ P : Finset (ℕ × ℕ),
      (∀ t ∈ switchBox N (blueCut N), ∀ p q : ℕ, p.Prime → q.Prime → p < q →
        q ≤ reverseLevel N → reverseLevel N < p*q → p*q ≤ H (t.1*t.2.1) →
        H (t.1*t.2.1) < B*(p*q) → (t.1*t.2.1,p*q) ∈ P) ∧
      (∑ i ∈ P,1/((i.1:ℝ)*(i.2:ℝ))) ≤ 6400/(k:ℝ) := by
  classical
  choose Q hmem hrec using fun a : ℕ => power_cofactor_cover (H:=H a) hk hB hw
  let A := aProducts N
  let pair := fun x : (a : ℕ) × ℕ => (x.1,x.2)
  let f := fun i : ℕ × ℕ => 1/((i.1:ℝ)*(i.2:ℝ))
  refine ⟨(A.sigma Q).image pair,?_,?_⟩
  · intro t ht p q hp hq hlt hqD hcross h₁ h₂
    exact mem_image.mpr ⟨⟨t.1*t.2.1,p*q⟩,mem_sigma.mpr
      ⟨original_product_mem ht,hmem _ p q hp hq hlt hqD hcross h₁ h₂⟩,rfl⟩
  · refine (sum_image_le_of_nonneg (s:=A.sigma Q) (g:=pair) (f:=f) (fun i _ => by dsimp [f]; positivity)).trans ?_
    rw [sum_sigma]
    calc
      _ = ∑ a ∈ A,(1/(a:ℝ))*(∑ b ∈ Q a,1/(b:ℝ)) := by
        simp only [pair,f,mul_sum,one_div,mul_inv_rev,mul_comm]
      _ ≤ ∑ a ∈ A,(1/(a:ℝ))*(64/(k:ℝ)) :=
        sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hrec a) (by positivity))
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right (a_reciprocal N hN) (by positivity : (0:ℝ) ≤ 64/k)).trans_eq (by ring)

theorem blue_power_window_cover {N k B H : ℕ} (hN : 1 < N) (hk : 2 ≤ k) (hB : 2 ≤ B)
    (hw : B^(k*k) ≤ reverseLevel N) :
    ∃ P : Finset (ℕ × ℕ),
      (∀ t ∈ switchBox N (blueCut N), ∀ p q : ℕ, p.Prime → q.Prime → p < q →
        q ≤ reverseLevel N → reverseLevel N < p*q → p*q ≤ H → H < B*(p*q) →
        (t.1*t.2.1,p*q) ∈ P) ∧
      (∑ i ∈ P,1/((i.1:ℝ)*(i.2:ℝ))) ≤ 6400/(k:ℝ) :=
  blue_row_power_window_cover (fun _ => H) hN hk hB hw

#print axioms blue_power_window_cover
#print axioms blue_row_power_window_cover

end RoughFifthSwitch
