import RoughFifthBlueTwoVisible

open Finset Filter
namespace RoughFifthSwitch

private noncomputable def visibleKey (N : ℕ) (t : Triple) :=
  smallPrimeProduct (reflected N t) (reverseLevel N)

theorem visible_product_dvd (n D : ℕ) : smallPrimeProduct n D ∣ n :=
  (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

/-- The full two-visible population whose multiplier exceeds the quarter level. -/
noncomputable def twoVisibleCrossings (N : ℕ) (S : Finset Triple) : Finset Triple := by
  classical
  exact S.filter fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ reverseLevel N ∧
    reverseLevel N < p*q ∧ visibleKey N t = p*q

private theorem quarter_tends : Tendsto reverseLevel atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))

private theorem scale_nonneg (N : ℕ) : 0 ≤ blueSingularScale N := by
  have hs : 0 ≤ singularFactor N := by
    apply prod_nonneg
    intro p hp
    have hh : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  unfold blueSingularScale
  positivity

/-- The constant is uniform in the original subset and the factorization of n/(pq). -/
theorem blue_two_visible_population_bound :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ S ⊆ switchBox N (blueCut N),
      ((twoVisibleCrossings N S).card:ℝ) ≤ (16*1152*16402*28800)*blueSingularScale N := by
  classical
  filter_upwards [two_visible_sector_card, eventually_ge_atTop (2:ℕ),
    quarter_tends.eventually_ge_atTop 2] with N hsector hN hD he S hS
  obtain ⟨P,hcover,hrec⟩ := blue_all_multiplier_cover hN hD
  have h := hsector he (twoVisibleCrossings N S) ((filter_subset ..).trans hS) P (by
    intro t ht
    obtain ⟨ht,p,q,hp,hq,hpq,hqD,hcross,hr⟩ := mem_filter.mp ht
    exact ⟨p,q,hp,hq,hpq,hqD,hr,hcover t (hS ht) p q hp hq hpq hqD hcross⟩)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrec (by norm_num)) (scale_nonneg N))

/-- Group actual original rows by the visible multiplier. -/
noncomputable def twoVisibleCountMass (N : ℕ) (S : Finset Triple) : ℝ := by
  classical
  let T := twoVisibleCrossings N S
  exact ∑ b ∈ T.image (visibleKey N),
    ((T.filter (fun t => visibleKey N t = b)).card:ℝ)*(1-Real.log (b:ℝ)/Real.log (N:ℝ))

private theorem count_mass_flat (N : ℕ) (S : Finset Triple) :
    twoVisibleCountMass N S =
      ∑ t ∈ twoVisibleCrossings N S, (1-Real.log (visibleKey N t:ℝ)/Real.log (N:ℝ)) := by
  classical
  let T := twoVisibleCrossings N S
  have hm (t : Triple) (ht : t ∈ T) : visibleKey N t ∈ T.image (visibleKey N) :=
    mem_image_of_mem _ ht
  simpa only [twoVisibleCountMass,T,sum_const,nsmul_eq_mul] using
    sum_fiberwise_of_maps_to' hm (fun b : ℕ => 1-Real.log (b:ℝ)/Real.log (N:ℝ))

private theorem row_error {N : ℕ} {S : Finset Triple} (hS : S ⊆ switchBox N (blueCut N))
    {t : Triple} (ht : t ∈ twoVisibleCrossings N S) :
    let e := 1-Real.log (visibleKey N t:ℝ)/Real.log (N:ℝ) -
      reverseTailRow (reflected N t) (reverseLevel N)
    0 ≤ e ∧ e ≤ Real.log 3/Real.log (N:ℝ) := by
  classical
  obtain ⟨htS,p,q,hp,hq,hpq,hqD,hcross,hr⟩ := mem_filter.mp ht
  let n := reflected N t
  let b := p*q
  have hb : 1 < b := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.pos)
  have hc := (mem_filter.mp (hS htS)).2.2.2.2.2.2
  change 3*(t.1*t.2.1)*t.2.2 < 2*N at hc
  have hwin : N < 3*n := by
    have : 3*product t < 2*N := by simpa only [product,mul_assoc] using hc
    dsimp only [n,reflected]; omega
  have hn0 : 0 < n := by omega
  have hnN : n ≤ N := Nat.sub_le .. 
  change visibleKey N t = b at hr
  have hd : b ∣ n := by
    rw [← hr]
    exact visible_product_dvd n (reverseLevel N)
  have hbn := Nat.le_of_dvd hn0 hd
  have hn := hb.trans_le hbn
  have hrow := long_divisor_row_two_primes hn hp hq hpq.ne (hpq.le.trans hqD) hqD hcross hr
  change reverseTailRow n (reverseLevel N) = Real.log (n/b:ℕ)/Real.log (n:ℝ) at hrow
  have hk : 0 < n/b := Nat.div_pos hbn (Nat.zero_lt_one.trans hb)
  have hprod := Nat.div_mul_cancel hd
  have hbp : (0:ℝ) < b := by exact_mod_cast (Nat.zero_lt_one.trans hb)
  have hnp : (0:ℝ) < n := by exact_mod_cast hn0
  let L := Real.log (N:ℝ)
  let l := Real.log (n:ℝ)
  let u := Real.log (b:ℝ)
  have hl : 0 < l := Real.log_pos (by exact_mod_cast hn)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hn.trans_le hnN)
  have hull : u ≤ l := Real.log_le_log hbp (by exact_mod_cast hbn)
  have hlL : l ≤ L := Real.log_le_log hnp (by exact_mod_cast hnN)
  have hgap : L-l ≤ Real.log 3 := by
    have h := Real.log_le_log (hnp.trans_le (by exact_mod_cast hnN) : (0:ℝ)<N)
      (show (N:ℝ) ≤ 3*(n:ℝ) by exact_mod_cast hwin.le)
    rw [Real.log_mul (by norm_num) hnp.ne'] at h
    change L ≤ _ + l at h
    linarith only [h]
  have hs : Real.log ((n/b:ℕ):ℝ) + u = l := by
    rw [← Real.log_mul (by exact_mod_cast hk.ne') hbp.ne']
    exact congrArg Real.log (show ((n/b:ℕ):ℝ)*(b:ℝ) = n by exact_mod_cast hprod)
  have hid : (1-u/L-Real.log ((n/b:ℕ):ℝ)/l)*(L*l) = u*(L-l) := by
    field_simp [hl.ne',hL.ne']
    linear_combination -L*hs
  dsimp only
  rw [hr,hrow]
  change 0 ≤ 1-u/L-Real.log ((n/b:ℕ):ℝ)/l ∧ _ ≤ Real.log 3/L
  constructor
  · exact nonneg_of_mul_nonneg_left (hid.ge.trans' (mul_nonneg (Real.log_natCast_nonneg b)
      (sub_nonneg.mpr hlL))) (mul_pos hL hl)
  · apply le_of_mul_le_mul_right _ (mul_pos hL hl)
    rw [hid]
    calc
      _ ≤ l*Real.log 3 := mul_le_mul hull hgap (sub_nonneg.mpr hlL) hl.le
      _ = _ := by field_simp [hL.ne']

/-- A quantitative error bound before passing to the official window normalization. -/
theorem two_visible_mass_discrepancy {N : ℕ} {S : Finset Triple}
    (hS : S ⊆ switchBox N (blueCut N)) :
    let T := twoVisibleCrossings N S
    let e := twoVisibleCountMass N S - ∑ t ∈ T, reverseTailRow (reflected N t) (reverseLevel N)
    0 ≤ e ∧ e ≤ (T.card:ℝ)*(Real.log 3/Real.log (N:ℝ)) := by
  classical
  dsimp only
  rw [count_mass_flat,← sum_sub_distrib]
  refine ⟨sum_nonneg (fun t ht => (row_error hS ht).1),?_⟩
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=twoVisibleCrossings N S)
    (fun t ht => (row_error hS ht).2)

theorem blue_two_visible_count_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ S ⊆ switchBox N (blueCut N),
      let T := twoVisibleCrossings N S
      twoVisibleCountMass N S - ∑ t ∈ T, reverseTailRow (reflected N t) (reverseLevel N)
        ≤ ε*((roughWindow N).card:ℝ) := by
  obtain ⟨c,_,hc,_,hscale⟩ := blue_window_comparable_to_singular_scale
  let K : ℝ := 16*1152*16402*28800
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [blue_two_visible_population_bound,hscale,eventually_ge_atTop (2:ℕ),
    ht.eventually_ge_atTop (K*Real.log 3/(ε*c))] with N hpop hw hN hL he S hS
  let L := Real.log (N:ℝ)
  have hl : 0 < L := Real.log_pos (by exact_mod_cast hN)
  change K*Real.log 3/(ε*c) ≤ L at hL
  have hcoef : K*(Real.log 3/L) ≤ ε*c := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hl).mpr (by linarith only [(div_le_iff₀ (mul_pos hε hc)).mp hL])
  have hn : 0 ≤ Real.log 3/L := div_nonneg (Real.log_nonneg (by norm_num)) hl.le
  calc
    _ ≤ _ := (two_visible_mass_discrepancy hS).2
    _ ≤ (K*blueSingularScale N)*(Real.log 3/L) := mul_le_mul_of_nonneg_right (hpop he S hS) hn
    _ = (K*(Real.log 3/L))*blueSingularScale N := by ring
    _ ≤ (ε*c)*blueSingularScale N := mul_le_mul_of_nonneg_right hcoef (scale_nonneg N)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw he).1 hε.le

#print axioms blue_two_visible_population_bound
#print axioms two_visible_mass_discrepancy
#print axioms blue_two_visible_count_error

/-- Keep the full two-visible population, the rough negative count, and the
remaining signed rows on the same original set. -/
noncomputable def visibleCountBalance (N : ℕ) (S : Finset Triple) : ℝ :=
  let U := S \ twoVisibleCrossings N S
  let V := roughNegativeRows N U
  twoVisibleCountMass N S - (V.card:ℝ) +
    ∑ t ∈ U \ V, reverseTailRow (reflected N t) (reverseLevel N)

private theorem balance_error_identity {N : ℕ} (hD : 1 ≤ reverseLevel N) (S : Finset Triple) :
    let F := fun t => reverseTailRow (reflected N t) (reverseLevel N)
    visibleCountBalance N S - ∑ t ∈ S,F t =
      twoVisibleCountMass N S - ∑ t ∈ twoVisibleCrossings N S,F t := by
  classical
  let T := twoVisibleCrossings N S
  let U := S \ T
  let V := roughNegativeRows N U
  let F := fun t => reverseTailRow (reflected N t) (reverseLevel N)
  have hT : (∑ t ∈ U,F t) + ∑ t ∈ T,F t = ∑ t ∈ S,F t := sum_sdiff (filter_subset ..)
  have hV : (∑ t ∈ U \ V,F t) + ∑ t ∈ V,F t = ∑ t ∈ U,F t := sum_sdiff (filter_subset ..)
  have hneg : ∑ t ∈ V,F t = -(V.card:ℝ) := calc
    _ = ∑ _ ∈ V, (-1:ℝ) := sum_congr rfl (fun t ht => by
      obtain ⟨_,hn,hr,hpow⟩ := mem_filter.mp ht
      exact rough_non_prime_power_weight hn hD hr hpow)
    _ = _ := by simp
  change (twoVisibleCountMass N S-(V.card:ℝ)+∑ t ∈ U \ V,F t) - ∑ t ∈ S,F t =
    twoVisibleCountMass N S - ∑ t ∈ T,F t
  linarith only [hT,hV,hneg]

theorem blue_frozen_iff_visible_count_balance :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      visibleCountBalance N (afterSmallTwoVisible N) ≤ ε*((roughWindow N).card:ℝ) := by
  apply blue_frozen_iff_after_small_two_visible.trans
  let S := afterSmallTwoVisible
  have hS (N) : S N ⊆ switchBox N (blueCut N) :=
    sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset)))
  constructor
  · intro h ε hε
    filter_upwards [h (ε/2) (half_pos hε), blue_two_visible_count_error (ε/2) (half_pos hε),
      quarter_tends.eventually_ge_atTop 1] with N hw herr hD he
    linarith only [hw he,herr he (S N) (hS N),balance_error_identity hD (S N)]
  · intro h ε hε
    filter_upwards [h ε hε,quarter_tends.eventually_ge_atTop 1] with N hw hD he
    linarith only [hw he,(two_visible_mass_discrepancy (hS N)).1,balance_error_identity hD (S N)]

#print axioms blue_frozen_iff_visible_count_balance

end RoughFifthSwitch
