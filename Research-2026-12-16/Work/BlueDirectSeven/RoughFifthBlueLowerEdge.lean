import RoughFifthMangoldt
import Mathlib.NumberTheory.Chebyshev

open Finset Filter

namespace RoughFifthSwitch

noncomputable def fifthCutoff (N : ℕ) : ℕ := Nat.nthRoot 5 N + 1

private def primesBetween (k T : ℕ) : Finset ℕ :=
  (Nat.primesLE T).filter (fun p => k ≤ p)

private theorem primesBetween_card_mul_log_le (k T : ℕ) (hk : 0 < k) :
    ((primesBetween k T).card : ℝ) * Real.log (k : ℝ) ≤ Real.log 4 * (T : ℝ) := by
  calc
    _ = ∑ p ∈ primesBetween k T, Real.log (k : ℝ) := by simp
    _ ≤ ∑ p ∈ primesBetween k T, Real.log (p : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast (mem_filter.mp hp).2)
    _ ≤ ∑ p ∈ Nat.primesLE T, Real.log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Chebyshev.theta (T : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log T).symm
    _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by positivity)

/-- Count the triples where both smallest primes are within a fixed
multiplicative range of the fifth-root threshold. -/
theorem bounded_first_product_box_card (N C : ℕ) (cut : ℕ → ℕ → Prop)
    (hk : 1 < fifthCutoff N) (hrough : ∀ u a, cut u a → N < u^5)
    (hsmall : ∀ u a, cut u a → a ≤ C * (fifthCutoff N)^2) :
    ((switchBox N cut).card : ℝ) ≤
      (Real.log 4)^3 * (C : ℝ)^2 * (fifthCutoff N : ℝ)^5 /
        (Real.log (fifthCutoff N : ℝ))^3 := by
  classical
  let k := fifthCutoff N
  let P := primesBetween k (C*k)
  let Q := primesBetween k (k^3)
  have hk0 : 0 < k := (Nat.zero_lt_one.trans hk)
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  have hsub : switchBox N cut ⊆ P.product (P.product Q) := by
    rintro ⟨u,v,w⟩ ht
    obtain ⟨hp, huv, hvw, hc, _, hlow, hhigh⟩ := mem_filter.mp ht
    obtain ⟨hu, hvwP⟩ := mem_product.mp hp
    obtain ⟨hv, hw⟩ := mem_product.mp hvwP
    have hU : N < u^5 := hrough _ _ hc
    have hku : k ≤ u := Nat.succ_le_of_lt ((Nat.nthRoot_lt_iff (by decide : 5 ≠ 0)).mpr hU)
    have hkv : k ≤ v := hku.trans huv.le
    have hkw : k ≤ w := hkv.trans hvw.le
    have hvB : v ≤ C*k := by
      have h := (Nat.mul_le_mul_right v hku).trans (hsmall _ _ hc)
      apply Nat.le_of_mul_le_mul_left _ hk0
      calc
        k*v ≤ C*k^2 := h
        _ = k*(C*k) := by ring
    have ha : 0 < u*v := Nat.mul_pos (hk0.trans_le hku) (hk0.trans_le hkv)
    have hrow : w ∈ rowIntegers N (u*v) := by
      rw [rowIntegers, mem_Icc, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by positivity : 0 < 3*(u*v)),
        Nat.le_div_iff_mul_le (by positivity : 0 < 3*(u*v))]
      rw [Nat.mul_comm w (3*(u*v))]
      change 3*(u*v)*w < 2*N at hhigh
      exact ⟨hlow, by omega⟩
    have hwB : w ≤ k^3 := rowIntegers_thirdFactorBound huv.le hU hrow
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨huv.le.trans hvB,
      (mem_filter.mp hu).2⟩, hku⟩, mem_product.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hvB, (mem_filter.mp hv).2⟩, hkv⟩,
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hwB, (mem_filter.mp hw).2⟩, hkw⟩⟩⟩
  have hp : (P.card : ℝ) ≤ Real.log 4 * ((C : ℝ)*(k : ℝ)) / Real.log (k : ℝ) := by
    apply (le_div_iff₀ hlog).mpr
    exact_mod_cast primesBetween_card_mul_log_le k (C*k) hk0
  have hq : (Q.card : ℝ) ≤ Real.log 4 * (k : ℝ)^3 / Real.log (k : ℝ) := by
    apply (le_div_iff₀ hlog).mpr
    exact_mod_cast primesBetween_card_mul_log_le k (k^3) hk0
  calc
    _ ≤ ((P.product (P.product Q)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = (P.card : ℝ)^2 * (Q.card : ℝ) := by
      change (#(P ×ˢ (P ×ˢ Q)) : ℝ) = _
      rw [Finset.card_product, Finset.card_product]
      push_cast
      ring
    _ ≤ (Real.log 4 * ((C : ℝ)*(k : ℝ)) / Real.log (k : ℝ))^2 *
        (Real.log 4 * (k : ℝ)^3 / Real.log (k : ℝ)) := by gcongr
    _ = _ := by change _ = (Real.log 4)^3 * (C : ℝ)^2 * (k : ℝ)^5 / (Real.log (k : ℝ))^3; ring

/-- The bounded product-ratio part of the Blue box contributes
o(N / log² N), even if every reflected point is counted. -/
theorem blue_bounded_ratio_eventually_le (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((switchBox N (fun u a =>
      blueCut N u a ∧ a ≤ C * (fifthCutoff N)^2)).card : ℝ) ≤
      ε * ((N : ℝ) / (Real.log (N : ℝ))^2) := by
  let K := 4000 * (Real.log 4)^3 * (C : ℝ)^2
  have hlogs : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (32 : ℕ), hlogs.eventually_ge_atTop (K/ε)] with N hN hL
  let r := Nat.nthRoot 5 N
  let k := fifthCutoff N
  have hkR : k = r + 1 := rfl
  have hNk : N < k^5 := Nat.lt_pow_nthRoot_add_one (by decide) N
  have hR : r^5 ≤ N := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hk : 1 < k := by
    by_contra! h
    have hp : k^5 ≤ 1 := by simpa using Nat.pow_le_pow_left h 5
    exact (not_lt_of_ge (hp.trans (by omega : 1 ≤ N))) hNk
  have hk32 : k^5 ≤ 32*N := by
    have hkR' : k ≤ 2*r := by omega
    calc
      _ ≤ (2*r)^5 := Nat.pow_le_pow_left hkR' 5
      _ = 32*r^5 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 32 hR
  have hNL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hkL : Real.log (N : ℝ) / 5 ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
      (show (N : ℝ) ≤ (k : ℝ)^5 by exact_mod_cast hNk.le)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h]
  have hBound := bounded_first_product_box_card N C
    (fun u a => blueCut N u a ∧ a ≤ C * (fifthCutoff N)^2) hk
    (fun _ _ h => h.1.1) (fun _ _ h => h.2)
  have h32 : (k : ℝ)^5 ≤ 32*(N : ℝ) := by exact_mod_cast hk32
  have hK : K / Real.log (N : ℝ) ≤ ε := by
    exact (div_le_iff₀ hNL).mpr (by
      have h := (div_le_iff₀ hε).mp hL
      linarith)
  calc
    _ ≤ (Real.log 4)^3 * (C : ℝ)^2 * (k : ℝ)^5 / (Real.log (k : ℝ))^3 := hBound
    _ ≤ (Real.log 4)^3 * (C : ℝ)^2 * (32*(N : ℝ)) / (Real.log (N : ℝ)/5)^3 := by gcongr
    _ = (K / Real.log (N : ℝ)) * ((N : ℝ) / (Real.log (N : ℝ))^2) := by dsimp [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)

#print axioms bounded_first_product_box_card
#print axioms blue_bounded_ratio_eventually_le


/-- The same negligible bound applies to the signed contribution, since
the singular-series term is nonnegative. -/
theorem blue_bounded_ratio_signed_eventually_le (C : ℕ) (C₂ ε : ℝ)
    (hC₂ : 0 ≤ C₂) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∑ t ∈ switchBox N (fun u a => blueCut N u a ∧ a ≤ C * (fifthCutoff N)^2),
        (primeIndicator (reflected N t) -
          2*C₂*singularFactor (t.1*t.2.1*N) / Real.log (reflected N t : ℝ))) ≤
      ε * ((N : ℝ) / (Real.log (N : ℝ))^2) := by
  filter_upwards [blue_bounded_ratio_eventually_le C ε hε] with N hN
  refine le_trans ?_ hN
  let B := switchBox N (fun u a => blueCut N u a ∧ a ≤ C * (fifthCutoff N)^2)
  have hCard : (∑ _ ∈ B, (1 : ℝ)) = (B.card : ℝ) := by simp
  change _ ≤ (B.card : ℝ)
  rw [← hCard]
  apply sum_le_sum
  intro t _
  have hS : 0 ≤ singularFactor (t.1*t.2.1*N) := by
    unfold singularFactor
    apply prod_nonneg
    intro p hp
    have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  have hmain : 0 ≤ 2*C₂*singularFactor (t.1*t.2.1*N) /
      Real.log (reflected N t : ℝ) :=
    div_nonneg (by positivity) (Real.log_natCast_nonneg _)
  exact (sub_le_self _ hmain).trans (by unfold primeIndicator; split <;> norm_num)

#print axioms blue_bounded_ratio_signed_eventually_le


/-- The Blue cutoff splits exactly into the bounded-ratio part and its
complement for any summand on the original triples. -/
theorem blue_split_at_ratio (N C : ℕ) (F : Triple → ℝ) :
    (∑ t ∈ switchBox N (blueCut N), F t) =
      (∑ t ∈ switchBox N (fun u a => blueCut N u a ∧ a ≤ C*(fifthCutoff N)^2), F t) +
      (∑ t ∈ switchBox N (fun u a => blueCut N u a ∧ C*(fifthCutoff N)^2 < a), F t) := by
  classical
  let B := switchBox N (blueCut N)
  let small := fun t : Triple => t.1*t.2.1 ≤ C*(fifthCutoff N)^2
  have hsmall : B.filter small =
      switchBox N (fun u a => blueCut N u a ∧ a ≤ C*(fifthCutoff N)^2) := by
    ext t
    simp only [B, small, switchBox, mem_filter]
    tauto
  have hlarge : B.filter (fun t => ¬small t) =
      switchBox N (fun u a => blueCut N u a ∧ C*(fifthCutoff N)^2 < a) := by
    ext t
    simp only [B, small, switchBox, mem_filter, not_le]
    tauto
  rw [← hsmall, ← hlarge]
  exact (sum_filter_add_sum_filter_not B small F).symm

noncomputable def blueSignedWeight (C₂ : ℝ) (N : ℕ) (t : Triple) : ℝ :=
  primeIndicator (reflected N t) -
    2*C₂*singularFactor (t.1*t.2.1*N) / Real.log (reflected N t : ℝ)

/-- A single signed bound on the larger-ratio sector completes the
Blue cutoff on the original rough-prime mass scale. -/
theorem blue_above_fixed_ratio_suffices (C : ℕ) (C₂ : ℝ) (hC₂ : 0 ≤ C₂)
    (hmass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
      c*(N : ℝ) ≤ ((roughWindow N).card : ℝ)*(Real.log (N : ℝ))^2)
    (hLarge : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (fun u a => blueCut N u a ∧ C*(fifthCutoff N)^2 < a),
        blueSignedWeight C₂ N t) ≤ ε * ((roughWindow N).card : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (blueCut N), blueSignedWeight C₂ N t) ≤
        ε * ((roughWindow N).card : ℝ) := by
  intro ε hε
  obtain ⟨c, hc, hM⟩ := hmass
  have hHalf : 0 < ε / 2 := by linarith
  filter_upwards [hM, hLarge (ε/2) hHalf, eventually_ge_atTop (32 : ℕ),
    blue_bounded_ratio_signed_eventually_le C C₂ ((ε/2)*c) hC₂ (mul_pos hHalf hc)]
    with N hM hLarge hN hSmall
  intro hEven
  rw [blue_split_at_ratio _ C]
  have hLog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hScale : ((ε/2)*c) * ((N : ℝ) / (Real.log (N : ℝ))^2) ≤
      (ε/2) * ((roughWindow N).card : ℝ) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hLog)).mpr
    have h := mul_le_mul_of_nonneg_left (hM hEven) hHalf.le
    linarith only [h]
  have hSmall' := hSmall.trans hScale
  change (∑ t ∈ switchBox N (fun u a => blueCut N u a ∧ a ≤ C*(fifthCutoff N)^2),
    blueSignedWeight C₂ N t) ≤ (ε/2) * ((roughWindow N).card : ℝ) at hSmall'
  linarith only [hSmall', hLarge hEven]

#print axioms blue_split_at_ratio
#print axioms blue_above_fixed_ratio_suffices


/-- A constant-factor corner of Red A near the square-root product
boundary has a negligible number of triples. -/
theorem red_upper_product_corner_eventually_le (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let R := Nat.nthRoot 4 N + 1
      ((switchBox N (fun u a => redCut N u a ∧ R^2 ≤ C*a)).filter
        (fun t => t.2.1 ≤ C*R)).card ≤ ε * ((N : ℝ) / (Real.log (N : ℝ))^2) := by
  let K := 2000 * (Real.log 4)^3 * (C : ℝ)^3
  have hlogs : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (32 : ℕ), hlogs.eventually_ge_atTop (K/ε)] with N hN hL
  classical
  let r := Nat.nthRoot 4 N
  let R := r + 1
  let k := fifthCutoff N
  let B := (switchBox N (fun u a => redCut N u a ∧ R^2 ≤ C*a)).filter
    (fun t => t.2.1 ≤ C*R)
  change (B.card : ℝ) ≤ _
  have hNR : N < R^4 := Nat.lt_pow_nthRoot_add_one (by decide) N
  have hNk : N < k^5 := Nat.lt_pow_nthRoot_add_one (by decide) N
  have hk : 1 < k := by
    by_contra! h
    have hp : k^5 ≤ 1 := by simpa using Nat.pow_le_pow_left h 5
    exact (not_lt_of_ge (hp.trans (by omega : 1 ≤ N))) hNk
  have hR : 1 < R := by
    by_contra! h
    have hp : R^4 ≤ 1 := by simpa using Nat.pow_le_pow_left h 4
    exact (not_lt_of_ge (hp.trans (by omega : 1 ≤ N))) hNR
  have hR16 : R^4 ≤ 16*N := calc
    _ ≤ (2*r)^4 := Nat.pow_le_pow_left (by dsimp [R]; dsimp [R] at hR; omega) 4
    _ = 16*r^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 16 (Nat.pow_nthRoot_le (Or.inl (by decide)))
  have hNL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hLog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  have hkL : Real.log (N : ℝ) / 5 ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
      (show (N : ℝ) ≤ (k : ℝ)^5 by exact_mod_cast hNk.le)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h]
  have hK : K / Real.log (N : ℝ) ≤ ε := by
    exact (div_le_iff₀ hNL).mpr (by
      have h := (div_le_iff₀ hε).mp hL
      linarith)
  let P := primesBetween k (C*R)
  let Q := primesBetween k (C*R^2)
  have hsub : B ⊆ P.product (P.product Q) := by
    rintro ⟨u,v,w⟩ ht
    obtain ⟨hbox, hvB⟩ := mem_filter.mp ht
    simp only [switchBox, mem_filter] at hbox
    obtain ⟨hp, huv, hvw, ⟨hc, hA⟩, _, _, hhigh⟩ := hbox
    obtain ⟨hu, hvwP⟩ := mem_product.mp hp
    obtain ⟨hv, hw⟩ := mem_product.mp hvwP
    have hU : N < u^5 := rough_red_cutoff ((by decide : 1 ≤ 32).trans hN) hc.1
    have hku : k ≤ u := Nat.succ_le_of_lt ((Nat.nthRoot_lt_iff (by decide : 5 ≠ 0)).mpr hU)
    have hkv : k ≤ v := hku.trans huv.le
    have hkw : k ≤ w := hkv.trans hvw.le
    change v ≤ C*R at hvB
    change R^2 ≤ C*(u*v) at hA
    change 3*(u*v)*w < 2*N at hhigh
    have haw : (u*v)*w ≤ N := by rw [Nat.mul_assoc] at hhigh; omega
    have hwB : w ≤ C*R^2 := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.zero_lt_one.trans hR) 2)
      calc
        R^2*w ≤ (C*(u*v))*w := Nat.mul_le_mul_right w hA
        _ = C*((u*v)*w) := Nat.mul_assoc ..
        _ ≤ C*(R^4) := Nat.mul_le_mul_left C (haw.trans hNR.le)
        _ = R^2*(C*R^2) := by ring
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨huv.le.trans hvB,
      (mem_filter.mp hu).2⟩, hku⟩, mem_product.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hvB, (mem_filter.mp hv).2⟩, hkv⟩,
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hwB, (mem_filter.mp hw).2⟩, hkw⟩⟩⟩
  have hp : (P.card : ℝ) ≤ Real.log 4 * ((C : ℝ)*(R : ℝ)) / Real.log (k : ℝ) := by
    apply (le_div_iff₀ hLog).mpr
    exact_mod_cast primesBetween_card_mul_log_le k (C*R) (Nat.zero_lt_one.trans hk)
  have hq : (Q.card : ℝ) ≤ Real.log 4 * ((C : ℝ)*(R : ℝ)^2) / Real.log (k : ℝ) := by
    apply (le_div_iff₀ hLog).mpr
    exact_mod_cast primesBetween_card_mul_log_le k (C*R^2) (Nat.zero_lt_one.trans hk)
  have h16 : (R : ℝ)^4 ≤ 16*(N : ℝ) := by exact_mod_cast hR16
  calc
    _ ≤ ((P.product (P.product Q)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = (P.card : ℝ)^2 * (Q.card : ℝ) := by
      change (#(P ×ˢ (P ×ˢ Q)) : ℝ) = _
      rw [Finset.card_product, Finset.card_product]
      push_cast
      ring
    _ ≤ (Real.log 4 * ((C : ℝ)*(R : ℝ)) / Real.log (k : ℝ))^2 *
        (Real.log 4 * ((C : ℝ)*(R : ℝ)^2) / Real.log (k : ℝ)) := by gcongr
    _ = (Real.log 4)^3 * (C : ℝ)^3 * (R : ℝ)^4 / (Real.log (k : ℝ))^3 := by ring
    _ ≤ (Real.log 4)^3 * (C : ℝ)^3 * (16*(N : ℝ)) / (Real.log (N : ℝ)/5)^3 := by gcongr
    _ = (K / Real.log (N : ℝ)) * ((N : ℝ) / (Real.log (N : ℝ))^2) := by dsimp [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)

#print axioms red_upper_product_corner_eventually_le

end RoughFifthSwitch

