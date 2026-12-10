import RoughFifthBluePairedActual

open Finset Filter

namespace RoughFifthSwitch

noncomputable def adjustedBlueLong (N Y : ℕ) (c : ℕ × ℕ → ℕ → ℝ) : ℝ :=
  ∑ uv ∈ switchPairs N (blueCut N), ∑ w ∈ rowPrimes N (uv.1*uv.2),
    let n := N-uv.1*uv.2*w
    (1-∑ p ∈ (Nat.primesLE Y).filter (· ∣ n), c uv p)*reverseTailRow n (reverseLevel N)

private theorem row_adjustment (N Y : ℕ) (uv : ℕ × ℕ) (c : ℕ × ℕ → ℕ → ℝ) :
    let a := uv.1*uv.2
    let I := rowPrimes N a
    let F := fun w => reverseTailRow (N-a*w) (reverseLevel N)
    (∑ w ∈ I, F w) -
      (∑ w ∈ I, (1-∑ p ∈ (Nat.primesLE Y).filter (· ∣ N-a*w),c uv p)*F w) =
      ∑ p ∈ Nat.primesLE Y, c uv p * ∑ w ∈ I.filter (fun w => p ∣ N-a*w), F w := by
  dsimp only
  rw [← sum_sub_distrib]
  simp_rw [sum_filter,mul_sum]
  rw [sum_comm (s:=Nat.primesLE Y)]
  apply sum_congr rfl
  intro w _
  rw [sub_mul,one_mul,sub_sub_cancel,sum_mul]
  apply sum_congr rfl
  intro p _
  split <;> simp

/-- A single formula handles repeated small prime factors, including all
intersections, using their actual additive weight. -/
theorem blue_adjusted_long_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Y : ℕ, (Y:ℝ) ≤ (N:ℝ)^(1/100:ℝ) →
      ∀ c : ℕ × ℕ → ℕ → ℝ, (∀ uv ∈ switchPairs N (blueCut N), ∀ p ∈ Nat.primesLE Y, |c uv p| ≤ 1) →
      |reverseDivisorBlock N (fun d => reverseLevel N < d) - adjustedBlueLong N Y c| ≤
        ε*((N:ℝ)/(Real.log (N:ℝ))^2) := by
  classical
  filter_upwards [blue_joint_small_prime_long_tails ε hε] with N h hEven Y hY c hc
  have hEq : reverseDivisorBlock N (fun d => reverseLevel N < d) - adjustedBlueLong N Y c =
      ∑ uv ∈ switchPairs N (blueCut N), ∑ p ∈ Nat.primesLE Y, c uv p*
        ∑ w ∈ (rowPrimes N (uv.1*uv.2)).filter (fun w => p ∣ N-uv.1*uv.2*w),
          reverseTailRow (N-uv.1*uv.2*w) (reverseLevel N) := by
    unfold reverseDivisorBlock adjustedBlueLong
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro uv _
    rw [← row_adjustment N Y uv c]
    congr 1
    apply sum_congr rfl
    intro w _
    unfold reverseTailRow
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp
  rw [hEq]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans (h hEven Y hY))
  intro uv huv
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro p hp
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hc uv huv p hp) (abs_nonneg _)).trans_eq (one_mul _)

/-- Equivalent remaining obligation for the literal frozen theorem with any
allowed prime weights. Both the weights and their cutoff may vary with N. -/
theorem blue_frozen_iff_adjusted_long (Y : ℕ → ℕ) (c : ℕ → ℕ × ℕ → ℕ → ℝ)
    (hs : ∀ᶠ N : ℕ in atTop, (Y N:ℝ) ≤ (N:ℝ)^(1/100:ℝ) ∧
      ∀ uv ∈ switchPairs N (blueCut N), ∀ p ∈ Nat.primesLE (Y N), |c N uv p| ≤ 1) :
    blueFrozenStatement ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      adjustedBlueLong N (Y N) (c N) ≤ ε*((roughWindow N).card:ℝ) := by
  apply (blue_frozen_iff_without_log_squares.trans
    (blue_official_upper_iff_without_log_squares.symm.trans blue_official_upper_iff_reverse_long)).trans
  obtain ⟨k,hk,hMass⟩ := roughWindow_mass_eventually
  have hclose (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop, Even N →
      |reverseDivisorBlock N (fun d => reverseLevel N < d) - adjustedBlueLong N (Y N) (c N)| ≤
        δ*((roughWindow N).card:ℝ) := by
    filter_upwards [hs,blue_adjusted_long_uniform (δ*k) (mul_pos hδ hk),hMass,
      eventually_ge_atTop (2:ℕ)] with N hs h hM hN he
    refine (h he (Y N) hs.1 (c N) hs.2).trans ?_
    have hl := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ)<N)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
    have hm := mul_le_mul_of_nonneg_left (hM he) hδ.le
    linarith only [hm]
  constructor <;> intro h ε hε
  · filter_upwards [h (ε/2) (half_pos hε), hclose (ε/2) (half_pos hε)] with N h₁ h₂ he
    linarith only [h₁ he,(abs_le.mp (h₂ he)).1]
  · filter_upwards [h (ε/2) (half_pos hε), hclose (ε/2) (half_pos hε)] with N h₁ h₂ he
    linarith only [h₁ he,(abs_le.mp (h₂ he)).2]

#print axioms blue_adjusted_long_uniform
#print axioms blue_frozen_iff_adjusted_long

/-- Unit coefficients remove exactly the rows with one distinct prime
factor up to Y. Rows at intersections retain their signed multiplicity. -/
theorem blue_adjusted_long_at_unit_weights (N Y : ℕ) :
    adjustedBlueLong N Y (fun _ _ => 1) =
      ∑ uv ∈ switchPairs N (blueCut N),
        let a := uv.1*uv.2
        let J := fun w => ((Nat.primesLE Y).filter (· ∣ N-a*w)).card
        (∑ w ∈ (rowPrimes N a).filter (fun w => J w = 0),
          reverseTailRow (N-a*w) (reverseLevel N)) -
        ∑ w ∈ (rowPrimes N a).filter (fun w => 2 ≤ J w),
          ((J w:ℝ)-1)*reverseTailRow (N-a*w) (reverseLevel N) := by
  unfold adjustedBlueLong
  apply sum_congr rfl
  intro uv _
  dsimp only
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  let J := ((Nat.primesLE Y).filter (· ∣ N-uv.1*uv.2*w)).card
  let F := reverseTailRow (N-uv.1*uv.2*w) (reverseLevel N)
  simp only [sum_const,nsmul_eq_mul,mul_one]
  change (1-(J:ℝ))*F = (if J = 0 then F else 0) - if 2 ≤ J then ((J:ℝ)-1)*F else 0
  rcases Nat.eq_zero_or_pos J with h | h
  · simp [h]
  · rcases Nat.eq_or_lt_of_le h with e | e
    · simp [← e]
    · simp only [ite_eq_right (by omega : J ≠ 0),ite_eq_left (by omega : 2 ≤ J)]
      ring

/-- No choice of small-prime coefficients changes a crossing triple whose
least prime already exceeds Y. Its positive weight is at least one third. -/
theorem blue_uncovered_crossing_weight {Y D p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hY : Y < p) (hpq : p < q) (hqD : q ≤ D) (hDr : D < r) (hcross : D < p*q) (c : ℕ → ℝ) :
    (1-∑ s ∈ (Nat.primesLE Y).filter (· ∣ p*q*r), c s)*reverseTailRow (p*q*r) D =
      Real.log (r:ℝ)/Real.log ((p*q*r:ℕ):ℝ) ∧
      (1:ℝ)/3 ≤ Real.log (r:ℝ)/Real.log ((p*q*r:ℕ):ℝ) := by
  have hempty : (Nat.primesLE Y).filter (· ∣ p*q*r) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs,hd⟩ := mem_filter.mp hs
    obtain ⟨hsy,hsp⟩ := Nat.mem_primesLE.mp hs
    rcases hsp.dvd_mul.mp hd with h | h
    · rcases hsp.dvd_mul.mp h with h | h
      · exact (hsy.trans_lt hY).ne ((Nat.prime_dvd_prime_iff_eq hsp hp).mp h)
      · exact (hsy.trans_lt (hY.trans hpq)).ne ((Nat.prime_dvd_prime_iff_eq hsp hq).mp h)
    · exact (hsy.trans_lt ((hY.trans hpq).trans (hqD.trans_lt hDr))).ne ((Nat.prime_dvd_prime_iff_eq hsp hr).mp h)
  constructor
  · simp only [hempty,sum_empty,sub_zero,one_mul]
    exact reverse_tail_crossing_triple hp hq hr hpq.ne (hpq.le.trans hqD) hqD hDr hcross
  · have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
    have hpr := Real.log_le_log hp0 (by exact_mod_cast (hpq.le.trans (hqD.trans hDr.le)) : (p:ℝ) ≤ r)
    have hqr := Real.log_le_log hq0 (by exact_mod_cast (hqD.trans hDr.le) : (q:ℝ) ≤ r)
    have hr1 := Real.log_pos (by exact_mod_cast hr.one_lt : (1:ℝ) < r)
    have hp1 := Real.log_natCast_nonneg p
    have hq1 := Real.log_natCast_nonneg q
    rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (mul_pos hp0 hq0).ne' hr0.ne',Real.log_mul hp0.ne' hq0.ne']
    apply (le_div_iff₀ (by linarith)).mpr
    linarith

#print axioms blue_adjusted_long_at_unit_weights
#print axioms blue_uncovered_crossing_weight

end RoughFifthSwitch
