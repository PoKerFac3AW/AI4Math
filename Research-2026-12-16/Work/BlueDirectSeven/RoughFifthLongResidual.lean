import RoughFifthShortReindex
import RoughFifthShortBV

open Finset Filter

namespace RoughFifthSwitch

noncomputable def shortSwitchLevel (N : ℕ) : ℕ := ⌊(N : ℝ)^(9/20 : ℝ)⌋₊

private theorem shortSwitchLevel_bound (N : ℕ) :
    (shortSwitchLevel N : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) :=
  Nat.floor_le (by positivity)

theorem square_of_subHalf_level {N D : ℕ} {θ : ℝ} (hθ : θ ≤ 1/2) (hN : 1 ≤ N)
    (hD : (D : ℝ) ≤ (N : ℝ)^θ) : D^2 ≤ N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD' := hD.trans (Real.rpow_le_rpow_of_exponent_le hN'
    hθ)
  rw [← Real.sqrt_eq_rpow] at hD'
  have hs := (pow_le_pow_left₀ (Nat.cast_nonneg D) hD' 2).trans_eq
    (Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ)))
  exact_mod_cast hs

/-- On each switching box, approximate the exact prime count by the
short progression model plus the actual long divisor block. -/
theorem switchCount_model_plus_long_subHalf {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (cut : ℕ → ℕ → Prop),
      (D : ℝ) ≤ (N : ℝ)^θ →
      (∀ u a, cut u a → N < u^5 ∧ a^2 ≤ N) →
      |(∑ t ∈ switchBox N cut, primeIndicator (reflected N t)) -
        (shortPrimeModel N D cut + divisorPrimeBlock N cut (fun a d => D < a*d))| ≤
          ε*((N : ℝ)/(Real.log (N : ℝ))^2) := by
  have hHalf : 0 < ε/2 := by linarith
  filter_upwards [eventually_ge_atTop (81 : ℕ),
    weightedBox_budget_eventually_le (ε/2) hHalf,
    shortPrimeActual_model_subHalf hθ hhalf (ε/2) hHalf] with N hN hBudget hBV
  intro D cut hD hcut
  let F := ∑ t ∈ switchBox N cut, primeIndicator (reflected N t)
  let R := reflectedPrimeWeightedBox N cut
  let S := shortPrimeActual N D cut
  let M := shortPrimeModel N D cut
  let L := divisorPrimeBlock N cut (fun a d => D < a*d)
  let x := (N : ℝ)/(Real.log (N : ℝ))^2
  obtain ⟨hF, hR⟩ := reflectedPrimeWeightedBox_sandwich N cut (by omega) hcut
  have hWeighted := (weightedBox_error N cut (by omega) hcut).2.trans hBudget
  have hA : |F-R| ≤ (ε/2)*x := by
    change F ≤ R at hF
    rw [abs_of_nonpos (sub_nonpos.mpr hF), neg_sub]
    exact (sub_le_sub_right hR _).trans (by
      simpa only [x, mul_div_assoc] using hWeighted)
  have hB : |S-M| ≤ (ε/2)*x := hBV D cut hD (fun u a ha => (hcut u a ha).1)
  have hEq : R = S+L := by
    have hSplit := reflectedPrimeWeightedBox_eq_divisor_blocks N D cut
    rw [divisorPrimeBlock_short_eq N D cut (by omega) (square_of_subHalf_level hhalf.le (by omega) hD)] at hSplit
    exact hSplit
  change |F-(M+L)| ≤ ε*x
  calc
    _ = |(F-R)+(S-M)| := by rw [hEq]; congr 1; ring
    _ ≤ |F-R|+|S-M| := abs_add_le _ _
    _ ≤ (ε/2)*x+(ε/2)*x := add_le_add hA hB
    _ = _ := by ring

theorem switchCount_model_plus_long_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (cut : ℕ → ℕ → Prop),
      (D : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
      (∀ u a, cut u a → N < u^5 ∧ a^2 ≤ N) →
      |(∑ t ∈ switchBox N cut, primeIndicator (reflected N t)) -
        (shortPrimeModel N D cut + divisorPrimeBlock N cut (fun a d => D < a*d))| ≤
          ε*((N : ℝ)/(Real.log (N : ℝ))^2) :=
  switchCount_model_plus_long_subHalf (by norm_num) (by norm_num) ε hε

#print axioms switchCount_model_plus_long_subHalf

/-- The project has already verified this mass lower bound for the
identical rough-prime window. -/
theorem roughWindow_mass_eventually :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
      c*(N : ℝ) ≤ ((roughWindow N).card : ℝ)*(Real.log (N : ℝ))^2 := by
  obtain ⟨c, hc, N₀, hN⟩ := Conjectures.Goldbach.RoughFifthMass
  exact ⟨c, hc, eventually_atTop.mpr ⟨N₀, fun N hn hEven => hN N hn hEven⟩⟩

noncomputable def switchSingularMain (N : ℕ) (cut : ℕ → ℕ → Prop) (C₂ : ℝ) : ℝ :=
  ∑ t ∈ switchBox N cut, 2*C₂*singularFactor (t.1*t.2.1*N) / Real.log (reflected N t : ℝ)

noncomputable def longSwitchExcess (N : ℕ) (cut : ℕ → ℕ → Prop) (C₂ : ℝ) : ℝ :=
  divisorPrimeBlock N cut (fun a d => shortSwitchLevel N < a*d) -
    (switchSingularMain N cut C₂ - shortPrimeModel N (shortSwitchLevel N) cut)

/-- A quantitative equivalence at the rough-window mass scale. The only
remaining estimate is the upper bound on the long divisor excess after
subtracting the remaining part of the exact singular main term. -/
theorem signed_switch_upper_iff_long (cut : ℕ → ℕ → ℕ → Prop) (C₂ : ℝ)
    (hcut : ∀ N u a, 32 ≤ N → cut N u a → N < u^5 ∧ a^2 ≤ N) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (cut N), primeIndicator (reflected N t)) -
        switchSingularMain N (cut N) C₂ ≤ ε*((roughWindow N).card : ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      longSwitchExcess N (cut N) C₂ ≤ ε*((roughWindow N).card : ℝ)) := by
  let F := fun N => (∑ t ∈ switchBox N (cut N), primeIndicator (reflected N t)) -
    switchSingularMain N (cut N) C₂
  let G := fun N => longSwitchExcess N (cut N) C₂
  let W := fun N => ((roughWindow N).card : ℝ)
  obtain ⟨c, hc, hMass⟩ := roughWindow_mass_eventually
  have hClose (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ N : ℕ in atTop, Even N → |F N-G N| ≤ ε*W N := by
    filter_upwards [hMass, eventually_ge_atTop (32 : ℕ),
      switchCount_model_plus_long_eventually_le (ε*c) (mul_pos hε hc)] with N hMass hN hSplit
    intro hEven
    have hLog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hScale : (ε*c)*((N : ℝ)/(Real.log (N : ℝ))^2) ≤ ε*W N := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (sq_pos_of_pos hLog)).mpr
      have h := mul_le_mul_of_nonneg_left (hMass hEven) hε.le
      dsimp only [W]
      linarith only [h]
    have h := hSplit (shortSwitchLevel N) (cut N) (shortSwitchLevel_bound N)
      (fun u a => hcut N u a hN)
    refine le_trans ?_ (h.trans hScale)
    dsimp only [F, G, longSwitchExcess]
    rw [show
      ((∑ t ∈ switchBox N (cut N), primeIndicator (reflected N t)) - switchSingularMain N (cut N) C₂) -
        (divisorPrimeBlock N (cut N) (fun a d => shortSwitchLevel N < a*d) -
          (switchSingularMain N (cut N) C₂ - shortPrimeModel N (shortSwitchLevel N) (cut N))) =
        (∑ t ∈ switchBox N (cut N), primeIndicator (reflected N t)) -
          (shortPrimeModel N (shortSwitchLevel N) (cut N) +
            divisorPrimeBlock N (cut N) (fun a d => shortSwitchLevel N < a*d)) by ring]
  change (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → F N ≤ ε*W N) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → G N ≤ ε*W N)
  constructor <;> intro h ε hε
  · have hh : 0 < ε/2 := by linarith
    filter_upwards [h (ε/2) hh, hClose (ε/2) hh] with N hF hErr hEven
    linarith only [hF hEven, (abs_le.mp (hErr hEven)).1]
  · have hh : 0 < ε/2 := by linarith
    filter_upwards [h (ε/2) hh, hClose (ε/2) hh] with N hG hErr hEven
    linarith only [hG hEven, (abs_le.mp (hErr hEven)).2]

theorem blue_signed_upper_iff_long (C₂ : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N) C₂ ≤ ε*((roughWindow N).card : ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      longSwitchExcess N (blueCut N) C₂ ≤ ε*((roughWindow N).card : ℝ)) :=
  signed_switch_upper_iff_long blueCut C₂
    (fun _ _ _ hN h => ⟨h.1, blueCut_square (by omega) h⟩)

theorem red_signed_upper_iff_long (C₂ : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (redCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (redCut N) C₂ ≤ ε*((roughWindow N).card : ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      longSwitchExcess N (redCut N) C₂ ≤ ε*((roughWindow N).card : ℝ)) :=
  signed_switch_upper_iff_long redCut C₂
    (fun _ _ _ hN h => ⟨rough_red_cutoff (by omega) h.1, h.2.2.2⟩)

#print axioms switchCount_model_plus_long_eventually_le
#print axioms roughWindow_mass_eventually
#print axioms blue_signed_upper_iff_long
#print axioms red_signed_upper_iff_long

end RoughFifthSwitch
