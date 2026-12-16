import RoughFifthBlueReverseBalance
import Conjectures.Goldbach.BlueRoughFifthExplicitMass
import Conjectures.Goldbach.BlueRoughFifthUpperMass

open Finset Filter

namespace RoughFifthSwitch

noncomputable def blueSingularScale (N : ℕ) : ℝ :=
  singularFactor N * (N:ℝ) / (Real.log (N:ℝ))^2

/-- Both constants are independent of N. Keeping the local factor of N
allows the remaining signed estimate to be measured on its natural scale. -/
theorem blue_window_comparable_to_singular_scale :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      c*blueSingularScale N ≤ ((roughWindow N).card:ℝ) ∧
        ((roughWindow N).card:ℝ) ≤ K*blueSingularScale N := by
  let l := Real.log (3/2:ℝ)
  have hl : 0 < l := Real.log_pos (by norm_num)
  obtain ⟨n₀,_,hlo⟩ := Conjectures.Goldbach.BlueRoughFifthExplicitMass l hl
  obtain ⟨K,hK,n₁,_,hhi⟩ := Conjectures.Goldbach.BlueRoughFifthUpperMass
  let c := (l/3)*(2*ExplicitRoughFifth.twinConstant)
  have hc : 0 < c := mul_pos (div_pos hl (by norm_num))
    (mul_pos (by norm_num) ExplicitRoughFifth.twinConstant_pos)
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop n₁] with N hn₀ hn₁ he
  have h₁ := hlo N hn₀ he
  have h₂ := hhi N hn₁ he
  change ((4/3:ℝ)*l-l)*(2*ExplicitRoughFifth.twinConstant*singularFactor N*(N:ℝ)/
    (Real.log (N:ℝ))^2) ≤ ((roughWindow N).card:ℝ) at h₁
  change ((roughWindow N).card:ℝ) ≤ K*singularFactor N*(N:ℝ)/(Real.log (N:ℝ))^2 at h₂
  constructor
  · convert h₁ using 1
    dsimp [c,blueSingularScale]
    ring
  · convert h₂ using 1
    dsimp [blueSingularScale]
    ring

/-- An exact equivalence with an arithmetic normalization and an explicit
signed sum; there is no prime indicator in the positive part of the balance. -/
theorem blue_official_upper_iff_sieve_balance :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
        switchSingularMain N (blueCut N) ExplicitRoughFifth.twinConstant
          ≤ ε*((roughWindow N).card:ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      blueSieveBalance N (reverseLevel N) ≤ ε*blueSingularScale N) := by
  obtain ⟨c,K,hc,hK,hscale⟩ := blue_window_comparable_to_singular_scale
  obtain ⟨b,hb,hbM⟩ := roughWindow_mass_eventually
  let W := fun N => ((roughWindow N).card:ℝ)
  let F := fun N => (∑ t ∈ switchBox N (blueCut N), primeIndicator (reflected N t)) -
    switchSingularMain N (blueCut N) ExplicitRoughFifth.twinConstant
  let B := fun N => blueSieveBalance N (reverseLevel N)
  have hclose (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ N : ℕ in atTop, Even N → |F N-B N| ≤ δ*W N := by
    filter_upwards [blue_count_main_minus_balance (δ*b) (mul_pos hδ hb), hbM,
      eventually_ge_atTop (4:ℕ)] with N hclose hmass hN he
    refine (hclose he).trans ?_
    have hlog := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hlog)).mpr
    have h := mul_le_mul_of_nonneg_left (hmass he) hδ.le
    change _ ≤ δ*(((roughWindow N).card:ℝ)*(Real.log (N:ℝ))^2) at h
    dsimp [W]
    linarith only [h]
  change (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → F N ≤ ε*W N) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → B N ≤ ε*blueSingularScale N)
  constructor
  · intro h ε hε
    let δ := ε/(2*K)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [h δ hδ,hclose δ hδ,hscale] with N hF hC hS he
    have hbound : B N ≤ (2*δ)*W N := by
      linarith only [hF he,(abs_le.mp (hC he)).1]
    have h := mul_le_mul_of_nonneg_left (hS he).2 (by positivity : 0 ≤ 2*δ)
    have hid : (2*δ)*K = ε := by dsimp [δ]; field_simp
    simpa only [← mul_assoc, hid] using hbound.trans h
  · intro h ε hε
    filter_upwards [h ((ε/2)*c) (mul_pos (half_pos hε) hc),
      hclose (ε/2) (half_pos hε),hscale] with N hB hC hS he
    have hmul := mul_le_mul_of_nonneg_left (hS he).1 (half_pos hε).le
    rw [← mul_assoc] at hmul
    have hb' : B N ≤ (ε/2)*W N := (hB he).trans hmul
    linarith only [hb',(abs_le.mp (hC he)).2]

#print axioms blue_window_comparable_to_singular_scale
#print axioms blue_official_upper_iff_sieve_balance

end RoughFifthSwitch
