import PetrowYoungBlueHighBurgessWindow
import PetrowYoungBlueFrozenBurgessTwo

open Finset

namespace PetrowYoungHigh

noncomputable section

/-- The frozen Burgess character conditions and bound for one interval. -/
def RawBurgessOn (r : ℕ) (ε : ℝ) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q N H : ℕ) (χ : ℕ → ℂ), 2 ≤ q → 1 ≤ H → P q H →
    χ 1 = 1 → (∀ n, ¬Nat.Coprime n q → χ n = 0) →
    (∀ m n, χ (m * n) = χ m * χ n) → (∀ n, χ (n + q) = χ n) →
    (∃ n, Nat.Coprime n q ∧ χ n ≠ 1) →
    ‖∑ n ∈ Icc (N + 1) (N + H), χ n‖ ≤
      C * (H : ℝ)^(1 - 1 / (r : ℝ)) * (q : ℝ)^(((r : ℝ) + 1) / (4 * (r : ℝ)^2) + ε)

def CubeFree (q : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q

def CubicCriticalWindow (q H : ℕ) : Prop :=
  ¬CubeFree q ∧ (q : ℝ)^(1 / 3 : ℝ) < H ∧ (H : ℝ) < (q : ℝ)^(11 / 24 : ℝ)

/-- The cube-free branch, the trivial bound and r=2 cover the complement of
the displayed critical range for r=3. -/
theorem cubic_outside_critical (ε : ℝ) (hε : 0 < ε) :
    RawBurgessOn 3 ε (fun q H => ¬CubicCriticalWindow q H) := by
  classical
  obtain ⟨D, hD, htwo⟩ := PetrowYoungAll.frozen_burgess_two ε hε
  obtain ⟨E, hE, hcf⟩ := frozen_cubefree_burgess 3 ε (by decide) hε
  let C := max 1 (max D E)
  have c1 : 1 ≤ C := le_max_left ..
  have cD : D ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cE : E ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C, zero_lt_one.trans_le c1, ?_⟩
  intro q N H χ hq hH hP h1 h0 hm hp hn
  by_cases hfree : CubeFree q
  · exact (hcf q N H χ hq hH hfree h1 h0 hm hp hn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cE (by positivity)) (by positivity))
  have q0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hind : ¬((q : ℝ)^(1 / 3 : ℝ) < H ∧ (H : ℝ) < (q : ℝ)^(11 / 24 : ℝ)) :=
    fun h => hP ⟨hfree, h.1, h.2⟩
  norm_num at ⊢
  change ‖∑ n ∈ Icc (N + 1) (N + H), χ n‖ ≤
    C * (H : ℝ)^(2 / 3 : ℝ) * (q : ℝ)^(1 / 9 + ε)
  by_cases hsmall : (H : ℝ) ≤ (q : ℝ)^(1 / 3 : ℝ)
  · let _ : NeZero q := ⟨by omega⟩
    let ψ := PetrowYoungBlue.ofPeriodic χ h1 h0 hm hp
    have ht : ‖∑ n ∈ Icc (N + 1) (N + H), χ n‖ ≤ (H : ℝ) := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _n ∈ Icc (N + 1) (N + H), (1 : ℝ) := by
          apply sum_le_sum
          intro n _
          rw [← PetrowYoungBlue.ofPeriodic_apply χ h1 h0 hm hp n]
          exact ψ.norm_le_one _
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
          congr 1
          omega
    have hs := Real.rpow_le_rpow hpos.le hsmall (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul q0.le, show (1 / 3 : ℝ) * (1 / 3) = 1 / 9 by norm_num] at hs
    have hs' := hs.trans (Real.rpow_le_rpow_of_exponent_le q1
      (show (1 / 9 : ℝ) ≤ 1 / 9 + ε by linarith))
    apply ht.trans
    calc
      (H : ℝ) = (H : ℝ)^(2 / 3 : ℝ) * (H : ℝ)^(1 / 3 : ℝ) := by
        rw [← Real.rpow_add hpos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
      _ ≤ (H : ℝ)^(2 / 3 : ℝ) * (q : ℝ)^(1 / 9 + ε) :=
        mul_le_mul_of_nonneg_left hs' (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) c1) (by positivity)
  · have hlarge : (q : ℝ)^(11 / 24 : ℝ) ≤ H := by
      by_contra! hh
      exact hind ⟨lt_of_not_ge hsmall, hh⟩
    have hs := Real.rpow_le_rpow (by positivity : 0 ≤ (q : ℝ)^(11 / 24 : ℝ)) hlarge
      (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_mul q0.le, show (11 / 24 : ℝ) * (1 / 6) = 11 / 144 by norm_num] at hs
    have ht := htwo q N H χ hq hH h1 h0 hm hp hn
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show ((2 : ℝ) + 1) / (4 * 2^2) = 3 / 16 by norm_num] at ht
    apply ht.trans
    have e₁ : (3 / 16 : ℝ) + ε = 11 / 144 + (1 / 9 + ε) := by ring
    have e₂ : (2 / 3 : ℝ) = 1 / 2 + 1 / 6 := by norm_num
    rw [e₁, Real.rpow_add q0, e₂, Real.rpow_add hpos]
    simp only [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right cD (by positivity)) hs (by positivity) (by positivity)

/-- For the entire frozen Burgess conjunct, only the cubic critical window
for moduli with a cubed prime factor remains. -/
theorem frozen_burgess_iff_cubic_critical :
    (∀ r ε, 1 ≤ r → 0 < ε → RawBurgessOn r ε (fun q _ => r ≤ 3 ∨ CubeFree q)) ↔
    (∀ ε, 0 < ε → RawBurgessOn 3 ε CubicCriticalWindow) := by
  classical
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hc⟩ := h 3 ε (by decide) hε
    exact ⟨C, hC, fun q N H χ hq hH _ => hc q N H χ hq hH (Or.inl le_rfl)⟩
  · intro h r ε hr hε
    obtain ⟨A, hA, ha⟩ := h ε hε
    obtain ⟨B, hB, hb⟩ := cubic_outside_critical ε hε
    obtain ⟨D, hD, hd⟩ := frozen_cubefree_burgess r ε hr hε
    obtain ⟨E, hE, he⟩ := PetrowYoungEndpoint.burgess_one ε hε
    obtain ⟨F, hF, hf⟩ := PetrowYoungAll.frozen_burgess_two ε hε
    let C := max A (max B (max D (max E F)))
    have cA : A ≤ C := le_max_left ..
    have cB : B ≤ C := (le_max_left ..).trans (le_max_right ..)
    have cD : D ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
    have cE : E ≤ C := (le_max_left ..).trans
      ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
    have cF : F ≤ C := (le_max_right ..).trans
      ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
    refine ⟨C, hA.trans_le cA, ?_⟩
    intro q N H χ hq hH hP h1 h0 hm hp hn
    have mono {K : ℝ} (hK : K ≤ C) :
        K * (H : ℝ)^(1 - 1 / (r : ℝ)) * (q : ℝ)^(((r : ℝ) + 1) / (4 * (r : ℝ)^2) + ε) ≤
        C * (H : ℝ)^(1 - 1 / (r : ℝ)) * (q : ℝ)^(((r : ℝ) + 1) / (4 * (r : ℝ)^2) + ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity)
    rcases hP with hle | hcf
    · have hrs : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hrs with rfl | rfl | rfl
      · exact (he q N H χ hq hH h1 h0 hm hp hn).trans (mono cE)
      · exact (hf q N H χ hq hH h1 h0 hm hp hn).trans (mono cF)
      · by_cases hw : CubicCriticalWindow q H
        · exact (ha q N H χ hq hH hw h1 h0 hm hp hn).trans (mono cA)
        · exact (hb q N H χ hq hH hw h1 h0 hm hp hn).trans (mono cB)
    · exact (hd q N H χ hq hH hcf h1 h0 hm hp hn).trans (mono cD)

#print axioms cubic_outside_critical
#print axioms frozen_burgess_iff_cubic_critical

end
end PetrowYoungHigh
