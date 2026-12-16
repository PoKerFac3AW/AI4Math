import PetrowYoungBlueHighBurgessAverage
import PetrowYoungBlueEndpoint

open Finset PetrowYoungAverage PetrowYoungParameters PetrowYoungInterval PetrowYoungOptimize

namespace PetrowYoungHigh

noncomputable section

set_option maxHeartbeats 1000000

private theorem alpha_half_le {r : ℕ} (hr : 2 ≤ r) : (1 / 2 : ℝ) ≤ alpha r := by
  have h : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := by linarith
  unfold alpha
  have hi : 1 / (r : ℝ) ≤ 1 / 2 := (div_le_iff₀ hpos).mpr (by linarith)
  linarith

private theorem small_general {q H r : ℕ} [NeZero q] (hr : 2 ≤ r)
    (ε : ℝ) (he : 0 < ε) (χ : DirichletCharacter ℂ q) (N : ZMod q)
    (hh : H < 64 * Blen q (2 * r)) :
    ‖win χ N H‖ ≤ 64 * (H : ℝ)^alpha r * (q : ℝ)^modulusExponent r ε := by
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have rr : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have rpos : (0 : ℝ) < r := by linarith
  have rn : (r : ℝ) ≠ 0 := rpos.ne'
  by_cases H0 : H = 0
  · subst H
    simp [win]
    positivity
  have hpos : 0 < (H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero H0
  have hB : (Blen q (2 * r) : ℝ) ≤ (q : ℝ)^(1 / ((2 * r : ℕ) : ℝ)) :=
    Nat.floor_le (by positivity)
  have h' : (H : ℝ) ≤ 64 * (q : ℝ)^(1 / ((2 * r : ℕ) : ℝ)) :=
    (show (H : ℝ) ≤ 64 * (Blen q (2 * r) : ℝ) by exact_mod_cast hh.le).trans
      (mul_le_mul_of_nonneg_left hB (by norm_num))
  have hpow := Real.rpow_le_rpow hpos.le h' (by positivity : 0 ≤ 1 / (r : ℝ))
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg q)] at hpow
  have e : (1 / ((2 * r : ℕ) : ℝ)) * (1 / (r : ℝ)) ≤ modulusExponent r ε := by
    unfold modulusExponent
    push_cast
    field_simp [rn]
    nlinarith [mul_nonneg he.le (sq_nonneg (r : ℝ))]
  have h64 : (64 : ℝ)^(1 / (r : ℝ)) ≤ 64 := by
    conv_rhs => rw [← Real.rpow_one (64 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one rpos).mpr (by linarith))
  have hQ := Real.rpow_le_rpow_of_exponent_le q1 e
  have hhpow := hpow.trans (mul_le_mul h64 hQ (by positivity) (by norm_num))
  have ht : ‖win χ N H‖ ≤ H := by
    apply (norm_sum_le _ _).trans
    simpa using (sum_le_sum (s := range H) (fun j _ => χ.norm_le_one (N + (j : ZMod q))))
  apply ht.trans
  calc
    (H : ℝ) = (H : ℝ)^alpha r * (H : ℝ)^(1 / (r : ℝ)) := by
      rw [← Real.rpow_add hpos, show alpha r + 1 / (r : ℝ) = 1 by unfold alpha; ring, Real.rpow_one]
    _ ≤ (H : ℝ)^alpha r * (64 * (q : ℝ)^modulusExponent r ε) :=
      mul_le_mul_of_nonneg_left hhpow (by positivity)
    _ = _ := by ring

private theorem long_general {q H r : ℕ} [NeZero q] (hq : 1 < q) (hr : 2 ≤ r)
    (ε : ℝ) (he : 0 < ε) (χ : DirichletCharacter ℂ q) (hc : χ.IsPrimitive) (N : ZMod q)
    (hh : (q : ℝ)^cutoffExponent r ≤ H) :
    ‖win χ N H‖ ≤ (1 + ε⁻¹) * (H : ℝ)^alpha r * (q : ℝ)^modulusExponent r ε := by
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have qpos := zero_lt_one.trans_le q1
  have rr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hα : 0 ≤ alpha r := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (alpha_half_le hr)
  have hhα := Real.rpow_le_rpow (Real.rpow_nonneg qpos.le _) hh hα
  rw [← Real.rpow_mul qpos.le] at hhα
  have e : cutoffExponent r * alpha r + modulusExponent r ε = 1 / 2 + ε := by
    unfold cutoffExponent alpha modulusExponent
    field_simp [rr.ne']
    <;> ring
  have hlog : 1 + Real.log (q : ℝ) ≤ (1 + ε⁻¹) * (q : ℝ)^ε := by
    have h := Real.log_natCast_le_rpow_div q he
    have ho := Real.one_le_rpow q1 he.le
    rw [add_mul, one_mul, mul_comm ε⁻¹, ← div_eq_mul_inv]
    exact add_le_add ho h
  apply (PetrowYoungPV.primitive_polya_vinogradov hq χ hc N H).trans
  calc
    _ ≤ Real.sqrt q * ((1 + ε⁻¹) * (q : ℝ)^ε) := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
    _ = (1 + ε⁻¹) * (q : ℝ)^(cutoffExponent r * alpha r) * (q : ℝ)^modulusExponent r ε := by
      rw [Real.sqrt_eq_rpow, mul_assoc (1 + ε⁻¹), ← Real.rpow_add qpos, e, Real.rpow_add qpos]
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhα (by positivity)) (by positivity)

private theorem quarter {n H r : ℕ} (hr : 2 ≤ r) (hk : 16 * n ≤ H) :
    (n : ℝ)^alpha r ≤ (H : ℝ)^alpha r / 4 := by
  have ha := alpha_half_le hr
  have hg : (4 : ℝ) ≤ (16 : ℝ)^alpha r := by
    calc
      (4 : ℝ) = (16 : ℝ)^(1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
  have hk' : (16 : ℝ) * n ≤ H := by exact_mod_cast hk
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 16 * n) hk' (by linarith : 0 ≤ alpha r)
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h
  have hh := (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg (Nat.cast_nonneg n) (alpha r))).trans h
  linarith

/-- Burgess for primitive characters on all cube-free moduli and every interval. -/
theorem cubefree_burgess_primitive {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
      (∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q) →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (H : ℕ) (N : ZMod q),
      ‖win χ N H‖ ≤ C * (H : ℝ)^alpha r * (q : ℝ)^modulusExponent r ε := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨K, hK, havg⟩ := cubefree_average s hε
  let C := max 64 (max (1 + ε⁻¹) (2 * K))
  have c64 : 64 ≤ C := le_max_left ..
  have cl : 1 + ε⁻¹ ≤ C := (le_max_left ..).trans (le_max_right ..)
  have ck : 2 * K ≤ C := (le_max_right ..).trans (le_max_right ..)
  have c0 : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 64) c64
  refine ⟨C, c0, ?_⟩
  intro q _ hq hcf χ hc H
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    intro N
    by_cases small : H < 64 * Blen q (2 * (s + 1))
    · exact (small_general hr ε hε χ N small).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c64 (by positivity)) (by positivity))
    by_cases large : (q : ℝ)^cutoffExponent (s + 1) ≤ H
    · exact (long_general hq hr ε hε χ hc N large).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cl (by positivity)) (by positivity))
    let B := Blen q (2 * (s + 1))
    let A := H / (64 * B)
    let U := unitsU q A
    let T := U ×ˢ (univ : Finset (Fin B))
    let k (t : ℕ × Fin B) := t.1 * t.2.val
    have hlo := le_of_not_gt small
    have hhi := (lt_of_not_ge large).le
    have b1 := (B_props (p := q) (NeZero.pos q) (by omega : 1 ≤ 2 * (s + 1))).1
    obtain ⟨_, _, hab, _, hu⟩ := params_general (by omega : 1 ≤ s + 1) hlo hhi
    have H0 : 0 < H := by
      change 64 * B ≤ H at hlo
      change 1 ≤ B at b1
      omega
    have up : (0 : ℝ) < U.card := by
      have ub : 0 < U.card := by
        change H ≤ 256 * B * q.divisors.card^2 * U.card at hu
        by_contra! he
        rw [Nat.eq_zero_of_le_zero he, mul_zero] at hu
        omega
      exact_mod_cast ub
    have wp : (0 : ℝ) < (U.card : ℝ) * B := mul_pos up (by exact_mod_cast b1)
    have hka (t : ℕ × Fin B) (ht : t ∈ T) : k t ≤ A * B :=
      Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp (mem_product.mp ht).1).1).2 t.2.isLt.le
    let M := C * ((H : ℝ)^alpha (s + 1) / 4) * (q : ℝ)^modulusExponent (s + 1) ε
    have hind (n : ℕ) (hn : n ≤ A * B) (x : ZMod q) : ‖win χ x n‖ ≤ M := by
      have hn' : 64 * (A * B) ≤ H := hab
      have hlen : n < H := by omega
      exact (ih n hlen x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (quarter hr (by omega : 16 * n ≤ H)) c0.le) (by positivity))
    have hm := average_shifts T k χ N H (A * B) hind hka
    have tc : (T.card : ℝ) = (U.card : ℝ) * B := by simp [T]
    rw [tc] at hm
    change (U.card : ℝ) * B * ‖win χ N H‖ ≤ ‖avg χ N U B H‖ + (U.card : ℝ) * B * (2 * M) at hm
    have hh := havg q H hq hcf χ hc N hlo hhi
    apply (mul_le_mul_iff_right₀ wp).mp
    apply hm.trans ((add_le_add_left hh _).trans ?_)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ wp.le
    have hk := mul_le_mul_of_nonneg_right ck
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg H) (alpha (s + 1)))
        (Real.rpow_nonneg (Nat.cast_nonneg q) (modulusExponent (s + 1) ε)))
    dsimp only [M]
    linarith only [hk]

/-- The frozen cube-free Burgess branch, including induced characters. -/
theorem frozen_cubefree_burgess (r : ℕ) (ε : ℝ) (hr : 1 ≤ r) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q N H : ℕ) (χ : ℕ → ℂ), 2 ≤ q → 1 ≤ H →
      (∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q) →
      χ 1 = 1 → (∀ n, ¬Nat.Coprime n q → χ n = 0) →
      (∀ m n, χ (m * n) = χ m * χ n) → (∀ n, χ (n + q) = χ n) →
      (∃ n, Nat.Coprime n q ∧ χ n ≠ 1) →
      ‖∑ n ∈ Icc (N + 1) (N + H), χ n‖ ≤
        C * (H : ℝ)^(1 - 1 / (r : ℝ)) * (q : ℝ)^(((r : ℝ) + 1) / (4 * (r : ℝ)^2) + ε) := by
  by_cases he : r = 1
  · subst r
    obtain ⟨C, hC, h⟩ := PetrowYoungEndpoint.burgess_one ε hε
    refine ⟨C, hC, fun q N H χ hq hH _ h1 h0 hm hp hn => ?_⟩
    exact h q N H χ hq hH h1 h0 hm hp hn
  have hr2 : 2 ≤ r := by omega
  let P (q : ℕ) := ∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q
  let b := ((r : ℝ) + 1) / (4 * (r : ℝ)^2)
  have hdown (m n : ℕ) (hmn : m ∣ n) (hn : P n) : P m :=
    fun p hp h => hn p hp (h.trans hmn)
  have hprim (η : ℝ) (hη : 0 < η) :
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
        2 ≤ q → ψ.IsPrimitive → ψ ≠ 1 → P q → ∀ N H : ℕ, 1 ≤ H →
        ‖∑ n ∈ Ioc N (N + H), ψ n‖ ≤ C * (H : ℝ)^alpha r * (q : ℝ)^(b + η) := by
    obtain ⟨C, hC, h⟩ := cubefree_burgess_primitive hr2 hη
    refine ⟨C, hC, ?_⟩
    intro q _ ψ hq hc _ hcf N H _
    have hb := h q (by omega) hcf ψ hc H ((N + 1 : ℕ) : ZMod q)
    have hs : Ioc N (N + H) = Ico (N + 1) (N + H + 1) := by
      ext n
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hs, sum_Ico_eq_sum_range, show N + H + 1 - (N + 1) = H by omega]
    simpa only [win, Nat.cast_add, Nat.cast_one, modulusExponent, b] using hb
  obtain ⟨C, hC, h⟩ := PetrowYoungBlueConductor.primitive_to_all
    (a := alpha r) (b := b) (by linarith [alpha_half_le hr2])
    (by dsimp [b]; positivity) P hdown hprim hε
  refine ⟨C, hC, ?_⟩
  intro q N H χ hq _ hcf h1 h0 hm hp hn
  let _ : NeZero q := ⟨by omega⟩
  let ψ := PetrowYoungBlue.ofPeriodic χ h1 h0 hm hp
  have hnp : ψ ≠ 1 := PetrowYoungBlue.ofPeriodic_ne_one χ h1 h0 hm hp hn
  have hb := h q ψ hnp hcf N H
  have hs : Ioc N (N + H) = Icc (N + 1) (N + H) := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hs] at hb
  simpa only [ψ, PetrowYoungBlue.ofPeriodic_apply, alpha, b] using hb

#print axioms cubefree_burgess_primitive
#print axioms frozen_cubefree_burgess

end
end PetrowYoungHigh
