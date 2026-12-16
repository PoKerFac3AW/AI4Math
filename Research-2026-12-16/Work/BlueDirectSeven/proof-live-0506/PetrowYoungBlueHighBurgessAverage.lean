import PetrowYoungBlueHighPrimeGood
import PetrowYoungBlueAllModuliAverage

open Finset PetrowYoungAverage PetrowYoungParameters PetrowYoungInterval
open PetrowYoungOptimize PetrowYoungComposite PetrowYoungGeneral
open scoped Classical

namespace PetrowYoungHigh

noncomputable section

set_option maxHeartbeats 950000

def cutoffExponent (r : ℕ) : ℝ := 1 / 2 + 1 / (4 * (r : ℝ))

def modulusExponent (r : ℕ) (ε : ℝ) : ℝ :=
  ((r : ℝ) + 1) / (4 * (r : ℝ)^2) + ε

theorem params_general {q H r : ℕ} [NeZero q] (hr : 1 ≤ r)
    (hlo : 64 * Blen q (2 * r) ≤ H) (hhi : (H : ℝ) ≤ (q : ℝ) ^ cutoffExponent r) :
    let B := Blen q (2 * r)
    let A := H / (64 * B)
    1 ≤ A ∧ A ≤ H ∧ 64 * (A * B) ≤ H ∧ A * H ≤ q ∧
      H ≤ 256 * B * q.divisors.card^2 * (unitsU q A).card := by
  let B := Blen q (2 * r)
  let A := H / (64 * B)
  obtain ⟨hB, _, _, hB'⟩ := B_props (p := q) (NeZero.pos q) (by omega : 1 ≤ 2 * r)
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have dpos : 0 < 64 * B := by dsimp [B]; positivity
  have ha : 1 ≤ A := Nat.div_pos hlo dpos
  have hmul : (64 * B) * A ≤ H := Nat.mul_div_le _ _
  have hab : 64 * (A * B) ≤ H := calc
    64 * (A * B) = (64 * B) * A := by ring
    _ ≤ H := hmul
  refine ⟨ha, Nat.div_le_self .., hab, ?_, ?_⟩
  · have hsq := pow_le_pow_left₀ (Nat.cast_nonneg H : (0 : ℝ) ≤ H) hhi 2
    have hf : (q : ℝ)^(1 / ((2 * r : ℕ) : ℝ)) ≤ 2 * B := hB'
    have rr : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have he : ((q : ℝ)^cutoffExponent r)^2 = (q : ℝ) * (q : ℝ)^(1 / ((2 * r : ℕ) : ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul q0.le]
      rw [show cutoffExponent r * 2 = 1 + 1 / ((2 * r : ℕ) : ℝ) by
        unfold cutoffExponent
        push_cast
        field_simp
        ring]
      rw [Real.rpow_add q0, Real.rpow_one]
    rw [he] at hsq
    have hmul' : 64 * (B : ℝ) * A ≤ H := by exact_mod_cast hmul
    have hfinal : (A : ℝ) * H ≤ q := by
      apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 64 * B by positivity)).mp
      calc
        _ = (64 * (B : ℝ) * A) * H := by ring
        _ ≤ (H : ℝ)^2 := by rw [sq]; gcongr
        _ ≤ (q : ℝ) * (2 * B) := hsq.trans (mul_le_mul_of_nonneg_left hf q0.le)
        _ ≤ _ := by nlinarith only [mul_nonneg q0.le (Nat.cast_nonneg B)]
    exact_mod_cast hfinal
  · have ht : H < (A + 1) * (64 * B) :=
      (Nat.div_lt_iff_lt_mul dpos).mp (Nat.lt_succ_self A)
    have hU := PetrowYoungDensity.density_units (m := q) (NeZero.ne q) ha
    exact (ht.le.trans (Nat.mul_le_mul_right _ (show A + 1 ≤ 2 * A by omega))).trans
      (by nlinarith [Nat.mul_le_mul_left (128 * B) hU])

/-- The cube-free moment feeds into the averaged short-interval sum with the
exact Burgess powers, uniformly in the modulus and the interval. -/
theorem cubefree_average (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q H : ℕ) [NeZero q], 1 < q →
      (∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q) →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ N : ZMod q,
      64 * Blen q (2 * (s + 1)) ≤ H → (H : ℝ) ≤ (q : ℝ)^cutoffExponent (s + 1) →
      let B := Blen q (2 * (s + 1))
      let A := H / (64 * B)
      let U := unitsU q A
      ‖avg χ N U B H‖ ≤ (U.card : ℝ) * B *
        (K * (H : ℝ)^alpha (s + 1) * (q : ℝ)^modulusExponent (s + 1) ε) := by
  let r := s + 1
  let k := 2 * r
  let e := 4 * r + 2
  let δ := (2 * (r : ℝ) * ε) / ((e : ℝ) + 3)
  have hd0 : 0 < δ := by dsimp [δ, e, r]; positivity
  obtain ⟨D, hD, hτ⟩ := PetrowYoungBlueConductor.card_divisors_le_rpow (ε := δ) hd0
  let c : ℝ := (k : ℝ) * 2 ^ k + (r : ℝ)^k
  let d : ℝ := 256 * 12 * D * c * D ^ (e + 2)
  have d0 : 0 < d := by dsimp [d, c, k, r]; positivity
  refine ⟨max 1 (d * 2 ^ s), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro q H _ hq hcf χ hc N hlo hhi
  let τ : ℝ := q.divisors.card
  let B := Blen q k
  let A := H / (64 * B)
  let U := unitsU q A
  let X := ‖avg χ N U B H‖
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have r1 : 1 ≤ r := by dsimp [r]; omega
  obtain ⟨b1, _, _, bf⟩ := B_props (p := q) (NeZero.pos q) (by omega : 1 ≤ k)
  obtain ⟨_, aH, _, ah, uH⟩ := params_general r1 hlo hhi
  have b0 : (0 : ℝ) < B := by exact_mod_cast b1
  have hpos : 0 < H := by change 64 * B ≤ H at hlo; change 1 ≤ B at b1; omega
  have h0 : (0 : ℝ) < H := by exact_mod_cast hpos
  have u0 : (0 : ℝ) < U.card := by
    have hu : 0 < U.card := by
      change H ≤ 256 * B * q.divisors.card^2 * U.card at uH
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at uH
      omega
    exact_mod_cast hu
  have hu : U ⊆ Icc 1 A := filter_subset ..
  have cop a (ha : a ∈ U) : a.Coprime q :=
    (Nat.coprime_pow_right_iff (by decide : 0 < 2) a q).mp (mem_filter.mp ha).2
  have hA : A ≤ q := by
    calc
      A = A * 1 := (Nat.mul_one _).symm
      _ ≤ A * H := Nat.mul_le_mul_left _ hpos
      _ ≤ q := ah
  have hdiv : ((∑ a ∈ U, a.divisors.card : ℕ) : ℝ) ≤ (U.card : ℝ) * D * (q : ℝ)^δ := by
    push_cast
    calc
      _ ≤ ∑ _a ∈ U, D * (q : ℝ)^δ := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hap, hal⟩ := mem_Icc.mp (hu ha)
        exact (hτ a (by omega)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hal.trans hA) hd0.le) hD.le)
      _ = _ := by simp; ring
  have hE : ((6 * (H + A) * (∑ a ∈ U, a.divisors.card) : ℕ) : ℝ) ≤
      12 * (H : ℝ) * U.card * D * (q : ℝ)^δ := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have HA : (A : ℝ) ≤ H := by exact_mod_cast aH
    calc
      _ ≤ (6 * ((H : ℝ) + H)) * ((U.card : ℝ) * D * (q : ℝ)^δ) :=
        mul_le_mul (by linarith) hdiv (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hm := cubefree_moment_general r q (by omega) hq hcf χ hc
  have hw := amplifiedQ U N (by omega : 0 < r) hu cop ah χ hm
  rw [← avg_eq_general] at hw
  let C := 12 * D * c * (q : ℝ)^δ * τ^e * q
  have hn : X^(2 * (s + 1)) ≤ ((U.card : ℝ) * H)^(2 * s) *
      (H * U.card : ℝ) * C * (B : ℝ)^(s + 1) := by
    apply hw.trans
    rw [show r - 1 = s by simp [r]]
    calc
      _ ≤ ((U.card : ℝ) * H)^(2 * s) * (12 * (H : ℝ) * U.card * D * (q : ℝ)^δ) *
          (c * τ^e * (q : ℝ) * (B : ℝ)^r) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity)
      _ = _ := by dsimp [C, r]; ring
  have hnat : H ≤ 256 * B * q.divisors.card^2 * U.card := uH
  have huCast : (H : ℝ) ≤ 256 * (B : ℝ) * τ^2 * U.card := by
    dsimp only [τ]
    exact_mod_cast hnat
  have huNorm : (H : ℝ) ≤ (256 * τ^2) * (B : ℝ) * U.card := by
    linarith only [huCast]
  have hx := normalize_cost s u0 h0.le b0 (show 0 ≤ C by dsimp [C, c, τ]; positivity)
    hn huNorm
  let P := (q : ℝ)^(1 / 2 : ℝ)
  have ep : P^(1 / ((s + 1 : ℕ) : ℝ)) ≤ 2 * B := by
    dsimp [P]
    rw [← Real.rpow_mul q0.le, show (1 / 2 : ℝ) * (1 / ((s + 1 : ℕ) : ℝ)) =
      1 / (k : ℝ) by
        dsimp [k, r]
        push_cast
        have hs : (s : ℝ) + 1 ≠ 0 := by positivity
        field_simp]
    exact bf
  have et : P^(2 + 4 * ((s + 1 : ℕ) : ℝ) * ε) = (q : ℝ)^(δ * ((e : ℝ) + 2) + δ) * q := by
    dsimp [P]
    rw [← Real.rpow_mul q0.le, ← Real.rpow_add_one q0.ne']
    congr 1
    dsimp [δ]
    have he : (e : ℝ) + 3 ≠ 0 := by positivity
    change (1 / 2 : ℝ) * (2 + 4 * (r : ℝ) * ε) =
      (2 * (r : ℝ) * ε) / ((e : ℝ) + 3) * ((e : ℝ) + 2) +
        (2 * (r : ℝ) * ε) / ((e : ℝ) + 3) + 1
    field_simp
    <;> ring
  have hτp : τ^(e + 2) ≤ D^(e + 2) * (q : ℝ)^(δ * ((e : ℝ) + 2)) := by
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg q.divisors.card) (hτ q (by omega)) (e + 2)
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ)^δ) (e + 2), ← Real.rpow_mul q0.le] at ht
    simpa only [τ, Nat.cast_add, Nat.cast_ofNat] using ht
  have hcost : (256 * τ^2) * H^(2 * s) * C ≤ (d * (H : ℝ)^(2 * s)) *
      P^(2 + 4 * ((s + 1 : ℕ) : ℝ) * ε) := by
    rw [et, Real.rpow_add q0]
    dsimp only [d, C]
    rw [pow_add τ] at hτp
    nlinarith only [mul_le_mul_of_nonneg_right hτp
      (show 0 ≤ 256 * 12 * D * c * (H : ℝ)^(2 * s) * (q : ℝ)^δ * q by
        dsimp [c]; positivity)]
  have hfinal := PetrowYoungOptimize.extract s (show 0 < P by dsimp [P]; positivity) h0 b0 u0
    (norm_nonneg _) d0 ε ep (hx.trans (mul_le_mul_of_nonneg_left hcost (by positivity)))
  have eg : P^(gamma (s + 1) ε) = (q : ℝ)^modulusExponent (s + 1) ε := by
    dsimp [P]
    rw [← Real.rpow_mul q0.le]
    congr 1
    unfold gamma modulusExponent
    have hr0 : ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    <;> ring
  simpa only [eg] using hfinal

#print axioms params_general
#print axioms cubefree_average

end
end PetrowYoungHigh
