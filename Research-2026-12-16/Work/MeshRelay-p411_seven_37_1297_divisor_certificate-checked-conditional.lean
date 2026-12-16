import Mathlib

section
namespace ProofMesh.Node_p411_seven_37_1297_divisor_certificate

namespace P411Helper

lemma mod_ne_one_of_not_dvd_sub_one {d s : ℕ} (hs : 1 ≤ s)
    (hnd : ¬ d ∣ s - 1) : s % d ≠ 1 := by
  intro hmod
  apply hnd
  have hdiv := Nat.div_add_mod s d
  refine ⟨s / d, ?_⟩
  omega

/-- Closed sub-proposition (finite divisor certificate for `p = 37, q = 1297`):
    after eliminating `p, q`, factoring out `2` from `D, u, K/u` and `4` from `K`,
    tightening `r ≤ 5038846`, unpacking all `Finset` primality/non-divisibility
    conditions, and deriving the exact Diophantine identity
    `1679616 * (r - 1) * (x - 1) * (y - 1) = 1679615 * r * x * y + 1`,
    no prime `r ∈ [1679619, 5038846]` and odd divisor `a ∣ K'` satisfy the
    resulting system. -/
def ReducedDivisorProblem : Prop :=
  ∀ r : ℕ,
    1679619 ≤ r → r ≤ 5038846 →
    r.Prime →
    r % 5 ≠ 1 → r % 7 ≠ 1 → r % 37 ≠ 1 → r % 1297 ≠ 1 →
    let t := r - 1679616
    let K' := 1679616 * 1679615 * r * (r - 1) + t
    ∀ a : ℕ,
      0 < a → a ∣ K' → a * a ≤ K' →
      t * (r + 1) ≤ a + 1679616 * (r - 1) →
      t ∣ a + 1679616 * (r - 1) →
      t ∣ K' / a + 1679616 * (r - 1) →
      let x := (a + 1679616 * (r - 1)) / t
      let y := (K' / a + 1679616 * (r - 1)) / t
      r < x → x < y →
      x.Prime → y.Prime →
      x % 5 ≠ 1 → x % 7 ≠ 1 → x % 37 ≠ 1 → x % 1297 ≠ 1 → x % r ≠ 1 →
      y % 5 ≠ 1 → y % 7 ≠ 1 → y % 37 ≠ 1 → y % 1297 ≠ 1 → y % r ≠ 1 → y % x ≠ 1 →
      1679616 * (r - 1) * (x - 1) * (y - 1) = 1679615 * r * x * y + 1 →
      False

theorem goal_of_reduced (hRed : ReducedDivisorProblem) :
    ∀ p q r : ℕ,
      p ∈ ({37,47,53,59,67,73,79,83,89} : Finset ℕ) →
      (p = 37 ∧ q = 1297) →
      p < q → q < r → q ≤ 5185 → r ≤ 5038849 →
      (p = 37 → 1297 ≤ q) → (p = 37 → q = 1297 → 1679619 ≤ r) →
      (72 * (p - 1) - 70 * p) * q ≤ 72 * (p - 1) * 4 + 2 →
      70 * p * q < 72 * (p - 1) * (q - 1) →
      (72 * (p - 1) * (q - 1) - 70 * p * q) * r ≤ 72 * (p - 1) * (q - 1) * 3 + 2 →
      let B := 70 * p * q * r
      let C := 72 * (p - 1) * (q - 1) * (r - 1)
      B < C →
      let D := C - B
      let K := C * B + 2 * D
      ∀ u : ℕ, 0 < u → u ∣ K → u * u ≤ K →
        D ∣ u + C → D ∣ K / u + C →
        let x := (u + C) / D
        let y := (K / u + C) / D
        r < x → x < y →
        (∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), t.Prime) →
        (∀ s ∈ ({5,7,p,q,r,x,y} : Finset ℕ),
          ∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), ¬s ∣ t - 1) →
        64 ∣ 35 * p * q * r * x * y + 1 → False := by
  intro p q r _hp_mem hpq _hpq_lt _hqr_lt _hq_le hr_le _hq_ge hr_ge
    _h1 _h2 _h3 B C _hBC D K u hu_pos hu_dvd hu_sq hDuC hDKuC x y hrx hxy hPrime hNoDvd _h64
  rcases hpq with ⟨rfl, rfl⟩
  have hr_ge' : 1679619 ≤ r := hr_ge rfl rfl
  let t : ℕ := r - 1679616
  let K' : ℕ := 1679616 * 1679615 * r * (r - 1) + t
  have ht_pos : 0 < t := by dsimp only [t]; omega
  have hB : B = 2 * 1679615 * r := by rfl
  have hC : C = 2 * 1679616 * (r - 1) := by rfl
  have hD : D = 2 * t := by dsimp only [D, t]; omega
  have hK : K = 4 * K' := by
    dsimp only [K, K']
    rw [hC, hB, hD]
    ring
  have h2u : 2 ∣ u := by
    rcases hDuC with ⟨m, hm⟩
    rw [hC, hD, Nat.mul_assoc 2 t m] at hm
    refine ⟨(u) / 2, ?_⟩
    omega
  have h2Ku : 2 ∣ K / u := by
    rcases hDKuC with ⟨m, hm⟩
    rw [hC, hD, Nat.mul_assoc 2 t m] at hm
    refine ⟨(K / u) / 2, ?_⟩
    omega
  let a : ℕ := u / 2
  let b : ℕ := (K / u) / 2
  have hu2 : u = 2 * a := by dsimp only [a]; omega
  have hv2 : K / u = 2 * b := by dsimp only [b]; omega
  have huKu : u * (K / u) = K := Nat.mul_div_cancel' hu_dvd
  have hab : a * b = K' := by
    have h4 : 4 * (a * b) = 4 * K' := by
      calc
        4 * (a * b) = (2 * a) * (2 * b) := by ring
        _ = u * (K / u) := by rw [← hu2, ← hv2]
        _ = K := huKu
        _ = 4 * K' := hK
    omega
  have ha_pos : 0 < a := by omega
  have ha_dvd : a ∣ K' := ⟨b, hab.symm⟩
  have hb_eq : K' / a = b := by
    rw [← hab, Nat.mul_div_cancel_left b ha_pos]
  have ha_sq : a * a ≤ K' := by
    have h4 : 4 * (a * a) ≤ 4 * K' := by
      calc
        4 * (a * a) = (2 * a) * (2 * a) := by ring
        _ = u * u := by rw [← hu2]
        _ ≤ K := hu_sq
        _ = 4 * K' := hK
    omega
  have ht_a : t ∣ a + 1679616 * (r - 1) := by
    rcases hDuC with ⟨m, hm⟩
    rw [hu2, hC, hD, Nat.mul_assoc 2 t m] at hm
    refine ⟨m, ?_⟩
    omega
  have ht_b : t ∣ K' / a + 1679616 * (r - 1) := by
    rw [hb_eq]
    rcases hDKuC with ⟨m, hm⟩
    rw [hv2, hC, hD, Nat.mul_assoc 2 t m] at hm
    refine ⟨m, ?_⟩
    omega
  have hx_eq : x = (a + 1679616 * (r - 1)) / t := by
    dsimp only [x]
    rw [hu2, hC, hD]
    have hnum : 2 * a + 2 * 1679616 * (r - 1) = 2 * (a + 1679616 * (r - 1)) := by ring
    rw [hnum, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
  have hy_eq : y = (K' / a + 1679616 * (r - 1)) / t := by
    dsimp only [y]
    rw [hb_eq, hv2, hC, hD]
    have hnum : 2 * b + 2 * 1679616 * (r - 1) = 2 * (b + 1679616 * (r - 1)) := by ring
    rw [hnum, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
  have htx : t * x = a + 1679616 * (r - 1) := by
    rw [hx_eq]
    exact Nat.mul_div_cancel' ht_a
  have hty : t * y = b + 1679616 * (r - 1) := by
    rw [hy_eq, hb_eq]
    rw [hb_eq] at ht_b
    exact Nat.mul_div_cancel' ht_b
  have ha_min : t * (r + 1) ≤ a + 1679616 * (r - 1) := by
    rw [← htx]
    exact Nat.mul_le_mul_left t (Nat.succ_le_of_lt hrx)
  have hr_le' : r ≤ 5038846 := by
    by_contra hgt
    have hcases : r = 5038847 ∨ r = 5038848 ∨ r = 5038849 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [K', t] at ha_sq ha_min
      have ha_ge : 8463328042752 ≤ a := by omega
      have hsq : 8463328042752 * 8463328042752 ≤ a * a := Nat.mul_le_mul ha_ge ha_ge
      omega
    · dsimp only [K', t] at ha_sq ha_min
      have ha_ge : 8463334761216 ≤ a := by omega
      have hsq : 8463334761216 * 8463334761216 ≤ a * a := Nat.mul_le_mul ha_ge ha_ge
      omega
    · dsimp only [K', t] at ha_sq ha_min
      have ha_ge : 8463341479682 ≤ a := by omega
      have hsq : 8463341479682 * 8463341479682 ≤ a * a := Nat.mul_le_mul ha_ge ha_ge
      omega
  have hr1 : 1 ≤ r := by omega
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have hId_z : (1679616 : ℤ) * ((r : ℤ) - 1) * ((x : ℤ) - 1) * ((y : ℤ) - 1) =
      (1679615 : ℤ) * (r : ℤ) * (x : ℤ) * (y : ℤ) + 1 := by
    have htz : ((r : ℤ) - 1679616) ≠ 0 := by omega
    apply mul_left_cancel₀ htz
    have h1 : (t : ℤ) * (x : ℤ) = (a : ℤ) + 1679616 * ((r : ℤ) - 1) := by
      have h : ((t * x : ℕ) : ℤ) = ((a + 1679616 * (r - 1) : ℕ) : ℤ) := congrArg Nat.cast htx
      push_cast [Nat.cast_sub hr1] at h
      exact h
    have h2 : (t : ℤ) * (y : ℤ) = (b : ℤ) + 1679616 * ((r : ℤ) - 1) := by
      have h : ((t * y : ℕ) : ℤ) = ((b + 1679616 * (r - 1) : ℕ) : ℤ) := congrArg Nat.cast hty
      push_cast [Nat.cast_sub hr1] at h
      exact h
    have h3 : (a : ℤ) * (b : ℤ) = 1679616 * 1679615 * (r : ℤ) * ((r : ℤ) - 1) + (t : ℤ) := by
      have h : ((a * b : ℕ) : ℤ) = ((1679616 * 1679615 * r * (r - 1) + t : ℕ) : ℤ) :=
        congrArg Nat.cast hab
      push_cast [Nat.cast_sub hr1] at h
      exact h
    have h4 : (t : ℤ) = (r : ℤ) - 1679616 := by
      have h : ((t : ℕ) : ℤ) = ((r - 1679616 : ℕ) : ℤ) := rfl
      rw [h, Nat.cast_sub (by omega : 1679616 ≤ r)]
      norm_num
    have ha_z : (a : ℤ) = ((r : ℤ) - 1679616) * (x : ℤ) - 1679616 * ((r : ℤ) - 1) := by
      rw [h4] at h1; linarith
    have hb_z : (b : ℤ) = ((r : ℤ) - 1679616) * (y : ℤ) - 1679616 * ((r : ℤ) - 1) := by
      rw [h4] at h2; linarith
    rw [ha_z, hb_z, h4] at h3
    linear_combination h3
  have hId_nat : 1679616 * (r - 1) * (x - 1) * (y - 1) = 1679615 * r * x * y + 1 := by
    have hcast :
        ((1679616 * (r - 1) * (x - 1) * (y - 1) : ℕ) : ℤ) =
        ((1679615 * r * x * y + 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hr1, Nat.cast_sub hx1, Nat.cast_sub hy1]
      exact hId_z
    exact Int.ofNat.inj hcast
  have hrP : r.Prime := hPrime r (by simp)
  have hxP : x.Prime := hPrime x (by simp)
  have hyP : y.Prime := hPrime y (by simp)
  have hr5 : r % 5 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hr1 (hNoDvd 5 (by simp) r (by simp))
  have hr7 : r % 7 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hr1 (hNoDvd 7 (by simp) r (by simp))
  have hr37 : r % 37 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hr1 (hNoDvd 37 (by simp) r (by simp))
  have hr1297 : r % 1297 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hr1 (hNoDvd 1297 (by simp) r (by simp))
  have hx5 : x % 5 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hx1 (hNoDvd 5 (by simp) x (by simp))
  have hx7 : x % 7 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hx1 (hNoDvd 7 (by simp) x (by simp))
  have hx37 : x % 37 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hx1 (hNoDvd 37 (by simp) x (by simp))
  have hx1297 : x % 1297 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hx1 (hNoDvd 1297 (by simp) x (by simp))
  have hxr : x % r ≠ 1 := mod_ne_one_of_not_dvd_sub_one hx1 (hNoDvd r (by simp) x (by simp))
  have hy5 : y % 5 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd 5 (by simp) y (by simp))
  have hy7 : y % 7 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd 7 (by simp) y (by simp))
  have hy37 : y % 37 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd 37 (by simp) y (by simp))
  have hy1297 : y % 1297 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd 1297 (by simp) y (by simp))
  have hyr : y % r ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd r (by simp) y (by simp))
  have hyx : y % x ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd x (by simp) y (by simp))
  rw [hx_eq] at hrx hxP hx5 hx7 hx37 hx1297 hxr
  rw [hy_eq] at hyP hy5 hy7 hy37 hy1297 hyr
  rw [hx_eq, hy_eq] at hxy hyx hId_nat
  exact hRed r hr_ge' hr_le' hrP hr5 hr7 hr37 hr1297 a ha_pos ha_dvd ha_sq ha_min ht_a ht_b
    hrx hxy hxP hyP hx5 hx7 hx37 hx1297 hxr hy5 hy7 hy37 hy1297 hyr hyx hId_nat

end P411Helper


theorem goal_conditional (hRed : P411Helper.ReducedDivisorProblem) : (
  ∀ p q r : ℕ,
      p ∈ ({37,47,53,59,67,73,79,83,89} : Finset ℕ) →
      (p = 37 ∧ q = 1297) →
      p < q → q < r → q ≤ 5185 → r ≤ 5038849 →
      (p = 37 → 1297 ≤ q) → (p = 37 → q = 1297 → 1679619 ≤ r) →
      (72 * (p - 1) - 70 * p) * q ≤ 72 * (p - 1) * 4 + 2 →
      70 * p * q < 72 * (p - 1) * (q - 1) →
      (72 * (p - 1) * (q - 1) - 70 * p * q) * r ≤ 72 * (p - 1) * (q - 1) * 3 + 2 →
      let B := 70 * p * q * r
      let C := 72 * (p - 1) * (q - 1) * (r - 1)
      B < C →
      let D := C - B
      let K := C * B + 2 * D
      ∀ u : ℕ, 0 < u → u ∣ K → u * u ≤ K →
        D ∣ u + C → D ∣ K / u + C →
        let x := (u + C) / D
        let y := (K / u + C) / D
        r < x → x < y →
        (∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), t.Prime) →
        (∀ s ∈ ({5,7,p,q,r,x,y} : Finset ℕ),
          ∀ t ∈ ({5,7,p,q,r,x,y} : Finset ℕ), ¬s ∣ t - 1) →
        64 ∣ 35 * p * q * r * x * y + 1 → False
) :=
  by
    exact P411Helper.goal_of_reduced hRed


#print axioms goal_conditional

end ProofMesh.Node_p411_seven_37_1297_divisor_certificate
end
