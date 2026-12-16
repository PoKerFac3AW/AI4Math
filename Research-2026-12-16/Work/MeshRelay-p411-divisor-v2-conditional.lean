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

def ReducedDivisorRange (lo hi : ℕ) : Prop :=
  ∀ r : ℕ,
    lo ≤ r → r ≤ hi →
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

lemma reduced_of_split {lo mid hi : ℕ}
    (h1 : ReducedDivisorRange lo mid)
    (h2 : ReducedDivisorRange (mid + 1) hi) :
    ReducedDivisorRange lo hi := by
  intro r hlo hhi
  by_cases hle : r ≤ mid
  · exact h1 r hlo hle
  · exact h2 r (by omega) hhi

/-! ### Kernel-verifiable Pratt primality + divisor certificate engine (standard axioms only) -/

def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let half := powModAux a m fuel (e / 2)
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

lemma powModAux_eq (a m : ℕ) :
    ∀ fuel e, e < 2 ^ fuel → powModAux a m fuel e = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ fuel ih =>
    intro e he
    rw [powModAux]
    by_cases h0 : e = 0
    · rw [ite_eq_left h0, h0, pow_zero]
    · rw [ite_eq_right h0]
      dsimp only
      have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [ih (e / 2) hlt]
      have hsq : ((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      by_cases hev : e % 2 = 0
      · rw [ite_eq_left hev]
        have he_eq : 2 * (e / 2) = e := by omega
        rw [he_eq]
      · rw [ite_eq_right hev]
        have hmul : (a ^ (2 * (e / 2)) % m * a) % m = (a ^ (2 * (e / 2)) * a) % m := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [hmul, ← pow_succ]
        have he_eq : 2 * (e / 2) + 1 = e := by omega
        rw [he_eq]

def powMod (a e m : ℕ) : ℕ :=
  powModAux a m 128 e

lemma powMod_eq {a e m : ℕ} (he : e < 2 ^ 128) :
    powMod a e m = a ^ e % m :=
  powModAux_eq a m 128 e he

def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodPow rest

lemma exists_mem_of_prime_dvd_prodPow {q : ℕ} (hq : q.Prime) :
    ∀ facs : List (ℕ × ℕ),
      (∀ qe ∈ facs, qe.1.Prime) →
      q ∣ prodPow facs →
      ∃ e : ℕ, (q, e) ∈ facs := by
  intro facs
  induction facs with
  | nil =>
    intro _ hdvd
    simp only [prodPow] at hdvd
    exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (by have := hq.two_le; omega)
  | cons hd rest ih =>
    rcases hd with ⟨p, e⟩
    intro hP hdvd
    simp only [prodPow] at hdvd
    have hp : p.Prime := hP (p, e) (List.mem_cons.mpr (Or.inl rfl))
    rcases hq.dvd_mul.mp hdvd with hqpe | hqrest
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow hqpe
      have hEq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst hEq
      exact ⟨e, List.mem_cons.mpr (Or.inl rfl)⟩
    · obtain ⟨e', he'⟩ := ih (fun qe hmem => hP qe (List.mem_cons.mpr (Or.inr hmem))) hqrest
      exact ⟨e', List.mem_cons.mpr (Or.inr he')⟩

def checkTrialDivs (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if k + 1 ≤ 1 then true
    else (p % (k + 1) != 0) && checkTrialDivs p k

lemma checkTrialDivs_sound (p : ℕ) :
    ∀ k d : ℕ, checkTrialDivs p k = true → 1 < d → d ≤ k → ¬ d ∣ p := by
  intro k
  induction k with
  | zero =>
    intro d _ h1 hle
    omega
  | succ k ih =>
    intro d hchk h1 hle
    rw [checkTrialDivs] at hchk
    by_cases hk : k + 1 ≤ 1
    · omega
    · rw [ite_eq_right hk, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hnd, hrest⟩
      by_cases hdk : d = k + 1
      · subst hdk
        rw [bne_iff_ne] at hnd
        intro hdvd
        exact hnd (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih d hrest h1 (by omega)

lemma prime_of_no_proper_dvd {p : ℕ} (hp2 : 2 ≤ p)
    (hnd : ∀ d : ℕ, 1 < d → d < p → ¬ d ∣ p) : p.Prime := by
  have hp1 : p ≠ 1 := by omega
  have hminP : (Nat.minFac p).Prime := Nat.minFac_prime hp1
  have hmin_dvd : Nat.minFac p ∣ p := Nat.minFac_dvd p
  have hmin_gt1 : 1 < Nat.minFac p := hminP.one_lt
  have hmin_le : Nat.minFac p ≤ p := Nat.le_of_dvd (by omega) hmin_dvd
  have hmin_eq : Nat.minFac p = p := by
    by_contra hne
    exact hnd (Nat.minFac p) hmin_gt1 (by omega) hmin_dvd
  rw [← hmin_eq]
  exact hminP

lemma prime_of_lucas {p a : ℕ} {facs : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p)
    (ha1 : a ^ (p - 1) % p = 1)
    (hprod : prodPow facs = p - 1)
    (hfacs : ∀ qe ∈ facs, 0 < qe.2 ∧ qe.1.Prime ∧ a ^ ((p - 1) / qe.1) % p ≠ 1) :
    p.Prime := by
  have hcop : Nat.Coprime a p := by
    let g := Nat.gcd a p
    have hga : g ∣ a := Nat.gcd_dvd_left a p
    have hgp : g ∣ p := Nat.gcd_dvd_right a p
    have hgpow : g ∣ a ^ (p - 1) := dvd_pow hga (by omega)
    have hdivmod : p * (a ^ (p - 1) / p) + 1 = a ^ (p - 1) := by
      have h := Nat.div_add_mod (a ^ (p - 1)) p
      rw [ha1] at h
      exact h
    have hg1 : g ∣ 1 := by
      rw [← hdivmod] at hgpow
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hgp _)).mp hgpow
    exact Nat.eq_one_of_dvd_one hg1
  have : NeZero p := ⟨by omega⟩
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow_val : ∀ k : ℕ, (((u ^ k : (ZMod p)ˣ) : ZMod p)) = ((a ^ k : ℕ) : ZMod p) := by
    intro k
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    push_cast
    rfl
  have hu_pow : u ^ (p - 1) = 1 := by
    apply Units.ext
    rw [hu_pow_val, Units.val_one]
    have hh : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ha1, Nat.mod_eq_of_lt (by omega : 1 < p)]
    simpa only [Nat.cast_one] using hh
  have hm_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hm_le : orderOf u ≤ p - 1 := Nat.le_of_dvd (by omega) hm_dvd
  have hm_eq : orderOf u = p - 1 := by
    by_contra hne
    have hm_lt : orderOf u < p - 1 := by omega
    have hm_pos : 0 < orderOf u := Nat.pos_of_dvd_of_pos hm_dvd (by omega)
    let k := (p - 1) / orderOf u
    have hmk : orderOf u * k = p - 1 := Nat.mul_div_cancel' hm_dvd
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k ≤ 1 := by omega
      have : orderOf u * k ≤ orderOf u * 1 := Nat.mul_le_mul_left _ hk1
      omega
    let q := Nat.minFac k
    have hqP : q.Prime := Nat.minFac_prime (by omega)
    have hqk : q ∣ k := Nat.minFac_dvd k
    have hq_prod : q ∣ prodPow facs := by
      rw [hprod]
      exact dvd_trans hqk ⟨orderOf u, by rw [← hmk, mul_comm]⟩
    obtain ⟨e, hqe⟩ := exists_mem_of_prime_dvd_prodPow hqP facs (fun qe h => (hfacs qe h).2.1) hq_prod
    have hnot1 : a ^ ((p - 1) / q) % p ≠ 1 := (hfacs (q, e) hqe).2.2
    rcases hqk with ⟨r, hr⟩
    have hdiv_q : (p - 1) / q = orderOf u * r := by
      have hpq : p - 1 = q * (orderOf u * r) := by
        rw [← hmk, hr]
        ring
      rw [hpq, Nat.mul_div_cancel_left _ hqP.pos]
    have hm_dvd_q : orderOf u ∣ (p - 1) / q := ⟨r, hdiv_q⟩
    have huq : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hm_dvd_q
    have hval : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      have h := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) huq
      rw [hu_pow_val, Units.val_one] at h
      simpa only [Nat.cast_one] using h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < p)] at hval
    exact hnot1 hval
  have hcard_le : p - 1 ≤ Nat.totient p := by
    have hdvd : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    have hle : orderOf u ≤ Fintype.card (ZMod p)ˣ := Nat.le_of_dvd Fintype.card_pos hdvd
    rw [hm_eq, ZMod.card_units_eq_totient] at hle
    exact hle
  refine prime_of_no_proper_dvd hp2 ?_
  intro d hd1 hdp hdvd
  have hsub : (Finset.range p).filter p.Coprime ⊆ ((Finset.range p).erase 0).erase d := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_, hx.1⟩
    · intro hxd
      subst x
      have hcop_d : Nat.Coprime p d := hx.2
      have hgcd : d ∣ Nat.gcd p d := Nat.dvd_gcd hdvd (dvd_refl d)
      rw [hcop_d.gcd_eq_one] at hgcd
      have := Nat.le_of_dvd (by norm_num) hgcd
      omega
    · intro hx0
      subst hx0
      have hcop_0 : Nat.Coprime p 0 := hx.2
      rw [Nat.coprime_zero_right] at hcop_0
      omega
  have hcard_tot : Nat.totient p ≤ (((Finset.range p).erase 0).erase d).card := by
    rw [Nat.totient]
    exact Finset.card_le_card hsub
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hd_mem : d ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hdp⟩
  rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range] at hcard_tot
  omega

inductive PrimeStep : Type
  | small (p : ℕ) : PrimeStep
  | lucas (p a : ℕ) (facs : List (ℕ × ℕ)) : PrimeStep

def bankPrimes : List PrimeStep → List ℕ → List ℕ
  | [], known => known
  | PrimeStep.small p :: rest, known => bankPrimes rest (p :: known)
  | PrimeStep.lucas p _ _ :: rest, known => bankPrimes rest (p :: known)

def checkBank : List PrimeStep → List ℕ → Bool
  | [], _ => true
  | PrimeStep.small p :: rest, known =>
    decide (2 ≤ p) && checkTrialDivs p (p - 1) && checkBank rest (p :: known)
  | PrimeStep.lucas p a facs :: rest, known =>
    decide (2 ≤ p) &&
    decide (p < 2 ^ 128) &&
    (powMod a (p - 1) p == 1) &&
    (prodPow facs == p - 1) &&
    facs.all (fun qe =>
      decide (0 < qe.2) &&
      known.any (fun x => x == qe.1) &&
      (powMod a ((p - 1) / qe.1) p != 1)) &&
    checkBank rest (p :: known)

lemma checkBank_sound :
    ∀ (bank : List PrimeStep) (known : List ℕ),
      (∀ q ∈ known, q.Prime) →
      checkBank bank known = true →
      ∀ q ∈ bankPrimes bank known, q.Prime := by
  intro bank
  induction bank with
  | nil =>
    intro known hknown _
    exact hknown
  | cons step rest ih =>
    intro known hknown hchk
    cases step with
    | small p =>
      simp only [checkBank, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hp2, htrial⟩, hrest⟩
      have hpP : p.Prime := prime_of_no_proper_dvd hp2 (fun d h1 hlt =>
        checkTrialDivs_sound p (p - 1) d htrial h1 (by omega))
      refine ih (p :: known) ?_ hrest
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hpP
      · exact hknown q hmem
    | lucas p a facs =>
      simp only [checkBank, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hp2, hplt⟩, ha1⟩, hprod⟩, hall⟩, hrest⟩
      have ha1' : a ^ (p - 1) % p = 1 := by
        rw [← powMod_eq (by omega : p - 1 < 2 ^ 128)]
        exact ha1
      have hfacs_ok : ∀ qe ∈ facs, 0 < qe.2 ∧ qe.1.Prime ∧ a ^ ((p - 1) / qe.1) % p ≠ 1 := by
        intro qe hmem
        have hqe := List.all_eq_true.mp hall qe hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hqe
        rcases hqe with ⟨⟨hepos, hkn⟩, hpowne⟩
        obtain ⟨x, hxmem, hxeq⟩ := List.any_eq_true.mp hkn
        rw [beq_iff_eq] at hxeq
        have hqP : qe.1.Prime := hxeq ▸ hknown x hxmem
        have hdiv_lt : (p - 1) / qe.1 < 2 ^ 128 :=
          lt_of_le_of_lt (Nat.div_le_self (p - 1) qe.1) (by omega)
        rw [powMod_eq hdiv_lt] at hpowne
        exact ⟨hepos, hqP, hpowne⟩
      have hpP : p.Prime := prime_of_lucas hp2 ha1' hprod hfacs_ok
      refine ih (p :: known) ?_ hrest
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hpP
      · exact hknown q hmem

lemma exists_pow_mul_of_dvd_prime_pow_mul {p e m a : ℕ} (hp : p.Prime)
    (hdvd : a ∣ p ^ e * m) :
    ∃ k ≤ e, ∃ b, b ∣ m ∧ a = p ^ k * b := by
  induction e generalizing a with
  | zero =>
    refine ⟨0, le_refl 0, a, ?_, by simp⟩
    simpa using hdvd
  | succ e ih =>
    by_cases hpa : p ∣ a
    · rcases hpa with ⟨a', rfl⟩
      have hdvd' : a' ∣ p ^ e * m := by
        rw [pow_succ', mul_assoc] at hdvd
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
      obtain ⟨k, hk, b, hbm, rfl⟩ := ih hdvd'
      refine ⟨k + 1, Nat.succ_le_succ hk, b, hbm, ?_⟩
      rw [pow_succ', mul_assoc]
    · have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hpa).symm
      have hdvd' : a ∣ p ^ e * m := by
        rw [pow_succ', mul_assoc] at hdvd
        exact hcop.dvd_of_dvd_mul_left hdvd
      obtain ⟨k, hk, b, hbm, rfl⟩ := ih hdvd'
      exact ⟨k, Nat.le_succ_of_le hk, b, hbm, rfl⟩

def checkDivisorLeaf (r a : ℕ) (wits : List (ℕ × ℕ)) : Bool :=
  let t := r - 1679616
  let K' := 1679616 * 1679615 * r * (r - 1) + t
  if (a == 0) || decide (K' < a * a) then true
  else if decide (a + 1679616 * (r - 1) < t * (r + 1)) then true
  else if ((a + 1679616 * (r - 1)) % t != 0) then true
  else if ((K' / a + 1679616 * (r - 1)) % t != 0) then true
  else
    let x := (a + 1679616 * (r - 1)) / t
    let y := (K' / a + 1679616 * (r - 1)) / t
    if decide (x ≤ r) || decide (y ≤ x) then true
    else if (x % 5 == 1) || (x % 7 == 1) || (x % 37 == 1) || (x % 1297 == 1) || (x % r == 1) then true
    else if (y % 5 == 1) || (y % 7 == 1) || (y % 37 == 1) || (y % 1297 == 1) || (y % r == 1) || (y % x == 1) then true
    else
      wits.any (fun aw =>
        (aw.1 == a) && decide (1 < aw.2) &&
          ((decide (aw.2 < x) && (x % aw.2 == 0)) || (decide (aw.2 < y) && (y % aw.2 == 0))))

lemma checkDivisorLeaf_sound {r a : ℕ} {wits : List (ℕ × ℕ)}
    (hchk : checkDivisorLeaf r a wits = true) :
    let t := r - 1679616
    let K' := 1679616 * 1679615 * r * (r - 1) + t
    0 < a → a * a ≤ K' →
    t * (r + 1) ≤ a + 1679616 * (r - 1) →
    t ∣ a + 1679616 * (r - 1) →
    t ∣ K' / a + 1679616 * (r - 1) →
    let x := (a + 1679616 * (r - 1)) / t
    let y := (K' / a + 1679616 * (r - 1)) / t
    r < x → x < y →
    x.Prime → y.Prime →
    x % 5 ≠ 1 → x % 7 ≠ 1 → x % 37 ≠ 1 → x % 1297 ≠ 1 → x % r ≠ 1 →
    y % 5 ≠ 1 → y % 7 ≠ 1 → y % 37 ≠ 1 → y % 1297 ≠ 1 → y % r ≠ 1 → y % x ≠ 1 →
    False := by
  intro t K' ha_pos ha_sq ha_min ht_a ht_b x y hrx hxy hxP hyP
    hx5 hx7 hx37 hx1297 hxr hy5 hy7 hy37 hy1297 hyr hyx
  unfold checkDivisorLeaf at hchk
  dsimp only at hchk
  have h1 : ((a == 0) || decide (K' < a * a)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  have h2 : decide (a + 1679616 * (r - 1) < t * (r + 1)) = false := by
    simp only [decide_eq_false_iff_not]; omega
  have h3 : ((a + 1679616 * (r - 1)) % t != 0) = false := by
    simp only [bne_eq_false_iff_eq]
    exact Nat.mod_eq_zero_of_dvd ht_a
  have h4 : ((K' / a + 1679616 * (r - 1)) % t != 0) = false := by
    simp only [bne_eq_false_iff_eq]
    exact Nat.mod_eq_zero_of_dvd ht_b
  have h5 : (decide (x ≤ r) || decide (y ≤ x)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  have h6 : ((x % 5 == 1) || (x % 7 == 1) || (x % 37 == 1) || (x % 1297 == 1) || (x % r == 1)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨hx5, hx7⟩, hx37⟩, hx1297⟩, hxr⟩
  have h7 : ((y % 5 == 1) || (y % 7 == 1) || (y % 37 == 1) || (y % 1297 == 1) || (y % r == 1) || (y % x == 1)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨hy5, hy7⟩, hy37⟩, hy1297⟩, hyr⟩, hyx⟩
  change (if ((a == 0) || decide (K' < a * a)) = true then true
    else if decide (a + 1679616 * (r - 1) < t * (r + 1)) = true then true
    else if ((a + 1679616 * (r - 1)) % t != 0) = true then true
    else if ((K' / a + 1679616 * (r - 1)) % t != 0) = true then true
    else if (decide (x ≤ r) || decide (y ≤ x)) = true then true
    else if ((x % 5 == 1) || (x % 7 == 1) || (x % 37 == 1) || (x % 1297 == 1) || (x % r == 1)) = true then true
    else if ((y % 5 == 1) || (y % 7 == 1) || (y % 37 == 1) || (y % 1297 == 1) || (y % r == 1) || (y % x == 1)) = true then true
    else wits.any (fun aw =>
      (aw.1 == a) && decide (1 < aw.2) &&
        ((decide (aw.2 < x) && (x % aw.2 == 0)) || (decide (aw.2 < y) && (y % aw.2 == 0))))) = true at hchk
  rw [h1, h2, h3, h4, h5, h6, h7] at hchk
  simp only [Bool.false_eq_true, ite_false] at hchk
  obtain ⟨⟨a', d⟩, _, hcond⟩ := List.any_eq_true.mp hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨_, hd1⟩, ⟨hdx, hxmod⟩ | ⟨hdy, hymod⟩⟩
  · have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hxmod
    rcases hxP.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
  · have hdvd : d ∣ y := Nat.dvd_of_mod_eq_zero hymod
    rcases hyP.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

def checkDivisorsPow (K' p : ℕ) (cont : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, acc => cont acc
  | k + 1, acc =>
    cont acc &&
    (if decide (K' < (acc * p) * (acc * p)) then true
     else checkDivisorsPow K' p cont k (acc * p))

lemma checkDivisorsPow_sound (K' p : ℕ) (cont : ℕ → Bool)
    (hp_pos : 1 ≤ p) :
    ∀ (e acc : ℕ),
      checkDivisorsPow K' p cont e acc = true →
      ∀ (k b : ℕ), k ≤ e → 1 ≤ b → (acc * p ^ k * b) * (acc * p ^ k * b) ≤ K' →
      cont (acc * p ^ k) = true := by
  intro e
  induction e with
  | zero =>
    intro acc hchk k b hk _ _
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [checkDivisorsPow] using hchk
  | succ e ih =>
    intro acc hchk k b hk hb hsq
    rw [checkDivisorsPow, Bool.and_eq_true] at hchk
    rcases hchk with ⟨h0, hrest⟩
    cases k with
    | zero =>
      simpa using h0
    | succ k =>
      have hge1 : 1 ≤ p ^ k * b := Nat.mul_pos (Nat.pow_pos (by omega)) hb
      have hle_val : acc * p ≤ acc * p ^ (k + 1) * b := by
        have h1 : acc * p ^ (k + 1) * b = (acc * p) * (p ^ k * b) := by
          rw [pow_succ']; ring
        rw [h1]
        exact Nat.le_mul_of_pos_right (acc * p) hge1
      have hsq_le : (acc * p) * (acc * p) ≤ K' :=
        le_trans (Nat.mul_le_mul hle_val hle_val) hsq
      have hnot_gt : decide (K' < (acc * p) * (acc * p)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hnot_gt] at hrest
      simp only [Bool.false_eq_true, ite_false] at hrest
      have hsq' : ((acc * p) * p ^ k * b) * ((acc * p) * p ^ k * b) ≤ K' := by
        have hEq : (acc * p) * p ^ k * b = acc * p ^ (k + 1) * b := by
          rw [pow_succ']; ring
        rw [hEq]
        exact hsq
      have hres := ih (acc * p) hrest k b (by omega) hb hsq'
      have hEq2 : (acc * p) * p ^ k = acc * p ^ (k + 1) := by
        rw [pow_succ']; ring
      rw [hEq2] at hres
      exact hres

def checkDivisorsAux (r K' : ℕ) (wits : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ → Bool
  | [], acc => checkDivisorLeaf r acc wits
  | (p, e) :: rest, acc =>
    checkDivisorsPow K' p (checkDivisorsAux r K' wits rest) e acc

lemma checkDivisorsAux_sound (r K' : ℕ) (wits : List (ℕ × ℕ)) :
    ∀ (facs : List (ℕ × ℕ)) (acc : ℕ),
      (∀ qe ∈ facs, qe.1.Prime) →
      checkDivisorsAux r K' wits facs acc = true →
      ∀ (b : ℕ), 0 < b → b ∣ prodPow facs →
      (acc * b) * (acc * b) ≤ K' →
      checkDivisorLeaf r (acc * b) wits = true := by
  intro facs
  induction facs with
  | nil =>
    intro acc _ hchk b hb hdvd _
    simp only [prodPow] at hdvd
    have hb1 : b = 1 := Nat.eq_one_of_dvd_one hdvd
    subst hb1
    simpa [checkDivisorsAux] using hchk
  | cons hd rest ih =>
    rcases hd with ⟨p, e⟩
    intro acc hP hchk b hb hdvd hsq
    have hp : p.Prime := hP (p, e) (List.mem_cons.mpr (Or.inl rfl))
    simp only [prodPow] at hdvd
    obtain ⟨k, hk, b', hb'dvd, rfl⟩ := exists_pow_mul_of_dvd_prime_pow_mul hp hdvd
    have hb'pos : 0 < b' := by
      by_contra h0
      have hb'0 : b' = 0 := by omega
      subst hb'0
      simp at hb
    simp only [checkDivisorsAux] at hchk
    have hsq' : (acc * p ^ k * b') * (acc * p ^ k * b') ≤ K' := by
      have hEq : acc * p ^ k * b' = acc * (p ^ k * b') := by ring
      rw [hEq]
      exact hsq
    have hnext := checkDivisorsPow_sound K' p (checkDivisorsAux r K' wits rest)
      (by have := hp.two_le; omega) e acc hchk k b' hk hb'pos hsq'
    have hleaf := ih (acc * p ^ k) (fun qe hmem => hP qe (List.mem_cons.mpr (Or.inr hmem)))
      hnext b' hb'pos hb'dvd hsq'
    have hEq : acc * p ^ k * b' = acc * (p ^ k * b') := by ring
    rw [hEq] at hleaf
    exact hleaf

inductive RCert : Type
  | modBad : RCert
  | comp (d : ℕ) : RCert
  | primeFac (facs : List (ℕ × ℕ)) (wits : List (ℕ × ℕ)) : RCert

def checkOne (known : List ℕ) (r : ℕ) : RCert → Bool
  | RCert.modBad =>
    (r % 5 == 1) || (r % 7 == 1) || (r % 37 == 1) || (r % 1297 == 1)
  | RCert.comp d =>
    decide (1 < d) && decide (d < r) && (r % d == 0)
  | RCert.primeFac facs wits =>
    let t := r - 1679616
    let K' := 1679616 * 1679615 * r * (r - 1) + t
    (prodPow facs == K') &&
    facs.all (fun qe => known.any (fun x => x == qe.1)) &&
    checkDivisorsAux r K' wits facs 1

lemma checkOne_sound (known : List ℕ) (hknown : ∀ q ∈ known, q.Prime)
    (r : ℕ) (c : RCert) (hchk : checkOne known r c = true) :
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
      False := by
  intro hrP hr5 hr7 hr37 hr1297 t K' a ha_pos ha_dvd ha_sq ha_min ht_a ht_b
    x y hrx hxy hxP hyP hx5 hx7 hx37 hx1297 hxr hy5 hy7 hy37 hy1297 hyr hyx _hId
  cases c with
  | modBad =>
    simp only [checkOne, Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with ((h | h) | h) | h
    · exact hr5 h
    · exact hr7 h
    · exact hr37 h
    · exact hr1297 h
  | comp d =>
    simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hd1, hdr⟩, hmod⟩
    have hdvd : d ∣ r := Nat.dvd_of_mod_eq_zero hmod
    rcases hrP.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
  | primeFac facs wits =>
    simp only [checkOne, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hprod, hall⟩, hdivs⟩
    have hfacP : ∀ qe ∈ facs, qe.1.Prime := by
      intro qe hmem
      have hkn := List.all_eq_true.mp hall qe hmem
      obtain ⟨q, hqmem, hqeq⟩ := List.any_eq_true.mp hkn
      rw [beq_iff_eq] at hqeq
      exact hqeq ▸ hknown q hqmem
    have ha_dvd_prod : a ∣ prodPow facs := by
      rw [hprod]
      exact ha_dvd
    have hleaf := checkDivisorsAux_sound r K' wits facs 1 hfacP hdivs a ha_pos ha_dvd_prod (by simpa using ha_sq)
    rw [one_mul] at hleaf
    exact checkDivisorLeaf_sound hleaf ha_pos ha_sq ha_min ht_a ht_b hrx hxy hxP hyP
      hx5 hx7 hx37 hx1297 hxr hy5 hy7 hy37 hy1297 hyr hyx

def checkRange (known : List ℕ) : ℕ → List RCert → Bool
  | _, [] => true
  | lo, c :: rest => checkOne known lo c && checkRange known (lo + 1) rest

lemma checkRange_sound (known : List ℕ) (hknown : ∀ q ∈ known, q.Prime) :
    ∀ (cs : List RCert) (lo : ℕ),
      checkRange known lo cs = true →
      ∀ r : ℕ, lo ≤ r → r < lo + cs.length →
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
          False := by
  intro cs
  induction cs with
  | nil =>
    intro lo _ r hlo hlt
    simp at hlt
    omega
  | cons c rest ih =>
    intro lo hchk r hlo hlt
    rw [checkRange, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hc, hrest⟩
    by_cases hEq : r = lo
    · subst hEq
      exact checkOne_sound known hknown r c hc
    · have hlo' : lo + 1 ≤ r := by omega
      have hlt' : r < (lo + 1) + rest.length := by
        simp only [List.length_cons] at hlt
        omega
      exact ih (lo + 1) hrest r hlo' hlt'

/-! ### Proved Concrete Chunk 1: `r ∈ [1679619, 1679650]` (32 integers, 2 surviving primes `1679627` & `1679633`) -/

def chunk1Bank : List PrimeStep :=
[
  PrimeStep.small 2,
  PrimeStep.small 5,
  PrimeStep.small 7,
  PrimeStep.lucas 281 3 [(2, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 563 2 [(2, 1), (281, 1)],
  PrimeStep.small 3,
  PrimeStep.small 97,
  PrimeStep.lucas 389 2 [(2, 2), (97, 1)],
  PrimeStep.small 17,
  PrimeStep.lucas 4999 3 [(2, 1), (3, 1), (7, 2), (17, 1)],
  PrimeStep.lucas 19997 2 [(2, 2), (4999, 1)],
  PrimeStep.small 11,
  PrimeStep.lucas 433 5 [(2, 4), (3, 3)],
  PrimeStep.lucas 2914957 2 [(2, 2), (3, 2), (11, 1), (17, 1), (433, 1)],
  PrimeStep.small 23,
  PrimeStep.lucas 2521 17 [(2, 3), (3, 2), (5, 1), (7, 1)],
  PrimeStep.lucas 1855457 3 [(2, 5), (23, 1), (2521, 1)],
  PrimeStep.lucas 25976399 7 [(2, 1), (7, 1), (1855457, 1)],
  PrimeStep.lucas 14136333708391200557257 5 [(2, 3), (3, 1), (389, 1), (19997, 1), (2914957, 1), (25976399, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.small 13,
  PrimeStep.small 113,
  PrimeStep.lucas 2939 2 [(2, 1), (13, 1), (113, 1)],
  PrimeStep.small 193,
  PrimeStep.lucas 3089 3 [(2, 4), (193, 1)],
  PrimeStep.small 19,
  PrimeStep.small 157,
  PrimeStep.small 73,
  PrimeStep.lucas 293 2 [(2, 2), (73, 1)],
  PrimeStep.lucas 92003 2 [(2, 1), (157, 1), (293, 1)],
  PrimeStep.small 29,
  PrimeStep.lucas 443 2 [(2, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 6203 2 [(2, 1), (7, 1), (443, 1)],
  PrimeStep.lucas 4317289 17 [(2, 3), (3, 1), (29, 1), (6203, 1)],
  PrimeStep.lucas 3637590018101987 2 [(2, 1), (19, 1), (241, 1), (92003, 1), (4317289, 1)]
]

def chunk1Certs : List RCert :=
[
  RCert.comp 3,
  RCert.comp 2,
  RCert.modBad,
  RCert.comp 2,
  RCert.modBad,
  RCert.comp 2,
  RCert.comp 3,
  RCert.modBad,
  RCert.primeFac [(563, 1), (14136333708391200557257, 1)] [],
  RCert.comp 2,
  RCert.comp 7,
  RCert.modBad,
  RCert.modBad,
  RCert.comp 2,
  RCert.primeFac [(241, 1), (2939, 1), (3089, 1), (3637590018101987, 1)] [(2939, 5)],
  RCert.comp 2,
  RCert.comp 5,
  RCert.modBad,
  RCert.modBad,
  RCert.comp 2,
  RCert.comp 13,
  RCert.comp 2,
  RCert.modBad,
  RCert.comp 2,
  RCert.comp 3,
  RCert.modBad,
  RCert.comp 5,
  RCert.modBad,
  RCert.comp 41,
  RCert.comp 2,
  RCert.comp 3,
  RCert.comp 2
]

lemma chunk1Bank_ok : checkBank chunk1Bank [] = true := by decide +kernel

lemma chunk1Range_ok : checkRange (bankPrimes chunk1Bank []) 1679619 chunk1Certs = true := by decide +kernel

lemma reduced_chunk1 : ReducedDivisorRange 1679619 1679650 := by
  have hknown : ∀ q ∈ bankPrimes chunk1Bank [], q.Prime :=
    checkBank_sound chunk1Bank [] (fun _ h => by simp at h) chunk1Bank_ok
  intro r hlo hhi
  exact checkRange_sound (bankPrimes chunk1Bank []) hknown chunk1Certs 1679619 chunk1Range_ok
    r hlo (by change r < 1679619 + 32; omega)

lemma reduced_of_tail (hTail : ReducedDivisorRange 1679651 5038846) :
    ReducedDivisorProblem :=
  reduced_of_split reduced_chunk1 hTail

end P411Helper

theorem goal_conditional (hTail : P411Helper.ReducedDivisorRange 1679651 5038846) : (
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
    exact P411Helper.goal_of_reduced (P411Helper.reduced_of_tail hTail)

#print axioms P411Helper.reduced_chunk1
#print axioms goal_conditional
end ProofMesh.Node_p411_seven_37_1297_divisor_certificate
end
