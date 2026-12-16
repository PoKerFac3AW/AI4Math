import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.NormNum.Basic
import Lean

/-!
Task ID: L-erdos-p411
Node ID: p411_seven_37_1297_divisor_certificate
Version: v5 (Built on verified v3-draft4 vj_7c08c28a669a45558e2058add5b40515 + Chunk 3 [1680151, 1681150])
Imports: Mathlib only (standard axioms: propext, Classical.choice, Quot.sound; NO native_decide)

Summary:
1. Preserves verbatim Codex's verified `relay-p411-e2-gemini-v3-draft4` engine, bulk auto-sieve,
   and proved Chunks 1–2 (`[1679619, 1680150]`).
2. Extends the deduplicated Pratt prime bank incrementally (reusing all 192 primes from Chunk 2,
   adding only new primes split into 3 small sub-banks) and proves 4 new 250-integer chunks
   covering `[1680151, 1681150]` (1,000 more integers) via `by decide +kernel`.
3. Advances the remaining open tail to `ReducedDivisorRange 1681151 5038846` (1,532 integers certified total).
-/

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


/-! ### Bulk Auto-Sieve (`autoExclude` + `checkRangeAuto`) for Sparse Range Certificates -/

def smallSievePrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def autoExclude (r : ℕ) : Bool :=
  (r % 5 == 1) || (r % 7 == 1) || (r % 37 == 1) || (r % 1297 == 1) ||
  smallSievePrimes.any (fun d => decide (1 < d) && decide (d < r) && (r % d == 0))

lemma autoExclude_sound (r : ℕ) (h : autoExclude r = true)
    (hrP : r.Prime)
    (hr5 : r % 5 ≠ 1) (hr7 : r % 7 ≠ 1) (hr37 : r % 37 ≠ 1) (hr1297 : r % 1297 ≠ 1) :
    False := by
  unfold autoExclude at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h5 | h7) | h37) | h1297) | hd
  · exact hr5 h5
  · exact hr7 h7
  · exact hr37 h37
  · exact hr1297 h1297
  · obtain ⟨d, _, hdcond⟩ := List.any_eq_true.mp hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdcond
    rcases hdcond with ⟨⟨hd1, hdr⟩, hmod⟩
    have hdvd : d ∣ r := Nat.dvd_of_mod_eq_zero hmod
    rcases hrP.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

def checkRangeAuto (known : List ℕ) (lo n : ℕ) (certs : List (ℕ × RCert)) : Bool :=
  match n with
  | 0 => true
  | n + 1 =>
    match autoExclude lo with
    | true => checkRangeAuto known (lo + 1) n certs
    | false =>
      match certs with
      | [] => false
      | (r', c) :: rest =>
        (r' == lo) && checkOne known lo c && checkRangeAuto known (lo + 1) n rest
termination_by structural n

lemma checkRangeAuto_sound (known : List ℕ) (hknown : ∀ q ∈ known, q.Prime) :
    ∀ (n lo : ℕ) (certs : List (ℕ × RCert)),
      checkRangeAuto known lo n certs = true →
      ∀ r : ℕ, lo ≤ r → r < lo + n →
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
  intro n
  induction n with
  | zero =>
    intro lo _ _ r hlo hlt
    omega
  | succ n ih =>
    intro lo certs hchk r hlo hlt hrP hr5 hr7 hr37 hr1297
    rw [checkRangeAuto.eq_def] at hchk
    dsimp only at hchk
    cases hauto : autoExclude lo
    · rw [hauto] at hchk
      dsimp only at hchk
      cases certs with
      | nil =>
        simp at hchk
      | cons head rest =>
        rcases head with ⟨_, c⟩
        dsimp only at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨_, hc⟩, hrest⟩
        by_cases hEq : r = lo
        · subst hEq
          exact checkOne_sound known hknown r c hc hrP hr5 hr7 hr37 hr1297
        · exact ih (lo + 1) rest hrest r (by omega) (by omega) hrP hr5 hr7 hr37 hr1297
    · rw [hauto] at hchk
      dsimp only at hchk
      by_cases hEq : r = lo
      · subst hEq
        exact False.elim (autoExclude_sound r hauto hrP hr5 hr7 hr37 hr1297)
      · exact ih (lo + 1) certs hchk r (by omega) (by omega) hrP hr5 hr7 hr37 hr1297

/-! ### Proved Chunk 2: `r ∈ [1679651, 1680150]` (500 integers, 32 sparse entries, 192 Pratt primes) -/

def chunk2BankA : List PrimeStep :=
[
  PrimeStep.small 2,
  PrimeStep.small 11,
  PrimeStep.small 3,
  PrimeStep.small 13,
  PrimeStep.small 19,
  PrimeStep.small 47,
  PrimeStep.lucas 283 3 [(2, 1), (3, 1), (47, 1)],
  PrimeStep.lucas 838813 2 [(2, 2), (3, 1), (13, 1), (19, 1), (283, 1)],
  PrimeStep.lucas 18453887 5 [(2, 1), (11, 1), (838813, 1)],
  PrimeStep.small 41,
  PrimeStep.small 79,
  PrimeStep.small 5,
  PrimeStep.small 7,
  PrimeStep.small 113,
  PrimeStep.lucas 227 2 [(2, 1), (113, 1)],
  PrimeStep.lucas 79451 6 [(2, 1), (5, 2), (7, 1), (227, 1)],
  PrimeStep.lucas 1129 11 [(2, 3), (3, 1), (47, 1)],
  PrimeStep.lucas 94837 2 [(2, 2), (3, 1), (7, 1), (1129, 1)],
  PrimeStep.lucas 8914679 7 [(2, 1), (47, 1), (94837, 1)],
  PrimeStep.lucas 431294455137497429 2 [(2, 2), (41, 1), (47, 1), (79, 1), (79451, 1), (8914679, 1)],
  PrimeStep.small 29,
  PrimeStep.lucas 433 5 [(2, 4), (3, 3)],
  PrimeStep.small 43,
  PrimeStep.small 17,
  PrimeStep.lucas 409 21 [(2, 3), (3, 1), (17, 1)],
  PrimeStep.small 109,
  PrimeStep.lucas 2617 5 [(2, 3), (3, 1), (109, 1)],
  PrimeStep.lucas 4281413 2 [(2, 2), (409, 1), (2617, 1)],
  PrimeStep.lucas 111316739 2 [(2, 1), (13, 1), (4281413, 1)],
  PrimeStep.lucas 5456746545781 7 [(2, 2), (3, 1), (5, 1), (19, 1), (43, 1), (111316739, 1)],
  PrimeStep.lucas 1225999986919891957 2 [(2, 2), (3, 2), (79, 2), (5456746545781, 1)],
  PrimeStep.lucas 3391 3 [(2, 1), (3, 1), (5, 1), (113, 1)],
  PrimeStep.lucas 33911 11 [(2, 1), (5, 1), (3391, 1)],
  PrimeStep.small 37,
  PrimeStep.lucas 2887 5 [(2, 1), (3, 1), (13, 1), (37, 1)],
  PrimeStep.lucas 1558981 2 [(2, 2), (3, 3), (5, 1), (2887, 1)],
  PrimeStep.lucas 467694301 11 [(2, 2), (3, 1), (5, 2), (1558981, 1)],
  PrimeStep.small 31,
  PrimeStep.lucas 1861 2 [(2, 2), (3, 1), (5, 1), (31, 1)],
  PrimeStep.lucas 2289031 3 [(2, 1), (3, 1), (5, 1), (41, 1), (1861, 1)],
  PrimeStep.lucas 8652537181 2 [(2, 2), (3, 3), (5, 1), (7, 1), (2289031, 1)],
  PrimeStep.lucas 274458158220096286332383 5 [(2, 1), (33911, 1), (467694301, 1), (8652537181, 1)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 1399 13 [(2, 1), (3, 1), (233, 1)],
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.small 23,
  PrimeStep.small 101,
  PrimeStep.lucas 607 3 [(2, 1), (3, 1), (101, 1)],
  PrimeStep.lucas 502597 2 [(2, 2), (3, 2), (23, 1), (607, 1)],
  PrimeStep.small 127,
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 4339 10 [(2, 1), (3, 2), (241, 1)],
  PrimeStep.lucas 449 3 [(2, 6), (7, 1)],
  PrimeStep.lucas 6287 7 [(2, 1), (7, 1), (449, 1)],
  PrimeStep.lucas 6928940423 5 [(2, 1), (127, 1), (4339, 1), (6287, 1)],
  PrimeStep.lucas 517208687826167867059 2 [(2, 1), (3, 2), (37, 1), (223, 1), (502597, 1), (6928940423, 1)],
  PrimeStep.small 131,
  PrimeStep.lucas 787 2 [(2, 1), (3, 1), (131, 1)],
  PrimeStep.small 83,
  PrimeStep.lucas 499 7 [(2, 1), (3, 1), (83, 1)],
  PrimeStep.lucas 1997 2 [(2, 2), (499, 1)],
  PrimeStep.lucas 2953 13 [(2, 3), (3, 2), (41, 1)],
  PrimeStep.lucas 29531 2 [(2, 1), (5, 1), (2953, 1)],
  PrimeStep.lucas 27168521 3 [(2, 3), (5, 1), (23, 1), (29531, 1)],
  PrimeStep.lucas 54337043 2 [(2, 1), (27168521, 1)],
  PrimeStep.small 67,
  PrimeStep.lucas 3217 5 [(2, 4), (3, 1), (67, 1)],
  PrimeStep.lucas 155863651 2 [(2, 1), (3, 1), (5, 2), (17, 1), (19, 1), (3217, 1)],
  PrimeStep.lucas 7959665678186238177047147 5 [(2, 1), (13, 1), (23, 1), (787, 1), (1997, 1), (54337043, 1), (155863651, 1)],
  PrimeStep.lucas 263 5 [(2, 1), (131, 1)],
  PrimeStep.lucas 1171 2 [(2, 1), (3, 2), (5, 1), (13, 1)],
  PrimeStep.lucas 32789 2 [(2, 2), (7, 1), (1171, 1)],
  PrimeStep.lucas 5902021 6 [(2, 2), (3, 2), (5, 1), (32789, 1)],
  PrimeStep.small 197,
  PrimeStep.lucas 4729 17 [(2, 3), (3, 1), (197, 1)],
  PrimeStep.lucas 3221 10 [(2, 2), (5, 1), (7, 1), (23, 1)],
  PrimeStep.lucas 3710593 7 [(2, 7), (3, 2), (3221, 1)],
  PrimeStep.lucas 315853097347 2 [(2, 1), (3, 2), (4729, 1), (3710593, 1)],
  PrimeStep.lucas 1895118584083 2 [(2, 1), (3, 1), (315853097347, 1)],
  PrimeStep.lucas 125077826549479 15 [(2, 1), (3, 1), (11, 1), (1895118584083, 1)],
  PrimeStep.lucas 509 2 [(2, 2), (127, 1)],
  PrimeStep.lucas 1019 2 [(2, 1), (509, 1)],
  PrimeStep.lucas 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)],
  PrimeStep.small 179,
  PrimeStep.lucas 1433 3 [(2, 3), (179, 1)],
  PrimeStep.lucas 604727 5 [(2, 1), (211, 1), (1433, 1)],
  PrimeStep.lucas 3628363 2 [(2, 1), (3, 1), (604727, 1)],
  PrimeStep.small 59,
  PrimeStep.small 97,
  PrimeStep.lucas 971 6 [(2, 1), (5, 1), (97, 1)],
  PrimeStep.lucas 401 3 [(2, 4), (5, 2)],
  PrimeStep.lucas 3209 3 [(2, 3), (401, 1)],
  PrimeStep.lucas 691607588563 3 [(2, 1), (3, 2), (11, 1), (19, 1), (59, 1), (971, 1), (3209, 1)],
  PrimeStep.lucas 10017877 2 [(2, 2), (3, 1), (11, 1), (29, 1), (2617, 1)],
  PrimeStep.lucas 360643573 2 [(2, 2), (3, 2), (10017877, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)]
]

def chunk2BankB : List PrimeStep :=
[
  PrimeStep.lucas 3767 5 [(2, 1), (7, 1), (269, 1)],
  PrimeStep.small 73,
  PrimeStep.small 199,
  PrimeStep.lucas 1013 3 [(2, 2), (11, 1), (23, 1)],
  PrimeStep.lucas 20261 2 [(2, 2), (5, 1), (1013, 1)],
  PrimeStep.lucas 2929776218839 3 [(2, 1), (3, 2), (7, 1), (73, 1), (79, 1), (199, 1), (20261, 1)],
  PrimeStep.lucas 22072934032733027 2 [(2, 1), (3767, 1), (2929776218839, 1)],
  PrimeStep.small 53,
  PrimeStep.lucas 41341 2 [(2, 2), (3, 1), (5, 1), (13, 1), (53, 1)],
  PrimeStep.small 149,
  PrimeStep.lucas 422267 2 [(2, 1), (13, 1), (109, 1), (149, 1)],
  PrimeStep.lucas 491 2 [(2, 1), (5, 1), (7, 2)],
  PrimeStep.lucas 983 5 [(2, 1), (491, 1)],
  PrimeStep.lucas 19661 2 [(2, 2), (5, 1), (983, 1)],
  PrimeStep.lucas 206441089831 12 [(2, 1), (3, 5), (5, 1), (29, 1), (149, 1), (19661, 1)],
  PrimeStep.small 107,
  PrimeStep.small 181,
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 1109 2 [(2, 2), (277, 1)],
  PrimeStep.lucas 41081 3 [(2, 3), (5, 1), (13, 1), (79, 1)],
  PrimeStep.lucas 82163 2 [(2, 1), (41081, 1)],
  PrimeStep.lucas 71646137 3 [(2, 3), (109, 1), (82163, 1)],
  PrimeStep.lucas 72304564999031 14 [(2, 1), (5, 1), (7, 1), (13, 1), (1109, 1), (71646137, 1)],
  PrimeStep.lucas 9677 2 [(2, 2), (41, 1), (59, 1)],
  PrimeStep.small 137,
  PrimeStep.small 167,
  PrimeStep.lucas 8099167 3 [(2, 1), (3, 1), (59, 1), (137, 1), (167, 1)],
  PrimeStep.lucas 32396669 2 [(2, 2), (8099167, 1)],
  PrimeStep.lucas 1051 7 [(2, 1), (3, 1), (5, 2), (7, 1)],
  PrimeStep.lucas 1297 10 [(2, 4), (3, 4)],
  PrimeStep.lucas 20753 3 [(2, 4), (1297, 1)],
  PrimeStep.lucas 6412552483 2 [(2, 1), (3, 1), (7, 2), (1051, 1), (20753, 1)],
  PrimeStep.lucas 74788322485276485721 7 [(2, 3), (3, 2), (5, 1), (32396669, 1), (6412552483, 1)],
  PrimeStep.lucas 443 2 [(2, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 887 5 [(2, 1), (443, 1)],
  PrimeStep.lucas 39103 5 [(2, 1), (3, 1), (7, 3), (19, 1)],
  PrimeStep.lucas 2411 6 [(2, 1), (5, 1), (241, 1)],
  PrimeStep.lucas 62687 5 [(2, 1), (13, 1), (2411, 1)],
  PrimeStep.lucas 877619 2 [(2, 1), (7, 1), (62687, 1)],
  PrimeStep.lucas 12286667 2 [(2, 1), (7, 1), (877619, 1)],
  PrimeStep.lucas 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)],
  PrimeStep.lucas 2039 7 [(2, 1), (1019, 1)],
  PrimeStep.lucas 4079 11 [(2, 1), (2039, 1)],
  PrimeStep.lucas 252899 2 [(2, 1), (31, 1), (4079, 1)],
  PrimeStep.lucas 434480483 2 [(2, 1), (859, 1), (252899, 1)],
  PrimeStep.lucas 281 3 [(2, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 563 2 [(2, 1), (281, 1)],
  PrimeStep.lucas 1063 3 [(2, 1), (3, 2), (59, 1)],
  PrimeStep.lucas 12757 2 [(2, 2), (3, 1), (1063, 1)],
  PrimeStep.lucas 1103 5 [(2, 1), (19, 1), (29, 1)],
  PrimeStep.lucas 2207 5 [(2, 1), (1103, 1)],
  PrimeStep.lucas 4767121 13 [(2, 4), (3, 3), (5, 1), (2207, 1)],
  PrimeStep.lucas 4663 3 [(2, 1), (3, 2), (7, 1), (37, 1)],
  PrimeStep.lucas 885971 2 [(2, 1), (5, 1), (19, 1), (4663, 1)],
  PrimeStep.lucas 884199059 2 [(2, 1), (499, 1), (885971, 1)],
  PrimeStep.lucas 353 3 [(2, 5), (11, 1)],
  PrimeStep.lucas 131317 6 [(2, 2), (3, 1), (31, 1), (353, 1)],
  PrimeStep.small 89,
  PrimeStep.lucas 3739 7 [(2, 1), (3, 1), (7, 1), (89, 1)],
  PrimeStep.lucas 284306083 2 [(2, 1), (3, 1), (19, 1), (23, 1), (29, 1), (3739, 1)],
  PrimeStep.lucas 349 2 [(2, 2), (3, 1), (29, 1)],
  PrimeStep.lucas 8377 5 [(2, 3), (3, 1), (349, 1)],
  PrimeStep.lucas 2689 19 [(2, 7), (3, 1), (7, 1)],
  PrimeStep.lucas 4243243 2 [(2, 1), (3, 1), (263, 1), (2689, 1)],
  PrimeStep.lucas 213273879667 3 [(2, 1), (3, 1), (8377, 1), (4243243, 1)],
  PrimeStep.lucas 1153 5 [(2, 7), (3, 2)],
  PrimeStep.lucas 811 3 [(2, 1), (3, 4), (5, 1)],
  PrimeStep.lucas 58393 5 [(2, 3), (3, 2), (811, 1)],
  PrimeStep.lucas 115001 3 [(2, 3), (5, 4), (23, 1)],
  PrimeStep.lucas 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 13241 3 [(2, 3), (5, 1), (331, 1)],
  PrimeStep.lucas 3601553 3 [(2, 4), (17, 1), (13241, 1)],
  PrimeStep.lucas 2124916271 11 [(2, 1), (5, 1), (59, 1), (3601553, 1)],
  PrimeStep.lucas 514229737583 5 [(2, 1), (11, 2), (2124916271, 1)],
  PrimeStep.lucas 1028459475167 5 [(2, 1), (514229737583, 1)],
  PrimeStep.lucas 2741 2 [(2, 2), (5, 1), (137, 1)],
  PrimeStep.lucas 5483 2 [(2, 1), (2741, 1)],
  PrimeStep.lucas 1381 2 [(2, 2), (3, 1), (5, 1), (23, 1)],
  PrimeStep.lucas 16573 2 [(2, 2), (3, 1), (1381, 1)],
  PrimeStep.lucas 2180874217 5 [(2, 3), (3, 1), (5483, 1), (16573, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 2082717701 2 [(2, 2), (5, 2), (7, 1), (59, 1), (211, 1), (239, 1)],
  PrimeStep.lucas 753943807763 2 [(2, 1), (181, 1), (2082717701, 1)],
  PrimeStep.lucas 523 2 [(2, 1), (3, 2), (29, 1)],
  PrimeStep.lucas 32233 5 [(2, 3), (3, 1), (17, 1), (79, 1)],
  PrimeStep.lucas 5412049633 5 [(2, 5), (3, 2), (11, 1), (53, 1), (32233, 1)],
  PrimeStep.lucas 2027 2 [(2, 1), (1013, 1)],
  PrimeStep.lucas 1373 2 [(2, 2), (7, 3)],
  PrimeStep.lucas 109841 3 [(2, 4), (5, 1), (1373, 1)],
  PrimeStep.lucas 2813376425653 6 [(2, 2), (3, 5), (13, 1), (2027, 1), (109841, 1)],
  PrimeStep.lucas 4621 2 [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)],
  PrimeStep.lucas 1422409 23 [(2, 3), (3, 1), (13, 1), (47, 1), (97, 1)],
  PrimeStep.lucas 381231215363 2 [(2, 1), (29, 1), (4621, 1), (1422409, 1)],
  PrimeStep.lucas 15271 11 [(2, 1), (3, 1), (5, 1), (509, 1)],
  PrimeStep.lucas 3023659 2 [(2, 1), (3, 2), (11, 1), (15271, 1)],
  PrimeStep.lucas 1899039271541 2 [(2, 2), (5, 1), (31, 1), (1013, 1), (3023659, 1)]
]

def chunk2aCerts : List (ℕ × RCert) :=
[
  (1679659, RCert.primeFac [(18453887, 1), (431294455137497429, 1)] []),
  (1679663, RCert.comp 487),
  (1679669, RCert.primeFac [(11, 1), (29, 1), (47, 1), (433, 1), (1225999986919891957, 1)] []),
  (1679677, RCert.comp 149),
  (1679683, RCert.primeFac [(29, 1), (274458158220096286332383, 1)] []),
  (1679687, RCert.primeFac [(11, 1), (1399, 1), (517208687826167867059, 1)] []),
  (1679723, RCert.primeFac [(7959665678186238177047147, 1)] []),
  (1679737, RCert.comp 349),
  (1679747, RCert.comp 739),
  (1679773, RCert.primeFac [(41, 1), (263, 1), (5902021, 1), (125077826549479, 1)] []),
  (1679779, RCert.primeFac [(11, 1), (283, 1), (1019, 1), (3628363, 1), (691607588563, 1)] []),
  (1679807, RCert.primeFac [(360643573, 1), (22072934032733027, 1)] []),
  (1679813, RCert.comp 131),
  (1679849, RCert.primeFac [(47, 2), (41341, 1), (422267, 1), (206441089831, 1)] []),
  (1679857, RCert.primeFac [(29, 1), (43, 1), (47, 1), (97, 1), (107, 1), (181, 1), (72304564999031, 1)] []),
  (1679863, RCert.primeFac [(11, 1), (9677, 1), (74788322485276485721, 1)] []),
  (1679869, RCert.comp 1103)
]

def chunk2bCerts : List (ℕ × RCert) :=
[
  (1679927, RCert.comp 353),
  (1679929, RCert.comp 271),
  (1679933, RCert.comp 101),
  (1679939, RCert.primeFac [(43, 1), (887, 1), (39103, 1), (12286667, 1), (434480483, 1)] []),
  (1679947, RCert.comp 983),
  (1679963, RCert.primeFac [(263, 1), (563, 1), (12757, 1), (4767121, 1), (884199059, 1)] [(884199059, 5)]),
  (1679969, RCert.comp 593),
  (1680013, RCert.primeFac [(131317, 1), (284306083, 1), (213273879667, 1)] []),
  (1680017, RCert.comp 109),
  (1680067, RCert.comp 881),
  (1680079, RCert.primeFac [(1153, 1), (58393, 1), (115001, 1), (1028459475167, 1)] []),
  (1680083, RCert.comp 127),
  (1680089, RCert.primeFac [(29, 1), (167, 1), (2180874217, 1), (753943807763, 1)] []),
  (1680103, RCert.primeFac [(523, 1), (5412049633, 1), (2813376425653, 1)] []),
  (1680149, RCert.primeFac [(11, 1), (381231215363, 1), (1899039271541, 1)] [])
]

lemma chunk2BankA_ok : checkBank chunk2BankA [] = true := by decide +kernel

lemma chunk2BankB_ok : checkBank chunk2BankB (bankPrimes chunk2BankA []) = true := by decide +kernel

lemma chunk2aRange_ok :
    checkRangeAuto (bankPrimes chunk2BankB (bankPrimes chunk2BankA [])) 1679651 250 chunk2aCerts = true := by
  decide +kernel

lemma chunk2bRange_ok :
    checkRangeAuto (bankPrimes chunk2BankB (bankPrimes chunk2BankA [])) 1679901 250 chunk2bCerts = true := by
  decide +kernel

lemma chunk2_known_prime :
    ∀ q ∈ bankPrimes chunk2BankB (bankPrimes chunk2BankA []), q.Prime := by
  have hA : ∀ q ∈ bankPrimes chunk2BankA [], q.Prime :=
    checkBank_sound chunk2BankA [] (fun _ h => by simp at h) chunk2BankA_ok
  exact checkBank_sound chunk2BankB (bankPrimes chunk2BankA []) hA chunk2BankB_ok

lemma reduced_chunk2a : ReducedDivisorRange 1679651 1679900 := by
  intro r hlo hhi
  exact checkRangeAuto_sound _ chunk2_known_prime 250 1679651 chunk2aCerts chunk2aRange_ok
    r hlo (by omega)

lemma reduced_chunk2b : ReducedDivisorRange 1679901 1680150 := by
  intro r hlo hhi
  exact checkRangeAuto_sound _ chunk2_known_prime 250 1679901 chunk2bCerts chunk2bRange_ok
    r hlo (by omega)

lemma reduced_of_tail_v3 (hTail : ReducedDivisorRange 1680151 5038846) :
    ReducedDivisorProblem :=
  reduced_of_split reduced_chunk1
    (reduced_of_split reduced_chunk2a
      (reduced_of_split reduced_chunk2b hTail))


/-! ### Proved Chunk 3: `r ∈ [1680151, 1681150]` (1,000 integers, 4 × 250 sparse chunks) -/

def chunk3BankA : List PrimeStep :=
[
  PrimeStep.lucas 2851 2 [(2, 1), (3, 1), (5, 2), (19, 1)],
  PrimeStep.lucas 1049 3 [(2, 3), (131, 1)],
  PrimeStep.lucas 2099 2 [(2, 1), (1049, 1)],
  PrimeStep.lucas 491167 5 [(2, 1), (3, 2), (13, 1), (2099, 1)],
  PrimeStep.lucas 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)],
  PrimeStep.lucas 941 2 [(2, 2), (5, 1), (47, 1)],
  PrimeStep.lucas 7649 3 [(2, 5), (239, 1)],
  PrimeStep.lucas 15299 2 [(2, 1), (7649, 1)],
  PrimeStep.lucas 122393 3 [(2, 3), (15299, 1)],
  PrimeStep.lucas 2843596669842521 7 [(2, 3), (5, 1), (23, 1), (47, 1), (571, 1), (941, 1), (122393, 1)],
  PrimeStep.lucas 5687193339685043 2 [(2, 1), (2843596669842521, 1)],
  PrimeStep.lucas 359 7 [(2, 1), (179, 1)],
  PrimeStep.lucas 25849 7 [(2, 3), (3, 2), (359, 1)],
  PrimeStep.lucas 6329 3 [(2, 3), (7, 1), (113, 1)],
  PrimeStep.lucas 3683479 3 [(2, 1), (3, 1), (97, 1), (6329, 1)],
  PrimeStep.lucas 8713 5 [(2, 3), (3, 2), (11, 2)],
  PrimeStep.lucas 18691 3 [(2, 1), (3, 1), (5, 1), (7, 1), (89, 1)],
  PrimeStep.lucas 83642816607533 2 [(2, 2), (7, 1), (13, 1), (17, 1), (83, 1), (8713, 1), (18691, 1)],
  PrimeStep.lucas 229 6 [(2, 2), (3, 1), (19, 1)],
  PrimeStep.lucas 1327 3 [(2, 1), (3, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 21521 3 [(2, 4), (5, 1), (269, 1)],
  PrimeStep.lucas 140593 7 [(2, 4), (3, 1), (29, 1), (101, 1)],
  PrimeStep.lucas 2657 3 [(2, 5), (83, 1)],
  PrimeStep.lucas 159421 6 [(2, 2), (3, 1), (5, 1), (2657, 1)],
  PrimeStep.lucas 180464573 2 [(2, 2), (283, 1), (159421, 1)],
  PrimeStep.lucas 304464668541469 6 [(2, 2), (3, 1), (140593, 1), (180464573, 1)],
  PrimeStep.lucas 1217858674165877 2 [(2, 2), (304464668541469, 1)],
  PrimeStep.lucas 2593 7 [(2, 5), (3, 4)],
  PrimeStep.lucas 487 3 [(2, 1), (3, 5)],
  PrimeStep.lucas 7793 3 [(2, 4), (487, 1)],
  PrimeStep.lucas 431 7 [(2, 1), (5, 1), (43, 1)],
  PrimeStep.lucas 7759 3 [(2, 1), (3, 2), (431, 1)],
  PrimeStep.lucas 139663 5 [(2, 1), (3, 2), (7759, 1)],
  PrimeStep.lucas 17443 2 [(2, 1), (3, 3), (17, 1), (19, 1)],
  PrimeStep.lucas 174431 11 [(2, 1), (5, 1), (17443, 1)],
  PrimeStep.lucas 6628379 2 [(2, 1), (19, 1), (174431, 1)],
  PrimeStep.lucas 13256759 17 [(2, 1), (6628379, 1)],
  PrimeStep.lucas 26513519 7 [(2, 1), (13256759, 1)],
  PrimeStep.lucas 7964841156633778495841933 2 [(2, 2), (13, 1), (23, 1), (89, 1), (2593, 1), (7793, 1), (139663, 1), (26513519, 1)],
  PrimeStep.small 151,
  PrimeStep.small 193,
  PrimeStep.lucas 1931 2 [(2, 1), (5, 1), (193, 1)],
  PrimeStep.lucas 1249 7 [(2, 5), (3, 1), (13, 1)],
  PrimeStep.lucas 22483 2 [(2, 1), (3, 2), (1249, 1)],
  PrimeStep.lucas 1201 11 [(2, 4), (3, 1), (5, 2)],
  PrimeStep.lucas 465989 2 [(2, 2), (97, 1), (1201, 1)],
  PrimeStep.lucas 9274627529857 5 [(2, 7), (3, 3), (13, 1), (443, 1), (465989, 1)],
  PrimeStep.lucas 3499 2 [(2, 1), (3, 1), (11, 1), (53, 1)],
  PrimeStep.lucas 13997 2 [(2, 2), (3499, 1)],
  PrimeStep.lucas 251947 2 [(2, 1), (3, 2), (13997, 1)],
  PrimeStep.lucas 2519471 11 [(2, 1), (5, 1), (251947, 1)],
  PrimeStep.lucas 35401 13 [(2, 3), (3, 1), (5, 2), (59, 1)],
  PrimeStep.lucas 2753 3 [(2, 6), (43, 1)],
  PrimeStep.lucas 33037 2 [(2, 2), (3, 1), (2753, 1)],
  PrimeStep.lucas 130261 7 [(2, 2), (3, 1), (5, 1), (13, 1), (167, 1)],
  PrimeStep.lucas 17213730629 2 [(2, 2), (33037, 1), (130261, 1)],
  PrimeStep.lucas 1218766555994459 2 [(2, 1), (35401, 1), (17213730629, 1)],
  PrimeStep.lucas 3161480446249626647 5 [(2, 1), (1297, 1), (1218766555994459, 1)],
  PrimeStep.lucas 2003 5 [(2, 1), (7, 1), (11, 1), (13, 1)],
  PrimeStep.lucas 4007 5 [(2, 1), (2003, 1)],
  PrimeStep.lucas 144253 2 [(2, 2), (3, 2), (4007, 1)],
  PrimeStep.lucas 29427613 2 [(2, 2), (3, 1), (17, 1), (144253, 1)],
  PrimeStep.lucas 193597 2 [(2, 2), (3, 1), (13, 1), (17, 1), (73, 1)],
  PrimeStep.lucas 4646329 11 [(2, 3), (3, 1), (193597, 1)],
  PrimeStep.lucas 334535689 13 [(2, 3), (3, 2), (4646329, 1)],
  PrimeStep.lucas 16222599234593652889591 6 [(2, 1), (3, 1), (5, 1), (7, 2), (19, 1), (59, 1), (29427613, 1), (334535689, 1)],
  PrimeStep.lucas 1117 2 [(2, 2), (3, 2), (31, 1)],
  PrimeStep.lucas 11171 2 [(2, 1), (5, 1), (1117, 1)],
  PrimeStep.lucas 22343 5 [(2, 1), (11171, 1)],
  PrimeStep.lucas 134059 10 [(2, 1), (3, 1), (22343, 1)],
  PrimeStep.lucas 11260957 2 [(2, 2), (3, 1), (7, 1), (134059, 1)],
  PrimeStep.lucas 405394453 5 [(2, 2), (3, 2), (11260957, 1)],
  PrimeStep.lucas 521 3 [(2, 3), (5, 1), (13, 1)],
  PrimeStep.lucas 490421 2 [(2, 2), (5, 1), (7, 1), (31, 1), (113, 1)],
  PrimeStep.lucas 1533056047 3 [(2, 1), (3, 1), (521, 1), (490421, 1)],
  PrimeStep.lucas 7965694418957014608853223 5 [(2, 1), (7, 1), (59, 2), (263, 1), (405394453, 1), (1533056047, 1)],
  PrimeStep.small 71,
  PrimeStep.lucas 569 3 [(2, 3), (71, 1)],
  PrimeStep.lucas 410819 2 [(2, 1), (19, 2), (569, 1)],
  PrimeStep.lucas 433501 7 [(2, 2), (3, 1), (5, 3), (17, 2)],
  PrimeStep.lucas 757 2 [(2, 2), (3, 3), (7, 1)],
  PrimeStep.lucas 67067173 2 [(2, 2), (3, 2), (23, 1), (107, 1), (757, 1)],
  PrimeStep.lucas 94564713931 2 [(2, 1), (3, 1), (5, 1), (47, 1), (67067173, 1)],
  PrimeStep.lucas 271 6 [(2, 1), (3, 3), (5, 1)],
  PrimeStep.lucas 7589 2 [(2, 2), (7, 1), (271, 1)],
  PrimeStep.small 191,
  PrimeStep.lucas 3821 3 [(2, 2), (5, 1), (191, 1)],
  PrimeStep.lucas 7643 2 [(2, 1), (3821, 1)],
  PrimeStep.lucas 15287 5 [(2, 1), (7643, 1)],
  PrimeStep.lucas 4409 3 [(2, 3), (19, 1), (29, 1)],
  PrimeStep.small 139,
  PrimeStep.lucas 557 2 [(2, 2), (139, 1)],
  PrimeStep.lucas 3343 5 [(2, 1), (3, 1), (557, 1)],
  PrimeStep.lucas 140407 5 [(2, 1), (3, 1), (7, 1), (3343, 1)],
  PrimeStep.lucas 27238396373 2 [(2, 2), (11, 1), (4409, 1), (140407, 1)],
  PrimeStep.lucas 121586862683382893 2 [(2, 2), (73, 1), (15287, 1), (27238396373, 1)],
  PrimeStep.small 173,
  PrimeStep.lucas 37369 7 [(2, 3), (3, 3), (173, 1)],
  PrimeStep.small 157,
  PrimeStep.lucas 87293 2 [(2, 2), (139, 1), (157, 1)],
  PrimeStep.lucas 1597 11 [(2, 2), (3, 1), (7, 1), (19, 1)],
  PrimeStep.small 61,
  PrimeStep.lucas 1831 3 [(2, 1), (3, 1), (5, 1), (61, 1)],
  PrimeStep.lucas 208073605907 2 [(2, 1), (47, 1), (757, 1), (1597, 1), (1831, 1)],
  PrimeStep.lucas 30241 11 [(2, 5), (3, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 11431099 3 [(2, 1), (3, 3), (7, 1), (30241, 1)],
  PrimeStep.lucas 2341 7 [(2, 2), (3, 2), (5, 1), (13, 1)],
  PrimeStep.lucas 107687 5 [(2, 1), (23, 1), (2341, 1)],
  PrimeStep.lucas 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 1131463 3 [(2, 1), (3, 3), (23, 1), (911, 1)],
  PrimeStep.lucas 40732669 2 [(2, 2), (3, 2), (1131463, 1)],
  PrimeStep.lucas 403546861247477 2 [(2, 2), (23, 1), (107687, 1), (40732669, 1)],
  PrimeStep.lucas 34183 3 [(2, 1), (3, 4), (211, 1)],
  PrimeStep.lucas 9461 3 [(2, 2), (5, 1), (11, 1), (43, 1)]
]

def chunk3BankB : List PrimeStep :=
[
  PrimeStep.lucas 75689 3 [(2, 3), (9461, 1)],
  PrimeStep.lucas 151379 2 [(2, 1), (75689, 1)],
  PrimeStep.lucas 302759 7 [(2, 1), (151379, 1)],
  PrimeStep.lucas 206984217941 3 [(2, 2), (5, 1), (34183, 1), (302759, 1)],
  PrimeStep.lucas 293 2 [(2, 2), (73, 1)],
  PrimeStep.lucas 69149 2 [(2, 2), (59, 1), (293, 1)],
  PrimeStep.lucas 3313361 3 [(2, 4), (5, 1), (83, 1), (499, 1)],
  PrimeStep.lucas 38491420764553 5 [(2, 3), (3, 1), (7, 1), (69149, 1), (3313361, 1)],
  PrimeStep.lucas 1913 3 [(2, 3), (239, 1)],
  PrimeStep.lucas 2087 5 [(2, 1), (7, 1), (149, 1)],
  PrimeStep.lucas 479 13 [(2, 1), (239, 1)],
  PrimeStep.lucas 11497 7 [(2, 3), (3, 1), (479, 1)],
  PrimeStep.lucas 45989 2 [(2, 2), (11497, 1)],
  PrimeStep.lucas 796291 2 [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1), (127, 1)],
  PrimeStep.lucas 635440219 2 [(2, 1), (3, 1), (7, 1), (19, 1), (796291, 1)],
  PrimeStep.lucas 986203219889 3 [(2, 4), (97, 1), (635440219, 1)],
  PrimeStep.lucas 1972406439779 2 [(2, 1), (986203219889, 1)],
  PrimeStep.lucas 3944812879559 13 [(2, 1), (1972406439779, 1)],
  PrimeStep.lucas 2251 7 [(2, 1), (3, 2), (5, 3)],
  PrimeStep.lucas 86869 2 [(2, 2), (3, 2), (19, 1), (127, 1)],
  PrimeStep.lucas 25420475471 41 [(2, 1), (5, 1), (13, 1), (2251, 1), (86869, 1)],
  PrimeStep.lucas 43672376859179 2 [(2, 1), (859, 1), (25420475471, 1)],
  PrimeStep.lucas 7074925051186999 3 [(2, 1), (3, 4), (43672376859179, 1)],
  PrimeStep.lucas 44699376473399459683 2 [(2, 1), (3, 5), (13, 1), (7074925051186999, 1)],
  PrimeStep.lucas 268196258840396758099 2 [(2, 1), (3, 1), (44699376473399459683, 1)],
  PrimeStep.lucas 3181 7 [(2, 2), (3, 1), (5, 1), (53, 1)],
  PrimeStep.lucas 3923 2 [(2, 1), (37, 1), (53, 1)],
  PrimeStep.lucas 23539 2 [(2, 1), (3, 1), (3923, 1)],
  PrimeStep.lucas 24781 2 [(2, 2), (3, 1), (5, 1), (7, 1), (59, 1)],
  PrimeStep.lucas 418861 2 [(2, 2), (3, 2), (5, 1), (13, 1), (179, 1)],
  PrimeStep.lucas 836046557 2 [(2, 2), (499, 1), (418861, 1)],
  PrimeStep.lucas 994467346992817 10 [(2, 4), (3, 1), (24781, 1), (836046557, 1)],
  PrimeStep.lucas 397 5 [(2, 2), (3, 2), (11, 1)],
  PrimeStep.lucas 617 3 [(2, 3), (7, 1), (11, 1)],
  PrimeStep.lucas 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)],
  PrimeStep.lucas 12037 5 [(2, 2), (3, 1), (17, 1), (59, 1)],
  PrimeStep.lucas 1059257 3 [(2, 3), (11, 1), (12037, 1)],
  PrimeStep.lucas 17389 2 [(2, 2), (3, 3), (7, 1), (23, 1)],
  PrimeStep.lucas 1878013 2 [(2, 2), (3, 3), (17389, 1)],
  PrimeStep.lucas 7967818292498092803480007 5 [(2, 1), (3, 1), (7, 1), (397, 1), (617, 2), (631, 1), (1059257, 1), (1878013, 1)],
  PrimeStep.lucas 683 5 [(2, 1), (11, 1), (31, 1)],
  PrimeStep.lucas 12406013 2 [(2, 2), (19, 1), (239, 1), (683, 1)],
  PrimeStep.lucas 26387 2 [(2, 1), (79, 1), (167, 1)],
  PrimeStep.lucas 10924219 3 [(2, 1), (3, 2), (23, 1), (26387, 1)],
  PrimeStep.lucas 4194900097 5 [(2, 7), (3, 1), (10924219, 1)],
  PrimeStep.lucas 25169400583 3 [(2, 1), (3, 1), (4194900097, 1)],
  PrimeStep.lucas 384069850326933862171 2 [(2, 1), (3, 1), (5, 1), (41, 1), (12406013, 1), (25169400583, 1)],
  PrimeStep.lucas 17667213115038957659867 5 [(2, 1), (23, 1), (384069850326933862171, 1)],
  PrimeStep.lucas 809 3 [(2, 3), (101, 1)],
  PrimeStep.lucas 1619 2 [(2, 1), (809, 1)],
  PrimeStep.lucas 373 2 [(2, 2), (3, 1), (31, 1)],
  PrimeStep.lucas 2239 3 [(2, 1), (3, 1), (373, 1)],
  PrimeStep.lucas 2969 3 [(2, 3), (7, 1), (53, 1)],
  PrimeStep.lucas 5939 2 [(2, 1), (2969, 1)],
  PrimeStep.lucas 9103 6 [(2, 1), (3, 1), (37, 1), (41, 1)],
  PrimeStep.lucas 1452557080357 2 [(2, 2), (3, 1), (2239, 1), (5939, 1), (9103, 1)],
  PrimeStep.lucas 52954420921494793 15 [(2, 3), (3, 1), (7, 2), (31, 1), (1452557080357, 1)],
  PrimeStep.lucas 4921795698127412040593 3 [(2, 4), (37, 1), (157, 1), (52954420921494793, 1)],
  PrimeStep.lucas 821 2 [(2, 2), (5, 1), (41, 1)],
  PrimeStep.lucas 59113 7 [(2, 3), (3, 2), (821, 1)],
  PrimeStep.lucas 1009 11 [(2, 4), (3, 2), (7, 1)],
  PrimeStep.lucas 179603 2 [(2, 1), (89, 1), (1009, 1)],
  PrimeStep.lucas 359207 5 [(2, 1), (179603, 1)],
  PrimeStep.lucas 2897 3 [(2, 4), (181, 1)],
  PrimeStep.lucas 26594461 2 [(2, 2), (3, 3), (5, 1), (17, 1), (2897, 1)],
  PrimeStep.lucas 87869 2 [(2, 2), (11, 1), (1997, 1)],
  PrimeStep.lucas 7029521 3 [(2, 4), (5, 1), (87869, 1)],
  PrimeStep.lucas 430427 2 [(2, 1), (19, 1), (47, 1), (241, 1)],
  PrimeStep.lucas 552668269 6 [(2, 2), (3, 1), (107, 1), (430427, 1)],
  PrimeStep.lucas 167697238199209 7 [(2, 3), (3, 1), (47, 1), (269, 1), (552668269, 1)],
  PrimeStep.lucas 1133633330226652841 7 [(2, 3), (5, 1), (13, 2), (167697238199209, 1)],
  PrimeStep.lucas 5333 2 [(2, 2), (31, 1), (43, 1)],
  PrimeStep.lucas 394643 2 [(2, 1), (37, 1), (5333, 1)],
  PrimeStep.lucas 10753 11 [(2, 9), (3, 1), (7, 1)],
  PrimeStep.lucas 43013 2 [(2, 2), (10753, 1)],
  PrimeStep.lucas 6537977 3 [(2, 3), (19, 1), (43013, 1)],
  PrimeStep.lucas 711187 2 [(2, 1), (3, 1), (7, 2), (41, 1), (59, 1)],
  PrimeStep.lucas 49783091 2 [(2, 1), (5, 1), (7, 1), (711187, 1)],
  PrimeStep.lucas 5973970921 11 [(2, 3), (3, 1), (5, 1), (49783091, 1)],
  PrimeStep.lucas 1637 2 [(2, 2), (409, 1)],
  PrimeStep.lucas 91099 2 [(2, 1), (3, 3), (7, 1), (241, 1)],
  PrimeStep.lucas 10151 7 [(2, 1), (5, 2), (7, 1), (29, 1)],
  PrimeStep.lucas 1218121 34 [(2, 3), (3, 1), (5, 1), (10151, 1)],
  PrimeStep.lucas 26641 7 [(2, 4), (3, 2), (5, 1), (37, 1)],
  PrimeStep.lucas 8233 10 [(2, 3), (3, 1), (7, 3)],
  PrimeStep.lucas 32933 2 [(2, 2), (8233, 1)],
  PrimeStep.lucas 43868402651 2 [(2, 1), (5, 2), (26641, 1), (32933, 1)],
  PrimeStep.lucas 463 3 [(2, 1), (3, 1), (7, 1), (11, 1)],
  PrimeStep.lucas 643 11 [(2, 1), (3, 1), (107, 1)],
  PrimeStep.small 103,
  PrimeStep.lucas 1031 14 [(2, 1), (5, 1), (103, 1)],
  PrimeStep.lucas 2063 5 [(2, 1), (1031, 1)],
  PrimeStep.lucas 12379 2 [(2, 1), (3, 1), (2063, 1)],
  PrimeStep.lucas 123791 13 [(2, 1), (5, 1), (12379, 1)],
  PrimeStep.lucas 1811 6 [(2, 1), (5, 1), (181, 1)],
  PrimeStep.lucas 230771 2 [(2, 1), (5, 1), (47, 1), (491, 1)],
  PrimeStep.lucas 220665076369 7 [(2, 4), (3, 1), (11, 1), (1811, 1), (230771, 1)],
  PrimeStep.lucas 17213125084406405053061 2 [(2, 2), (5, 1), (7, 2), (643, 1), (123791, 1), (220665076369, 1)],
  PrimeStep.lucas 389 2 [(2, 2), (97, 1)],
  PrimeStep.lucas 67447 3 [(2, 1), (3, 3), (1249, 1)],
  PrimeStep.lucas 12140461 10 [(2, 2), (3, 2), (5, 1), (67447, 1)],
  PrimeStep.lucas 2161002059 2 [(2, 1), (89, 1), (12140461, 1)],
  PrimeStep.lucas 116694111187 5 [(2, 1), (3, 3), (2161002059, 1)],
  PrimeStep.lucas 635516129524403 5 [(2, 1), (7, 1), (389, 1), (116694111187, 1)],
  PrimeStep.lucas 1271032259048807 5 [(2, 1), (635516129524403, 1)],
  PrimeStep.lucas 1403219613989882929 13 [(2, 4), (3, 1), (23, 1), (1271032259048807, 1)],
  PrimeStep.lucas 30559 7 [(2, 1), (3, 1), (11, 1), (463, 1)],
  PrimeStep.lucas 28211 2 [(2, 1), (5, 1), (7, 1), (13, 1), (31, 1)],
  PrimeStep.lucas 1759 6 [(2, 1), (3, 1), (293, 1)],
  PrimeStep.lucas 31663 3 [(2, 1), (3, 2), (1759, 1)],
  PrimeStep.lucas 4451 2 [(2, 1), (5, 2), (89, 1)],
  PrimeStep.lucas 51676111 3 [(2, 1), (3, 3), (5, 1), (43, 1), (4451, 1)],
  PrimeStep.lucas 2307971112042556151 7 [(2, 1), (5, 2), (28211, 1), (31663, 1), (51676111, 1)],
  PrimeStep.lucas 9473 3 [(2, 8), (37, 1)]
]

def chunk3BankC : List PrimeStep :=
[
  PrimeStep.lucas 1755668983 3 [(2, 1), (3, 1), (17, 1), (23, 1), (79, 1), (9473, 1)],
  PrimeStep.small 163,
  PrimeStep.lucas 1489 14 [(2, 4), (3, 1), (31, 1)],
  PrimeStep.lucas 47087585071 3 [(2, 1), (3, 1), (5, 1), (29, 1), (163, 1), (223, 1), (1489, 1)],
  PrimeStep.lucas 105570365729183 5 [(2, 1), (19, 1), (59, 1), (47087585071, 1)],
  PrimeStep.lucas 1459 3 [(2, 1), (3, 6)],
  PrimeStep.lucas 9649 7 [(2, 4), (3, 2), (67, 1)],
  PrimeStep.lucas 190857221 2 [(2, 2), (5, 1), (23, 1), (43, 1), (9649, 1)],
  PrimeStep.lucas 83977177241 3 [(2, 3), (5, 1), (11, 1), (190857221, 1)],
  PrimeStep.lucas 30735646870207 3 [(2, 1), (3, 1), (61, 1), (83977177241, 1)],
  PrimeStep.lucas 155952672219430319 7 [(2, 1), (43, 1), (59, 1), (30735646870207, 1)],
  PrimeStep.lucas 5462710202502205213933 6 [(2, 2), (3, 2), (7, 1), (139, 1), (155952672219430319, 1)],
  PrimeStep.lucas 2417 3 [(2, 4), (151, 1)],
  PrimeStep.lucas 3137 3 [(2, 6), (7, 2)],
  PrimeStep.lucas 4001 3 [(2, 5), (5, 3)],
  PrimeStep.lucas 24007 17 [(2, 1), (3, 1), (4001, 1)],
  PrimeStep.lucas 1889 3 [(2, 5), (59, 1)],
  PrimeStep.lucas 3779 2 [(2, 1), (1889, 1)],
  PrimeStep.lucas 2637743 5 [(2, 1), (349, 1), (3779, 1)],
  PrimeStep.lucas 8899744883 2 [(2, 1), (7, 1), (241, 1), (2637743, 1)],
  PrimeStep.lucas 1067969385961 41 [(2, 3), (3, 1), (5, 1), (8899744883, 1)],
  PrimeStep.lucas 1069 6 [(2, 2), (3, 1), (89, 1)],
  PrimeStep.lucas 12713 3 [(2, 3), (7, 1), (227, 1)],
  PrimeStep.lucas 11161 7 [(2, 3), (3, 2), (5, 1), (31, 1)],
  PrimeStep.lucas 7544837 2 [(2, 2), (13, 2), (11161, 1)],
  PrimeStep.lucas 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 32257 15 [(2, 9), (3, 2), (7, 1)],
  PrimeStep.lucas 580627 2 [(2, 1), (3, 2), (32257, 1)],
  PrimeStep.lucas 77733181507 3 [(2, 1), (3, 1), (53, 1), (421, 1), (580627, 1)],
  PrimeStep.lucas 1429969 13 [(2, 4), (3, 1), (31, 3)],
  PrimeStep.lucas 288853739 2 [(2, 1), (101, 1), (1429969, 1)],
  PrimeStep.lucas 2633 3 [(2, 3), (7, 1), (47, 1)],
  PrimeStep.lucas 14081 3 [(2, 8), (5, 1), (11, 1)],
  PrimeStep.lucas 28163 2 [(2, 1), (14081, 1)],
  PrimeStep.lucas 3210583 3 [(2, 1), (3, 1), (19, 1), (28163, 1)],
  PrimeStep.lucas 198521172975877 2 [(2, 2), (3, 1), (19, 1), (103, 1), (2633, 1), (3210583, 1)],
  PrimeStep.lucas 2137 10 [(2, 3), (3, 1), (89, 1)],
  PrimeStep.lucas 10501 2 [(2, 2), (3, 1), (5, 3), (7, 1)],
  PrimeStep.lucas 126013 6 [(2, 2), (3, 1), (10501, 1)],
  PrimeStep.lucas 1223 5 [(2, 1), (13, 1), (47, 1)],
  PrimeStep.lucas 40828633 5 [(2, 3), (3, 1), (13, 1), (107, 1), (1223, 1)],
  PrimeStep.lucas 467 2 [(2, 1), (233, 1)],
  PrimeStep.lucas 2803 2 [(2, 1), (3, 1), (467, 1)],
  PrimeStep.lucas 14369 3 [(2, 5), (449, 1)],
  PrimeStep.lucas 724973527 3 [(2, 1), (3, 2), (2803, 1), (14369, 1)],
  PrimeStep.lucas 103333 2 [(2, 2), (3, 1), (79, 1), (109, 1)],
  PrimeStep.lucas 583418119 3 [(2, 1), (3, 1), (941, 1), (103333, 1)],
  PrimeStep.lucas 761 6 [(2, 3), (5, 1), (19, 1)],
  PrimeStep.lucas 17107 3 [(2, 1), (3, 1), (2851, 1)],
  PrimeStep.lucas 42899 2 [(2, 1), (89, 1), (241, 1)],
  PrimeStep.lucas 2233909999493 2 [(2, 2), (761, 1), (17107, 1), (42899, 1)],
  PrimeStep.lucas 4467819998987 2 [(2, 1), (2233909999493, 1)],
  PrimeStep.lucas 1242053959718387 2 [(2, 1), (139, 1), (4467819998987, 1)],
  PrimeStep.lucas 54899821 2 [(2, 2), (3, 2), (5, 1), (41, 1), (43, 1), (173, 1)],
  PrimeStep.lucas 311 17 [(2, 1), (5, 1), (31, 1)],
  PrimeStep.lucas 1867 2 [(2, 1), (3, 1), (311, 1)],
  PrimeStep.lucas 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)],
  PrimeStep.lucas 65407 3 [(2, 1), (3, 1), (11, 1), (991, 1)],
  PrimeStep.lucas 17659891 12 [(2, 1), (3, 3), (5, 1), (65407, 1)],
  PrimeStep.lucas 120758334659 2 [(2, 1), (13, 1), (263, 1), (17659891, 1)],
  PrimeStep.lucas 145193542160579333 2 [(2, 2), (7, 1), (23, 1), (1867, 1), (120758334659, 1)],
  PrimeStep.lucas 15913 5 [(2, 3), (3, 2), (13, 1), (17, 1)],
  PrimeStep.lucas 9897887 5 [(2, 1), (311, 1), (15913, 1)],
  PrimeStep.lucas 1623253469 2 [(2, 2), (41, 1), (9897887, 1)],
  PrimeStep.lucas 11974901 2 [(2, 2), (5, 2), (7, 1), (17107, 1)],
  PrimeStep.lucas 4910861946321647 5 [(2, 1), (7, 1), (43, 1), (157, 1), (4339, 1), (11974901, 1)],
  PrimeStep.lucas 317 2 [(2, 2), (79, 1)],
  PrimeStep.lucas 4637 2 [(2, 2), (19, 1), (61, 1)],
  PrimeStep.lucas 27823 6 [(2, 1), (3, 1), (4637, 1)],
  PrimeStep.lucas 945983 5 [(2, 1), (17, 1), (27823, 1)],
  PrimeStep.lucas 60913 5 [(2, 4), (3, 4), (47, 1)],
  PrimeStep.lucas 3693398843 2 [(2, 1), (7, 1), (61, 1), (71, 1), (60913, 1)],
  PrimeStep.lucas 48905592809632272339389 2 [(2, 2), (7, 1), (19, 1), (83, 1), (317, 1), (945983, 1), (3693398843, 1)],
  PrimeStep.lucas 113213 2 [(2, 2), (11, 1), (31, 1), (83, 1)],
  PrimeStep.lucas 743 5 [(2, 1), (7, 1), (53, 1)],
  PrimeStep.lucas 187237 6 [(2, 2), (3, 2), (7, 1), (743, 1)],
  PrimeStep.lucas 8270258291 2 [(2, 1), (5, 1), (7, 1), (631, 1), (187237, 1)],
  PrimeStep.lucas 810485312519 7 [(2, 1), (7, 2), (8270258291, 1)],
  PrimeStep.lucas 6271 11 [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 413887 3 [(2, 1), (3, 1), (11, 1), (6271, 1)],
  PrimeStep.lucas 3221107 2 [(2, 1), (3, 1), (7, 1), (271, 1), (283, 1)],
  PrimeStep.lucas 21529 11 [(2, 3), (3, 2), (13, 1), (23, 1)],
  PrimeStep.lucas 543599327329 17 [(2, 5), (3, 1), (19, 1), (109, 1), (127, 1), (21529, 1)],
  PrimeStep.lucas 3529 17 [(2, 3), (3, 2), (7, 2)],
  PrimeStep.lucas 7559119 12 [(2, 1), (3, 2), (7, 1), (17, 1), (3529, 1)],
  PrimeStep.lucas 255247 3 [(2, 1), (3, 1), (19, 1), (2239, 1)],
  PrimeStep.lucas 35224087 3 [(2, 1), (3, 1), (23, 1), (255247, 1)],
  PrimeStep.lucas 134261989 6 [(2, 2), (3, 1), (7, 1), (17, 1), (167, 1), (563, 1)],
  PrimeStep.lucas 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)],
  PrimeStep.lucas 898481 3 [(2, 4), (5, 1), (11, 1), (1021, 1)],
  PrimeStep.lucas 255750819689 3 [(2, 3), (7, 1), (13, 1), (17, 1), (23, 1), (898481, 1)],
  PrimeStep.lucas 2237 2 [(2, 2), (13, 1), (43, 1)],
  PrimeStep.lucas 65405407 5 [(2, 1), (3, 1), (11, 1), (443, 1), (2237, 1)],
  PrimeStep.lucas 2833754663683 3 [(2, 1), (3, 2), (29, 1), (83, 1), (65405407, 1)],
  PrimeStep.lucas 24509 2 [(2, 2), (11, 1), (557, 1)],
  PrimeStep.lucas 49019 2 [(2, 1), (24509, 1)],
  PrimeStep.lucas 588229 2 [(2, 2), (3, 1), (49019, 1)],
  PrimeStep.lucas 2523502411 2 [(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (588229, 1)],
  PrimeStep.lucas 26012842777 5 [(2, 3), (3, 2), (43, 1), (73, 1), (179, 1), (643, 1)],
  PrimeStep.lucas 2917 5 [(2, 2), (3, 6)],
  PrimeStep.lucas 87511 3 [(2, 1), (3, 1), (5, 1), (2917, 1)],
  PrimeStep.lucas 6079 17 [(2, 1), (3, 1), (1013, 1)],
  PrimeStep.lucas 109423 3 [(2, 1), (3, 2), (6079, 1)],
  PrimeStep.lucas 24109 2 [(2, 2), (3, 1), (7, 2), (41, 1)],
  PrimeStep.lucas 3340880567 5 [(2, 1), (193, 1), (359, 1), (24109, 1)],
  PrimeStep.lucas 1182671720719 6 [(2, 1), (3, 1), (59, 1), (3340880567, 1)],
  PrimeStep.lucas 11388210917268692057 3 [(2, 3), (11, 1), (109423, 1), (1182671720719, 1)],
  PrimeStep.lucas 91105687338149536457 3 [(2, 3), (11388210917268692057, 1)],
  PrimeStep.lucas 461 2 [(2, 2), (5, 1), (23, 1)],
  PrimeStep.lucas 2767 3 [(2, 1), (3, 1), (461, 1)],
  PrimeStep.lucas 26339 2 [(2, 1), (13, 1), (1013, 1)],
  PrimeStep.lucas 2149039 6 [(2, 1), (3, 3), (17, 1), (2341, 1)],
  PrimeStep.lucas 9829 10 [(2, 2), (3, 3), (7, 1), (13, 1)],
  PrimeStep.lucas 15887 5 [(2, 1), (13, 2), (47, 1)],
  PrimeStep.lucas 50905983299 2 [(2, 1), (163, 1), (9829, 1), (15887, 1)]
]

def chunk3aCerts : List (ℕ × RCert) :=
[
  (1680157, RCert.comp 199),
  (1680163, RCert.comp 233),
  (1680167, RCert.primeFac [(2851, 1), (491167, 1), (5687193339685043, 1)] []),
  (1680179, RCert.primeFac [(25849, 1), (3683479, 1), (83642816607533, 1)] []),
  (1680187, RCert.comp 167),
  (1680193, RCert.comp 211),
  (1680199, RCert.comp 1201),
  (1680209, RCert.comp 509),
  (1680223, RCert.comp 181),
  (1680233, RCert.comp 613),
  (1680247, RCert.primeFac [(229, 1), (1327, 1), (21521, 1), (1217858674165877, 1)] []),
  (1680257, RCert.comp 569),
  (1680269, RCert.primeFac [(7964841156633778495841933, 1)] []),
  (1680277, RCert.primeFac [(131, 1), (151, 1), (1931, 1), (22483, 1), (9274627529857, 1)] []),
  (1680299, RCert.comp 443),
  (1680307, RCert.comp 263),
  (1680313, RCert.primeFac [(2519471, 1), (3161480446249626647, 1)] []),
  (1680317, RCert.primeFac [(491, 1), (16222599234593652889591, 1)] []),
  (1680353, RCert.comp 631),
  (1680359, RCert.primeFac [(7965694418957014608853223, 1)] []),
  (1680373, RCert.primeFac [(11, 1), (43, 1), (410819, 1), (433501, 1), (94564713931, 1)] []),
  (1680377, RCert.primeFac [(89, 1), (97, 1), (7589, 1), (121586862683382893, 1)] []),
  (1680383, RCert.comp 829),
  (1680389, RCert.comp 457)
]

def chunk3bCerts : List (ℕ × RCert) :=
[
  (1680439, RCert.primeFac [(11, 2), (97, 1), (37369, 1), (87293, 1), (208073605907, 1)] []),
  (1680443, RCert.comp 269),
  (1680457, RCert.primeFac [(11, 1), (157, 1), (11431099, 1), (403546861247477, 1)] []),
  (1680473, RCert.comp 433),
  (1680487, RCert.comp 331),
  (1680509, RCert.primeFac [(206984217941, 1), (38491420764553, 1)] []),
  (1680517, RCert.comp 839),
  (1680527, RCert.primeFac [(11, 1), (1913, 1), (2087, 1), (45989, 1), (3944812879559, 1)] []),
  (1680529, RCert.primeFac [(61, 1), (487, 1), (268196258840396758099, 1)] []),
  (1680557, RCert.primeFac [(107, 1), (3181, 1), (23539, 1), (994467346992817, 1)] []),
  (1680559, RCert.comp 277),
  (1680563, RCert.comp 1181),
  (1680583, RCert.primeFac [(7967818292498092803480007, 1)] []),
  (1680593, RCert.primeFac [(11, 1), (41, 1), (17667213115038957659867, 1)] []),
  (1680599, RCert.comp 131),
  (1680619, RCert.comp 337),
  (1680629, RCert.comp 233),
  (1680643, RCert.primeFac [(1619, 1), (4921795698127412040593, 1)] []),
  (1680647, RCert.primeFac [(89, 1), (331, 1), (479, 1), (59113, 1), (359207, 1), (26594461, 1)] []),
  (1680649, RCert.comp 107)
]

def chunk3cCerts : List (ℕ × RCert) :=
[
  (1680677, RCert.comp 1217),
  (1680697, RCert.primeFac [(7029521, 1), (1133633330226652841, 1)] []),
  (1680703, RCert.primeFac [(11, 1), (47, 1), (394643, 1), (6537977, 1), (5973970921, 1)] []),
  (1680709, RCert.primeFac [(1637, 1), (91099, 1), (1218121, 1), (43868402651, 1)] []),
  (1680737, RCert.comp 283),
  (1680769, RCert.comp 733),
  (1680779, RCert.primeFac [(463, 1), (17213125084406405053061, 1)] []),
  (1680787, RCert.primeFac [(11, 2), (73, 1), (643, 1), (1403219613989882929, 1)] []),
  (1680793, RCert.primeFac [(113, 1), (30559, 1), (2307971112042556151, 1)] []),
  (1680803, RCert.primeFac [(43, 1), (1755668983, 1), (105570365729183, 1)] []),
  (1680823, RCert.primeFac [(1459, 1), (5462710202502205213933, 1)] []),
  (1680839, RCert.primeFac [(41, 1), (2417, 1), (3137, 1), (24007, 1), (1067969385961, 1)] []),
  (1680853, RCert.comp 137),
  (1680857, RCert.comp 103),
  (1680859, RCert.primeFac [(1069, 1), (12713, 1), (7544837, 1), (77733181507, 1)] []),
  (1680893, RCert.primeFac [(139, 1), (288853739, 1), (198521172975877, 1)] [])
]

def chunk3dCerts : List (ℕ × RCert) :=
[
  (1680907, RCert.primeFac [(2137, 1), (126013, 1), (40828633, 1), (724973527, 1)] []),
  (1680919, RCert.primeFac [(11, 1), (583418119, 1), (1242053959718387, 1)] []),
  (1680923, RCert.comp 661),
  (1680929, RCert.primeFac [(54899821, 1), (145193542160579333, 1)] []),
  (1680937, RCert.comp 1193),
  (1680979, RCert.primeFac [(1623253469, 1), (4910861946321647, 1)] []),
  (1680983, RCert.primeFac [(163, 1), (48905592809632272339389, 1)] []),
  (1680989, RCert.comp 179),
  (1680997, RCert.comp 601),
  (1681003, RCert.primeFac [(29, 1), (41, 1), (89, 1), (821, 1), (113213, 1), (810485312519, 1)] [(2119001, 881)]),
  (1681007, RCert.primeFac [(11, 1), (413887, 1), (3221107, 1), (543599327329, 1)] []),
  (1681013, RCert.comp 271),
  (1681019, RCert.comp 163),
  (1681027, RCert.primeFac [(223, 1), (7559119, 1), (35224087, 1), (134261989, 1)] []),
  (1681033, RCert.primeFac [(11, 1), (255750819689, 1), (2833754663683, 1)] []),
  (1681039, RCert.comp 709),
  (1681073, RCert.primeFac [(11, 1), (61, 1), (181, 1), (2523502411, 1), (26012842777, 1)] []),
  (1681103, RCert.primeFac [(87511, 1), (91105687338149536457, 1)] []),
  (1681109, RCert.comp 659),
  (1681129, RCert.primeFac [(2767, 1), (26339, 1), (2149039, 1), (50905983299, 1)] [])
]

def chunk2Known : List ℕ := bankPrimes chunk2BankB (bankPrimes chunk2BankA [])
def chunk3KnownA : List ℕ := bankPrimes chunk3BankA chunk2Known
def chunk3KnownB : List ℕ := bankPrimes chunk3BankB chunk3KnownA
def chunk3Known : List ℕ := bankPrimes chunk3BankC chunk3KnownB

lemma chunk3BankA_ok : checkBank chunk3BankA chunk2Known = true := by decide +kernel
lemma chunk3BankB_ok : checkBank chunk3BankB chunk3KnownA = true := by decide +kernel
lemma chunk3BankC_ok : checkBank chunk3BankC chunk3KnownB = true := by decide +kernel

lemma chunk3_known_prime : ∀ q ∈ chunk3Known, q.Prime := by
  have hA : ∀ q ∈ chunk3KnownA, q.Prime :=
    checkBank_sound chunk3BankA chunk2Known chunk2_known_prime chunk3BankA_ok
  have hB : ∀ q ∈ chunk3KnownB, q.Prime :=
    checkBank_sound chunk3BankB chunk3KnownA hA chunk3BankB_ok
  exact checkBank_sound chunk3BankC chunk3KnownB hB chunk3BankC_ok

lemma chunk3aRange_ok : checkRangeAuto chunk3Known 1680151 250 chunk3aCerts = true := by decide +kernel
lemma chunk3bRange_ok : checkRangeAuto chunk3Known 1680401 250 chunk3bCerts = true := by decide +kernel
lemma chunk3cRange_ok : checkRangeAuto chunk3Known 1680651 250 chunk3cCerts = true := by decide +kernel
lemma chunk3dRange_ok : checkRangeAuto chunk3Known 1680901 250 chunk3dCerts = true := by decide +kernel

lemma reduced_chunk3a : ReducedDivisorRange 1680151 1680400 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk3Known chunk3_known_prime 250 1680151 chunk3aCerts chunk3aRange_ok
    r hlo (by omega)

lemma reduced_chunk3b : ReducedDivisorRange 1680401 1680650 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk3Known chunk3_known_prime 250 1680401 chunk3bCerts chunk3bRange_ok
    r hlo (by omega)

lemma reduced_chunk3c : ReducedDivisorRange 1680651 1680900 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk3Known chunk3_known_prime 250 1680651 chunk3cCerts chunk3cRange_ok
    r hlo (by omega)

lemma reduced_chunk3d : ReducedDivisorRange 1680901 1681150 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk3Known chunk3_known_prime 250 1680901 chunk3dCerts chunk3dRange_ok
    r hlo (by omega)

lemma reduced_of_tail_v4 (hTail : ReducedDivisorRange 1681151 5038846) :
    ReducedDivisorProblem :=
  reduced_of_tail_v3
    (reduced_of_split reduced_chunk3a
      (reduced_of_split reduced_chunk3b
        (reduced_of_split reduced_chunk3c
          (reduced_of_split reduced_chunk3d hTail))))

/-! ### 4. Chunk 4: Certified `[1681151, 1682650]` (1,500 integers; total 3,032 certified) -/

def chunk4BankA : List PrimeStep :=
[
  PrimeStep.lucas 135607 3 [(2, 1), (3, 1), (97, 1), (233, 1)],
  PrimeStep.lucas 369851 2 [(2, 1), (5, 2), (13, 1), (569, 1)],
  PrimeStep.lucas 40683611 2 [(2, 1), (5, 1), (11, 1), (369851, 1)],
  PrimeStep.lucas 653 2 [(2, 2), (163, 1)],
  PrimeStep.lucas 255977 3 [(2, 3), (7, 2), (653, 1)],
  PrimeStep.lucas 5474324123 2 [(2, 1), (17, 2), (37, 1), (255977, 1)],
  PrimeStep.lucas 1445221568473 5 [(2, 3), (3, 1), (11, 1), (5474324123, 1)],
  PrimeStep.lucas 4229 2 [(2, 2), (7, 1), (151, 1)],
  PrimeStep.lucas 257 3 [(2, 8)],
  PrimeStep.lucas 439 15 [(2, 1), (3, 1), (73, 1)],
  PrimeStep.lucas 857 3 [(2, 3), (107, 1)],
  PrimeStep.lucas 8792821 13 [(2, 2), (3, 3), (5, 1), (19, 1), (857, 1)],
  PrimeStep.lucas 80207807136657917 2 [(2, 2), (17, 1), (29, 1), (41, 1), (257, 1), (439, 1), (8792821, 1)],
  PrimeStep.lucas 1279 3 [(2, 1), (3, 2), (71, 1)],
  PrimeStep.lucas 29269 6 [(2, 2), (3, 3), (271, 1)],
  PrimeStep.lucas 6124889 3 [(2, 3), (7, 1), (11, 1), (61, 1), (163, 1)],
  PrimeStep.lucas 823 3 [(2, 1), (3, 1), (137, 1)],
  PrimeStep.lucas 192583 3 [(2, 1), (3, 2), (13, 1), (823, 1)],
  PrimeStep.lucas 58545233 3 [(2, 4), (19, 1), (192583, 1)],
  PrimeStep.lucas 34775868403 2 [(2, 1), (3, 3), (11, 1), (58545233, 1)],
  PrimeStep.lucas 195469 2 [(2, 2), (3, 1), (7, 1), (13, 1), (179, 1)],
  PrimeStep.lucas 2273 3 [(2, 5), (71, 1)],
  PrimeStep.lucas 4547 2 [(2, 1), (2273, 1)],
  PrimeStep.lucas 27283 5 [(2, 1), (3, 1), (4547, 1)],
  PrimeStep.lucas 436529 3 [(2, 4), (27283, 1)],
  PrimeStep.lucas 442243 5 [(2, 1), (3, 2), (79, 1), (311, 1)],
  PrimeStep.lucas 1768973 2 [(2, 2), (442243, 1)],
  PrimeStep.lucas 99062489 3 [(2, 3), (7, 1), (1768973, 1)],
  PrimeStep.lucas 1988382279209 6 [(2, 3), (13, 1), (193, 1), (99062489, 1)],
  PrimeStep.lucas 82793 3 [(2, 3), (79, 1), (131, 1)],
  PrimeStep.lucas 165587 2 [(2, 1), (82793, 1)],
  PrimeStep.lucas 2061558151 3 [(2, 1), (3, 1), (5, 2), (83, 1), (165587, 1)],
  PrimeStep.lucas 313 10 [(2, 3), (3, 1), (13, 1)],
  PrimeStep.lucas 1879 6 [(2, 1), (3, 1), (313, 1)],
  PrimeStep.lucas 7517 2 [(2, 2), (1879, 1)],
  PrimeStep.lucas 9791 11 [(2, 1), (5, 1), (11, 1), (89, 1)],
  PrimeStep.lucas 1370741 2 [(2, 2), (5, 1), (7, 1), (9791, 1)],
  PrimeStep.lucas 17908108848587 2 [(2, 1), (11, 1), (79, 1), (7517, 1), (1370741, 1)],
  PrimeStep.lucas 3868151511294793 5 [(2, 3), (3, 3), (17908108848587, 1)],
  PrimeStep.lucas 99991 6 [(2, 1), (3, 2), (5, 1), (11, 1), (101, 1)],
  PrimeStep.lucas 677 2 [(2, 2), (13, 2)],
  PrimeStep.lucas 367 6 [(2, 1), (3, 1), (61, 1)],
  PrimeStep.lucas 1451 2 [(2, 1), (5, 2), (29, 1)],
  PrimeStep.lucas 154429931 2 [(2, 1), (5, 1), (29, 1), (367, 1), (1451, 1)],
  PrimeStep.lucas 30737424606379 2 [(2, 1), (3, 1), (7, 2), (677, 1), (154429931, 1)],
  PrimeStep.lucas 2750138854381941889 7 [(2, 7), (3, 1), (233, 1), (30737424606379, 1)],
  PrimeStep.lucas 41539 3 [(2, 1), (3, 1), (7, 1), (23, 1), (43, 1)],
  PrimeStep.lucas 93096126787 2 [(2, 1), (3, 1), (13, 1), (59, 1), (487, 1), (41539, 1)],
  PrimeStep.lucas 2671 7 [(2, 1), (3, 1), (5, 1), (89, 1)],
  PrimeStep.lucas 5791 6 [(2, 1), (3, 1), (5, 1), (193, 1)],
  PrimeStep.lucas 692287 3 [(2, 1), (3, 1), (7, 1), (53, 1), (311, 1)],
  PrimeStep.lucas 16036136069 2 [(2, 2), (5791, 1), (692287, 1)],
  PrimeStep.lucas 85665038880599 23 [(2, 1), (2671, 1), (16036136069, 1)],
  PrimeStep.lucas 59327269 2 [(2, 2), (3, 1), (7, 1), (11, 2), (13, 1), (449, 1)],
  PrimeStep.lucas 1657 11 [(2, 3), (3, 2), (23, 1)],
  PrimeStep.lucas 255179 6 [(2, 1), (7, 1), (11, 1), (1657, 1)],
  PrimeStep.lucas 347 2 [(2, 1), (173, 1)],
  PrimeStep.lucas 2777 3 [(2, 3), (347, 1)],
  PrimeStep.lucas 16212127 6 [(2, 1), (3, 1), (7, 1), (139, 1), (2777, 1)],
  PrimeStep.lucas 57917920980263 7 [(2, 1), (7, 1), (255179, 1), (16212127, 1)],
  PrimeStep.lucas 64747 5 [(2, 1), (3, 3), (11, 1), (109, 1)],
  PrimeStep.lucas 379 2 [(2, 1), (3, 3), (7, 1)],
  PrimeStep.lucas 5281 7 [(2, 5), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 656491673 3 [(2, 3), (41, 1), (379, 1), (5281, 1)],
  PrimeStep.lucas 13697 3 [(2, 7), (107, 1)],
  PrimeStep.lucas 201756811 2 [(2, 1), (3, 1), (5, 1), (491, 1), (13697, 1)],
  PrimeStep.lucas 187633834231 7 [(2, 1), (3, 1), (5, 1), (31, 1), (201756811, 1)],
  PrimeStep.lucas 14519 13 [(2, 1), (7, 1), (17, 1), (61, 1)],
  PrimeStep.lucas 435571 2 [(2, 1), (3, 1), (5, 1), (14519, 1)],
  PrimeStep.lucas 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 719 11 [(2, 1), (359, 1)],
  PrimeStep.lucas 8629 6 [(2, 2), (3, 1), (719, 1)],
  PrimeStep.lucas 245443277 2 [(2, 2), (13, 1), (547, 1), (8629, 1)],
  PrimeStep.lucas 10523625944653 2 [(2, 2), (3, 3), (397, 1), (245443277, 1)],
  PrimeStep.lucas 1127611423979259158299 3 [(2, 1), (3, 1), (41, 1), (435571, 1), (10523625944653, 1)],
  PrimeStep.lucas 1747 2 [(2, 1), (3, 2), (97, 1)],
  PrimeStep.lucas 10433 3 [(2, 6), (163, 1)],
  PrimeStep.lucas 125197 2 [(2, 2), (3, 1), (10433, 1)],
  PrimeStep.lucas 2253547 3 [(2, 1), (3, 2), (125197, 1)],
  PrimeStep.lucas 8429 2 [(2, 2), (7, 2), (43, 1)],
  PrimeStep.lucas 67433 3 [(2, 3), (8429, 1)],
  PrimeStep.lucas 6878167 3 [(2, 1), (3, 1), (17, 1), (67433, 1)],
  PrimeStep.lucas 37417228481 3 [(2, 6), (5, 1), (17, 1), (6878167, 1)],
  PrimeStep.lucas 1429 6 [(2, 2), (3, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 641 3 [(2, 7), (5, 1)],
  PrimeStep.lucas 1283 2 [(2, 1), (641, 1)],
  PrimeStep.lucas 10738711 14 [(2, 1), (3, 3), (5, 1), (31, 1), (1283, 1)],
  PrimeStep.lucas 18229 2 [(2, 2), (3, 1), (7, 2), (31, 1)],
  PrimeStep.lucas 11885309 2 [(2, 2), (163, 1), (18229, 1)],
  PrimeStep.lucas 102498904817 3 [(2, 4), (7, 2), (11, 1), (11885309, 1)],
  PrimeStep.lucas 10259 2 [(2, 1), (23, 1), (223, 1)],
  PrimeStep.lucas 7681 17 [(2, 9), (3, 1), (5, 1)],
  PrimeStep.lucas 2333 2 [(2, 2), (11, 1), (53, 1)],
  PrimeStep.lucas 139981 10 [(2, 2), (3, 1), (5, 1), (2333, 1)],
  PrimeStep.lucas 36989979251 2 [(2, 1), (5, 3), (7, 1), (151, 1), (139981, 1)],
  PrimeStep.lucas 242070266094145213 6 [(2, 2), (3, 1), (71, 1), (7681, 1), (36989979251, 1)],
  PrimeStep.lucas 968281064376580853 2 [(2, 2), (242070266094145213, 1)],
  PrimeStep.lucas 601 7 [(2, 3), (3, 1), (5, 2)],
  PrimeStep.lucas 36061 2 [(2, 2), (3, 1), (5, 1), (601, 1)],
  PrimeStep.lucas 360611 2 [(2, 1), (5, 1), (36061, 1)],
  PrimeStep.lucas 721223 5 [(2, 1), (360611, 1)],
  PrimeStep.lucas 5303 5 [(2, 1), (11, 1), (241, 1)],
  PrimeStep.lucas 33377083 3 [(2, 1), (3, 1), (1049, 1), (5303, 1)],
  PrimeStep.lucas 48144639865019 2 [(2, 1), (721223, 1), (33377083, 1)],
  PrimeStep.lucas 41885836682566531 2 [(2, 1), (3, 1), (5, 1), (29, 1), (48144639865019, 1)],
  PrimeStep.lucas 769777906552207706719 3 [(2, 1), (3, 2), (1021, 1), (41885836682566531, 1)],
  PrimeStep.lucas 40151 11 [(2, 1), (5, 2), (11, 1), (73, 1)],
  PrimeStep.lucas 13463 5 [(2, 1), (53, 1), (127, 1)],
  PrimeStep.lucas 188483 2 [(2, 1), (7, 1), (13463, 1)],
  PrimeStep.lucas 556401817 7 [(2, 3), (3, 2), (41, 1), (188483, 1)],
  PrimeStep.lucas 739 3 [(2, 1), (3, 2), (41, 1)],
  PrimeStep.lucas 1618411 2 [(2, 1), (3, 1), (5, 1), (73, 1), (739, 1)],
  PrimeStep.lucas 32462087839 3 [(2, 1), (3, 1), (3343, 1), (1618411, 1)],
  PrimeStep.lucas 4027 3 [(2, 1), (3, 1), (11, 1), (61, 1)],
  PrimeStep.lucas 181871 7 [(2, 1), (5, 1), (13, 1), (1399, 1)],
  PrimeStep.lucas 33289 29 [(2, 3), (3, 1), (19, 1), (73, 1)],
  PrimeStep.lucas 1822703 5 [(2, 1), (7, 3), (2657, 1)],
  PrimeStep.lucas 3645407 5 [(2, 1), (1822703, 1)],
  PrimeStep.lucas 242703907247 5 [(2, 1), (33289, 1), (3645407, 1)],
  PrimeStep.lucas 1361568919655671 6 [(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (242703907247, 1)]
]

def chunk4BankB : List PrimeStep :=
[
  PrimeStep.lucas 1981039207893572323529 3 [(2, 3), (181871, 1), (1361568919655671, 1)],
  PrimeStep.lucas 493067 2 [(2, 1), (7, 1), (41, 1), (859, 1)],
  PrimeStep.lucas 6902939 2 [(2, 1), (7, 1), (493067, 1)],
  PrimeStep.lucas 975521 11 [(2, 5), (5, 1), (7, 1), (13, 1), (67, 1)],
  PrimeStep.lucas 13606100608963 2 [(2, 1), (3, 1), (23, 1), (211, 1), (479, 1), (975521, 1)],
  PrimeStep.lucas 9551482627492027 2 [(2, 1), (3, 3), (13, 1), (13606100608963, 1)],
  PrimeStep.lucas 25057 5 [(2, 5), (3, 3), (29, 1)],
  PrimeStep.lucas 1152623 5 [(2, 1), (23, 1), (25057, 1)],
  PrimeStep.lucas 18068933 2 [(2, 2), (7, 1), (61, 1), (71, 1), (149, 1)],
  PrimeStep.lucas 424961 3 [(2, 10), (5, 1), (83, 1)],
  PrimeStep.lucas 266025587 2 [(2, 1), (313, 1), (424961, 1)],
  PrimeStep.lucas 6921789851215686241 13 [(2, 5), (3, 2), (5, 1), (18068933, 1), (266025587, 1)],
  PrimeStep.lucas 1553 3 [(2, 4), (97, 1)],
  PrimeStep.lucas 37273 5 [(2, 3), (3, 1), (1553, 1)],
  PrimeStep.lucas 12497 3 [(2, 4), (11, 1), (71, 1)],
  PrimeStep.lucas 174959 7 [(2, 1), (7, 1), (12497, 1)],
  PrimeStep.lucas 349919 11 [(2, 1), (174959, 1)],
  PrimeStep.lucas 2543 5 [(2, 1), (31, 1), (41, 1)],
  PrimeStep.lucas 30517 2 [(2, 2), (3, 1), (2543, 1)],
  PrimeStep.lucas 189449537 3 [(2, 6), (97, 1), (30517, 1)],
  PrimeStep.lucas 611724976991521 22 [(2, 5), (3, 1), (5, 1), (7, 1), (31, 2), (189449537, 1)],
  PrimeStep.lucas 189509 2 [(2, 2), (11, 1), (59, 1), (73, 1)],
  PrimeStep.lucas 5737 5 [(2, 3), (3, 1), (239, 1)],
  PrimeStep.lucas 4583 5 [(2, 1), (29, 1), (79, 1)],
  PrimeStep.lucas 12671 14 [(2, 1), (5, 1), (7, 1), (181, 1)],
  PrimeStep.lucas 25343 5 [(2, 1), (12671, 1)],
  PrimeStep.lucas 14445511 3 [(2, 1), (3, 1), (5, 1), (19, 1), (25343, 1)],
  PrimeStep.lucas 132407553827 2 [(2, 1), (4583, 1), (14445511, 1)],
  PrimeStep.lucas 97231633447103873 3 [(2, 7), (5737, 1), (132407553827, 1)],
  PrimeStep.lucas 13183 3 [(2, 1), (3, 1), (13, 3)],
  PrimeStep.lucas 197759 7 [(2, 1), (11, 1), (89, 1), (101, 1)],
  PrimeStep.lucas 5861 3 [(2, 2), (5, 1), (293, 1)],
  PrimeStep.lucas 11447 5 [(2, 1), (59, 1), (97, 1)],
  PrimeStep.lucas 206047 7 [(2, 1), (3, 2), (11447, 1)],
  PrimeStep.lucas 824189 2 [(2, 2), (206047, 1)],
  PrimeStep.lucas 19322286917 2 [(2, 2), (5861, 1), (824189, 1)],
  PrimeStep.lucas 251 6 [(2, 1), (5, 3)],
  PrimeStep.lucas 503 5 [(2, 1), (251, 1)],
  PrimeStep.lucas 52501 10 [(2, 2), (3, 1), (5, 4), (7, 1)],
  PrimeStep.lucas 11465211689164400753 5 [(2, 4), (13, 1), (19, 1), (263, 1), (503, 1), (617, 1), (677, 1), (52501, 1)],
  PrimeStep.lucas 117973 5 [(2, 2), (3, 2), (29, 1), (113, 1)],
  PrimeStep.lucas 471893 2 [(2, 2), (117973, 1)],
  PrimeStep.lucas 18089 3 [(2, 3), (7, 1), (17, 1), (19, 1)],
  PrimeStep.lucas 14794111 6 [(2, 1), (3, 3), (5, 1), (157, 1), (349, 1)],
  PrimeStep.lucas 734323689123977 3 [(2, 3), (7, 3), (18089, 1), (14794111, 1)],
  PrimeStep.lucas 167425801120266757 2 [(2, 2), (3, 1), (19, 1), (734323689123977, 1)],
  PrimeStep.lucas 5669 3 [(2, 2), (13, 1), (109, 1)],
  PrimeStep.lucas 39971 2 [(2, 1), (5, 1), (7, 1), (571, 1)],
  PrimeStep.lucas 16763 2 [(2, 1), (17, 2), (29, 1)],
  PrimeStep.lucas 1039307 2 [(2, 1), (31, 1), (16763, 1)],
  PrimeStep.lucas 498300499 3 [(2, 1), (3, 4), (17, 1), (19, 1), (89, 1), (107, 1)],
  PrimeStep.lucas 7979865249664070835289277 2 [(2, 2), (17, 1), (5669, 1), (39971, 1), (1039307, 1), (498300499, 1)],
  PrimeStep.lucas 12043 2 [(2, 1), (3, 3), (223, 1)],
  PrimeStep.lucas 21407 5 [(2, 1), (7, 1), (11, 1), (139, 1)],
  PrimeStep.lucas 2264861 3 [(2, 2), (5, 1), (13, 1), (31, 1), (281, 1)],
  PrimeStep.lucas 1454516382811 7 [(2, 1), (3, 1), (5, 1), (21407, 1), (2264861, 1)],
  PrimeStep.lucas 1681607116626515809 7 [(2, 5), (3, 1), (12043, 1), (1454516382811, 1)],
  PrimeStep.lucas 43777 5 [(2, 8), (3, 2), (19, 1)],
  PrimeStep.lucas 20407 5 [(2, 1), (3, 1), (19, 1), (179, 1)],
  PrimeStep.lucas 122443 2 [(2, 1), (3, 1), (20407, 1)],
  PrimeStep.lucas 639887119 3 [(2, 1), (3, 1), (13, 1), (67, 1), (122443, 1)],
  PrimeStep.lucas 6398871191 11 [(2, 1), (5, 1), (639887119, 1)],
  PrimeStep.lucas 19603 2 [(2, 1), (3, 4), (11, 2)],
  PrimeStep.lucas 2430773 2 [(2, 2), (31, 1), (19603, 1)],
  PrimeStep.lucas 28488659561 3 [(2, 3), (5, 1), (293, 1), (2430773, 1)],
  PrimeStep.lucas 8647 3 [(2, 1), (3, 1), (11, 1), (131, 1)],
  PrimeStep.lucas 23035609 23 [(2, 3), (3, 2), (37, 1), (8647, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 8089 17 [(2, 3), (3, 1), (337, 1)],
  PrimeStep.lucas 6021950257 5 [(2, 4), (3, 2), (7, 2), (17, 1), (61, 1), (823, 1)],
  PrimeStep.lucas 24087801029 2 [(2, 2), (6021950257, 1)],
  PrimeStep.lucas 346436583646927019 2 [(2, 1), (7, 1), (127, 1), (8089, 1), (24087801029, 1)],
  PrimeStep.lucas 65099 2 [(2, 1), (11, 2), (269, 1)],
  PrimeStep.lucas 130199 11 [(2, 1), (65099, 1)],
  PrimeStep.lucas 2603981 2 [(2, 2), (5, 1), (130199, 1)],
  PrimeStep.lucas 5207963 2 [(2, 1), (2603981, 1)],
  PrimeStep.lucas 18461 2 [(2, 2), (5, 1), (13, 1), (71, 1)],
  PrimeStep.lucas 8085919 6 [(2, 1), (3, 1), (73, 1), (18461, 1)],
  PrimeStep.lucas 2167026293 2 [(2, 2), (67, 1), (8085919, 1)],
  PrimeStep.lucas 7064505715181 2 [(2, 2), (5, 1), (163, 1), (2167026293, 1)],
  PrimeStep.lucas 14129011430363 2 [(2, 1), (7064505715181, 1)],
  PrimeStep.lucas 4267835387842639673003 2 [(2, 1), (29, 1), (5207963, 1), (14129011430363, 1)],
  PrimeStep.lucas 725532015933248744410511 19 [(2, 1), (5, 1), (17, 1), (4267835387842639673003, 1)],
  PrimeStep.lucas 15061 2 [(2, 2), (3, 1), (5, 1), (251, 1)],
  PrimeStep.lucas 3491 2 [(2, 1), (5, 1), (349, 1)],
  PrimeStep.lucas 6983 5 [(2, 1), (3491, 1)],
  PrimeStep.lucas 167593 10 [(2, 3), (3, 1), (6983, 1)],
  PrimeStep.lucas 1453 2 [(2, 2), (3, 1), (11, 2)],
  PrimeStep.lucas 75557 2 [(2, 2), (13, 1), (1453, 1)],
  PrimeStep.lucas 1877 2 [(2, 2), (7, 1), (67, 1)],
  PrimeStep.lucas 15017 3 [(2, 3), (1877, 1)],
  PrimeStep.lucas 270307 3 [(2, 1), (3, 2), (15017, 1)],
  PrimeStep.lucas 88660697 3 [(2, 3), (41, 1), (270307, 1)],
  PrimeStep.lucas 3161897925684089 3 [(2, 3), (59, 1), (75557, 1), (88660697, 1)],
  PrimeStep.lucas 3041 3 [(2, 5), (5, 1), (19, 1)],
  PrimeStep.lucas 24329 3 [(2, 3), (3041, 1)],
  PrimeStep.lucas 239137 5 [(2, 5), (3, 1), (47, 1), (53, 1)],
  PrimeStep.lucas 16371750901423 3 [(2, 1), (3, 1), (7, 1), (67, 1), (24329, 1), (239137, 1)],
  PrimeStep.lucas 98492453422960769 3 [(2, 7), (47, 1), (16371750901423, 1)],
  PrimeStep.lucas 316357760394549990029 2 [(2, 2), (11, 1), (73, 1), (98492453422960769, 1)],
  PrimeStep.lucas 9490732811836499700871 6 [(2, 1), (3, 1), (5, 1), (316357760394549990029, 1)],
  PrimeStep.lucas 1061 2 [(2, 2), (5, 1), (53, 1)],
  PrimeStep.lucas 82759 3 [(2, 1), (3, 1), (13, 1), (1061, 1)],
  PrimeStep.lucas 929 3 [(2, 5), (29, 1)],
  PrimeStep.lucas 593 3 [(2, 4), (37, 1)],
  PrimeStep.lucas 17791 3 [(2, 1), (3, 1), (5, 1), (593, 1)],
  PrimeStep.lucas 297501103 5 [(2, 1), (3, 2), (929, 1), (17791, 1)],
  PrimeStep.lucas 9721 7 [(2, 3), (3, 5), (5, 1)],
  PrimeStep.lucas 8904437 2 [(2, 2), (229, 1), (9721, 1)],
  PrimeStep.lucas 658928339 2 [(2, 1), (37, 1), (8904437, 1)],
  PrimeStep.lucas 7907140069 2 [(2, 2), (3, 1), (658928339, 1)],
  PrimeStep.lucas 6449 3 [(2, 4), (13, 1), (31, 1)],
  PrimeStep.lucas 2801 3 [(2, 4), (5, 2), (7, 1)],
  PrimeStep.lucas 10987 2 [(2, 1), (3, 1), (1831, 1)],
  PrimeStep.lucas 395533 2 [(2, 2), (3, 2), (10987, 1)],
  PrimeStep.lucas 3955331 2 [(2, 1), (5, 1), (395533, 1)],
  PrimeStep.lucas 696138257 3 [(2, 4), (11, 1), (3955331, 1)],
  PrimeStep.lucas 66296030767139 2 [(2, 1), (17, 1), (2801, 1), (696138257, 1)],
  PrimeStep.lucas 361701464645018381707 2 [(2, 1), (3, 2), (47, 1), (6449, 1), (66296030767139, 1)],
  PrimeStep.lucas 2179 7 [(2, 1), (3, 2), (11, 2)]
]

def chunk4BankC : List PrimeStep :=
[
  PrimeStep.lucas 1436417 3 [(2, 8), (31, 1), (181, 1)],
  PrimeStep.lucas 11689 7 [(2, 3), (3, 1), (487, 1)],
  PrimeStep.lucas 46757 2 [(2, 2), (11689, 1)],
  PrimeStep.lucas 2057309 2 [(2, 2), (11, 1), (46757, 1)],
  PrimeStep.lucas 1407199357 2 [(2, 2), (3, 2), (19, 1), (2057309, 1)],
  PrimeStep.lucas 218303108508657853 2 [(2, 2), (3, 3), (1436417, 1), (1407199357, 1)],
  PrimeStep.lucas 13151 13 [(2, 1), (5, 2), (263, 1)],
  PrimeStep.lucas 355937 3 [(2, 5), (7, 2), (227, 1)],
  PrimeStep.lucas 1213 2 [(2, 2), (3, 1), (101, 1)],
  PrimeStep.lucas 92189 2 [(2, 2), (19, 1), (1213, 1)],
  PrimeStep.lucas 4739436491 2 [(2, 1), (5, 1), (53, 1), (97, 1), (92189, 1)],
  PrimeStep.lucas 9421999744109 2 [(2, 2), (7, 1), (71, 1), (4739436491, 1)],
  PrimeStep.lucas 3623 5 [(2, 1), (1811, 1)],
  PrimeStep.lucas 2608561 11 [(2, 4), (3, 2), (5, 1), (3623, 1)],
  PrimeStep.lucas 13001 3 [(2, 3), (5, 3), (13, 1)],
  PrimeStep.lucas 78007 3 [(2, 1), (3, 1), (13001, 1)],
  PrimeStep.lucas 12949163 2 [(2, 1), (83, 1), (78007, 1)],
  PrimeStep.lucas 185173030901 2 [(2, 2), (5, 2), (11, 1), (13, 1), (12949163, 1)],
  PrimeStep.lucas 7853 2 [(2, 2), (13, 1), (151, 1)],
  PrimeStep.lucas 6203 2 [(2, 1), (7, 1), (443, 1)],
  PrimeStep.lucas 1749247 5 [(2, 1), (3, 1), (47, 1), (6203, 1)],
  PrimeStep.lucas 6996989 2 [(2, 2), (1749247, 1)],
  PrimeStep.lucas 1733 2 [(2, 2), (433, 1)],
  PrimeStep.lucas 1372537 5 [(2, 3), (3, 2), (11, 1), (1733, 1)],
  PrimeStep.lucas 14650459939 10 [(2, 1), (3, 2), (593, 1), (1372537, 1)],
  PrimeStep.lucas 1949 2 [(2, 2), (487, 1)],
  PrimeStep.lucas 327433 13 [(2, 3), (3, 1), (7, 1), (1949, 1)],
  PrimeStep.lucas 39590578897 5 [(2, 4), (3, 1), (11, 1), (229, 1), (327433, 1)],
  PrimeStep.lucas 7253 2 [(2, 2), (7, 2), (37, 1)],
  PrimeStep.lucas 581351 11 [(2, 1), (5, 2), (7, 1), (11, 1), (151, 1)],
  PrimeStep.lucas 3305766421553 3 [(2, 4), (7, 2), (7253, 1), (581351, 1)],
  PrimeStep.lucas 1307 2 [(2, 1), (653, 1)],
  PrimeStep.lucas 2417951 7 [(2, 1), (5, 2), (37, 1), (1307, 1)],
  PrimeStep.lucas 4835903 5 [(2, 1), (2417951, 1)],
  PrimeStep.lucas 29015419 2 [(2, 1), (3, 1), (4835903, 1)],
  PrimeStep.lucas 881 3 [(2, 4), (5, 1), (11, 1)],
  PrimeStep.lucas 6159953 3 [(2, 4), (19, 1), (23, 1), (881, 1)],
  PrimeStep.lucas 19471 11 [(2, 1), (3, 1), (5, 1), (11, 1), (59, 1)],
  PrimeStep.lucas 27882473 3 [(2, 3), (179, 1), (19471, 1)],
  PrimeStep.lucas 3091585017667843 2 [(2, 1), (3, 2), (6159953, 1), (27882473, 1)],
  PrimeStep.lucas 11617 10 [(2, 5), (3, 1), (11, 2)],
  PrimeStep.lucas 117041 3 [(2, 4), (5, 1), (7, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 457 13 [(2, 3), (3, 1), (19, 1)],
  PrimeStep.lucas 4327 3 [(2, 1), (3, 1), (7, 1), (103, 1)],
  PrimeStep.lucas 179833 5 [(2, 3), (3, 1), (59, 1), (127, 1)],
  PrimeStep.lucas 200759446879 3 [(2, 1), (3, 1), (43, 1), (4327, 1), (179833, 1)],
  PrimeStep.lucas 5871812302316993 3 [(2, 6), (457, 1), (200759446879, 1)],
  PrimeStep.lucas 3580513 7 [(2, 5), (3, 1), (13, 1), (19, 1), (151, 1)],
  PrimeStep.lucas 937 5 [(2, 3), (3, 2), (13, 1)],
  PrimeStep.lucas 5623 5 [(2, 1), (3, 1), (937, 1)],
  PrimeStep.lucas 1405751 7 [(2, 1), (5, 3), (5623, 1)],
  PrimeStep.lucas 2811503 5 [(2, 1), (1405751, 1)],
  PrimeStep.lucas 1097 3 [(2, 3), (137, 1)],
  PrimeStep.lucas 15359 11 [(2, 1), (7, 1), (1097, 1)],
  PrimeStep.lucas 3071801 11 [(2, 3), (5, 2), (15359, 1)],
  PrimeStep.lucas 221169673 5 [(2, 3), (3, 2), (3071801, 1)],
  PrimeStep.lucas 1243638398297039 17 [(2, 1), (2811503, 1), (221169673, 1)],
  PrimeStep.lucas 1579 3 [(2, 1), (3, 1), (263, 1)],
  PrimeStep.lucas 15791 29 [(2, 1), (5, 1), (1579, 1)],
  PrimeStep.lucas 28661 2 [(2, 2), (5, 1), (1433, 1)],
  PrimeStep.lucas 36779 2 [(2, 1), (7, 1), (37, 1), (71, 1)],
  PrimeStep.lucas 441349 6 [(2, 2), (3, 1), (36779, 1)],
  PrimeStep.lucas 5296189 2 [(2, 2), (3, 1), (441349, 1)],
  PrimeStep.lucas 96027820997622114019 2 [(2, 1), (3, 1), (11, 1), (607, 1), (15791, 1), (28661, 1), (5296189, 1)],
  PrimeStep.lucas 12119 7 [(2, 1), (73, 1), (83, 1)],
  PrimeStep.lucas 24239 13 [(2, 1), (12119, 1)],
  PrimeStep.lucas 5923 2 [(2, 1), (3, 2), (7, 1), (47, 1)],
  PrimeStep.lucas 130307 2 [(2, 1), (11, 1), (5923, 1)],
  PrimeStep.lucas 6673 5 [(2, 4), (3, 1), (139, 1)],
  PrimeStep.lucas 237217 5 [(2, 5), (3, 1), (7, 1), (353, 1)],
  PrimeStep.lucas 421317716752561 7 [(2, 4), (3, 1), (5, 1), (1109, 1), (6673, 1), (237217, 1)],
  PrimeStep.lucas 329403886301255797363 2 [(2, 1), (3, 1), (130307, 1), (421317716752561, 1)],
  PrimeStep.lucas 40853 2 [(2, 2), (7, 1), (1459, 1)],
  PrimeStep.lucas 81707 2 [(2, 1), (40853, 1)],
  PrimeStep.lucas 9463 3 [(2, 1), (3, 1), (19, 1), (83, 1)],
  PrimeStep.lucas 56779 2 [(2, 1), (3, 1), (9463, 1)],
  PrimeStep.lucas 3066067 2 [(2, 1), (3, 3), (56779, 1)],
  PrimeStep.lucas 4999 3 [(2, 1), (3, 1), (7, 2), (17, 1)],
  PrimeStep.lucas 29184163 7 [(2, 1), (3, 1), (7, 1), (139, 1), (4999, 1)],
  PrimeStep.lucas 4447 3 [(2, 1), (3, 2), (13, 1), (19, 1)],
  PrimeStep.lucas 26683 2 [(2, 1), (3, 1), (4447, 1)],
  PrimeStep.lucas 44269 2 [(2, 2), (3, 1), (7, 1), (17, 1), (31, 1)],
  PrimeStep.lucas 716574679 3 [(2, 1), (3, 1), (283, 1), (397, 1), (1063, 1)],
  PrimeStep.lucas 184876267183 3 [(2, 1), (3, 1), (43, 1), (716574679, 1)],
  PrimeStep.lucas 299250287123437436029 2 [(2, 2), (3, 1), (11, 1), (277, 1), (44269, 1), (184876267183, 1)],
  PrimeStep.lucas 13831 6 [(2, 1), (3, 1), (5, 1), (461, 1)],
  PrimeStep.lucas 995833 5 [(2, 3), (3, 2), (13831, 1)],
  PrimeStep.lucas 69708311 19 [(2, 1), (5, 1), (7, 1), (995833, 1)],
  PrimeStep.lucas 1693 2 [(2, 2), (3, 2), (47, 1)],
  PrimeStep.lucas 172687 3 [(2, 1), (3, 1), (17, 1), (1693, 1)],
  PrimeStep.lucas 809211283 2 [(2, 1), (3, 1), (11, 1), (71, 1), (172687, 1)],
  PrimeStep.lucas 7984952365613598490109653 2 [(2, 2), (3, 2), (7, 1), (97, 1), (5791, 1), (69708311, 1), (809211283, 1)],
  PrimeStep.lucas 426737 3 [(2, 4), (149, 1), (179, 1)],
  PrimeStep.lucas 613 2 [(2, 2), (3, 2), (17, 1)],
  PrimeStep.lucas 39233 3 [(2, 6), (613, 1)],
  PrimeStep.lucas 78467 2 [(2, 1), (39233, 1)],
  PrimeStep.lucas 12397787 2 [(2, 1), (79, 1), (78467, 1)],
  PrimeStep.lucas 14929 7 [(2, 4), (3, 1), (311, 1)],
  PrimeStep.lucas 29290699 2 [(2, 1), (3, 2), (109, 1), (14929, 1)],
  PrimeStep.lucas 377322784519 3 [(2, 1), (3, 1), (19, 1), (113, 1), (29290699, 1)],
  PrimeStep.lucas 1509291138077 2 [(2, 2), (377322784519, 1)],
  PrimeStep.lucas 9343 5 [(2, 1), (3, 3), (173, 1)],
  PrimeStep.lucas 151241 7 [(2, 3), (5, 1), (19, 1), (199, 1)],
  PrimeStep.lucas 302483 2 [(2, 1), (151241, 1)],
  PrimeStep.lucas 9679457 3 [(2, 5), (302483, 1)],
  PrimeStep.lucas 75267457633 15 [(2, 5), (3, 5), (9679457, 1)],
  PrimeStep.lucas 1953642130322149 2 [(2, 2), (3, 2), (7, 1), (103, 1), (75267457633, 1)],
  PrimeStep.lucas 7814568521288597 2 [(2, 2), (1953642130322149, 1)],
  PrimeStep.lucas 854663730036291276697 10 [(2, 3), (3, 2), (7, 2), (31, 1), (7814568521288597, 1)],
  PrimeStep.lucas 4733 5 [(2, 2), (7, 1), (13, 2)],
  PrimeStep.lucas 1123 2 [(2, 1), (3, 1), (11, 1), (17, 1)],
  PrimeStep.lucas 168451 2 [(2, 1), (3, 1), (5, 2), (1123, 1)],
  PrimeStep.lucas 1684511 11 [(2, 1), (5, 1), (168451, 1)],
  PrimeStep.lucas 1303 6 [(2, 1), (3, 1), (7, 1), (31, 1)],
  PrimeStep.lucas 765285779 2 [(2, 1), (31, 1), (1303, 1), (9473, 1)],
  PrimeStep.lucas 1754035005469 2 [(2, 2), (3, 1), (191, 1), (765285779, 1)],
  PrimeStep.lucas 8297 3 [(2, 3), (17, 1), (61, 1)],
  PrimeStep.lucas 37502441 6 [(2, 3), (5, 1), (113, 1), (8297, 1)],
  PrimeStep.lucas 1667 2 [(2, 1), (7, 2), (17, 1)],
  PrimeStep.lucas 1627 3 [(2, 1), (3, 1), (271, 1)]
]

def chunk4BankD : List PrimeStep :=
[
  PrimeStep.lucas 1070567 5 [(2, 1), (7, 1), (47, 1), (1627, 1)],
  PrimeStep.lucas 162512070601 21 [(2, 3), (3, 1), (5, 2), (11, 1), (23, 1), (1070567, 1)],
  PrimeStep.lucas 1625445730151203 2 [(2, 1), (3, 1), (1667, 1), (162512070601, 1)],
  PrimeStep.lucas 883 2 [(2, 1), (3, 2), (7, 2)],
  PrimeStep.lucas 3533 2 [(2, 2), (883, 1)],
  PrimeStep.lucas 49463 5 [(2, 1), (7, 1), (3533, 1)],
  PrimeStep.lucas 64679 17 [(2, 1), (73, 1), (443, 1)],
  PrimeStep.lucas 577 5 [(2, 6), (3, 2)],
  PrimeStep.lucas 3463 3 [(2, 1), (3, 1), (577, 1)],
  PrimeStep.lucas 3761 3 [(2, 4), (5, 1), (47, 1)],
  PrimeStep.lucas 7523 2 [(2, 1), (3761, 1)],
  PrimeStep.lucas 24593 3 [(2, 4), (29, 1), (53, 1)],
  PrimeStep.lucas 2562802001429 2 [(2, 2), (3463, 1), (7523, 1), (24593, 1)],
  PrimeStep.lucas 5125604002859 2 [(2, 1), (2562802001429, 1)],
  PrimeStep.lucas 16067 2 [(2, 1), (29, 1), (277, 1)],
  PrimeStep.lucas 307 5 [(2, 1), (3, 2), (17, 1)],
  PrimeStep.lucas 65699 2 [(2, 1), (107, 1), (307, 1)],
  PrimeStep.lucas 1423 3 [(2, 1), (3, 2), (79, 1)],
  PrimeStep.lucas 4712977 7 [(2, 4), (3, 2), (23, 1), (1423, 1)],
  PrimeStep.lucas 22840747555336019 2 [(2, 1), (7, 1), (11, 1), (479, 1), (65699, 1), (4712977, 1)],
  PrimeStep.lucas 659 2 [(2, 1), (7, 1), (47, 1)],
  PrimeStep.lucas 22827421 10 [(2, 2), (3, 5), (5, 1), (7, 1), (11, 1), (61, 1)],
  PrimeStep.lucas 184064024165407 3 [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (563, 1), (22827421, 1)],
  PrimeStep.lucas 736256096661629 2 [(2, 2), (184064024165407, 1)],
  PrimeStep.lucas 16398545162725056644779 2 [(2, 1), (3, 1), (43, 1), (131, 1), (659, 1), (736256096661629, 1)],
  PrimeStep.lucas 20173 2 [(2, 2), (3, 1), (41, 2)],
  PrimeStep.lucas 121039 3 [(2, 1), (3, 1), (20173, 1)],
  PrimeStep.lucas 1016001367 3 [(2, 1), (3, 1), (1399, 1), (121039, 1)],
  PrimeStep.lucas 385048262071129 7 [(2, 3), (3, 1), (15791, 1), (1016001367, 1)],
  PrimeStep.lucas 3631 15 [(2, 1), (3, 1), (5, 1), (11, 2)],
  PrimeStep.lucas 12821 2 [(2, 2), (5, 1), (641, 1)],
  PrimeStep.lucas 25643 2 [(2, 1), (12821, 1)],
  PrimeStep.lucas 820577 3 [(2, 5), (25643, 1)],
  PrimeStep.lucas 733 6 [(2, 2), (3, 1), (61, 1)],
  PrimeStep.lucas 6131 2 [(2, 1), (5, 1), (613, 1)],
  PrimeStep.lucas 12263 5 [(2, 1), (6131, 1)],
  PrimeStep.lucas 2017 5 [(2, 5), (3, 2), (7, 1)],
  PrimeStep.lucas 56477 2 [(2, 2), (7, 1), (2017, 1)],
  PrimeStep.lucas 2680440953958241 13 [(2, 5), (3, 1), (5, 1), (11, 1), (733, 1), (12263, 1), (56477, 1)],
  PrimeStep.lucas 8933 2 [(2, 2), (7, 1), (11, 1), (29, 1)],
  PrimeStep.lucas 407034145993 7 [(2, 3), (3, 1), (811, 1), (2341, 1), (8933, 1)],
  PrimeStep.lucas 2442204875959 3 [(2, 1), (3, 1), (407034145993, 1)],
  PrimeStep.lucas 23833 5 [(2, 3), (3, 2), (331, 1)],
  PrimeStep.lucas 59093 3 [(2, 2), (11, 1), (17, 1), (79, 1)],
  PrimeStep.lucas 3270219975019 2 [(2, 1), (3, 3), (43, 1), (23833, 1), (59093, 1)],
  PrimeStep.lucas 9311 7 [(2, 1), (5, 1), (7, 2), (19, 1)],
  PrimeStep.lucas 58779401 3 [(2, 3), (5, 2), (277, 1), (1061, 1)],
  PrimeStep.lucas 2551 6 [(2, 1), (3, 1), (5, 2), (17, 1)],
  PrimeStep.lucas 244897 5 [(2, 5), (3, 1), (2551, 1)],
  PrimeStep.lucas 129141045217 5 [(2, 5), (3, 2), (1831, 1), (244897, 1)],
  PrimeStep.lucas 2083 2 [(2, 1), (3, 1), (347, 1)],
  PrimeStep.lucas 6444803 2 [(2, 1), (7, 1), (13, 1), (17, 1), (2083, 1)],
  PrimeStep.lucas 1367 5 [(2, 1), (683, 1)],
  PrimeStep.lucas 314983 5 [(2, 1), (3, 3), (19, 1), (307, 1)],
  PrimeStep.lucas 42197012579 6 [(2, 1), (7, 2), (1367, 1), (314983, 1)],
  PrimeStep.lucas 1161430574224397 2 [(2, 2), (7, 1), (983, 1), (42197012579, 1)],
  PrimeStep.lucas 6869 2 [(2, 2), (17, 1), (101, 1)],
  PrimeStep.lucas 96497 3 [(2, 4), (37, 1), (163, 1)],
  PrimeStep.lucas 46456550711 7 [(2, 1), (5, 1), (31, 1), (1553, 1), (96497, 1)],
  PrimeStep.lucas 28245582832289 3 [(2, 5), (19, 1), (46456550711, 1)],
  PrimeStep.lucas 275421093676944313251679 11 [(2, 1), (3, 1), (7, 1), (73, 1), (463, 1), (6869, 1), (28245582832289, 1)]
]

def chunk4aCerts : List (ℕ × RCert) :=
[
  (1681153, RCert.comp 463),
  (1681157, RCert.primeFac [(135607, 1), (40683611, 1), (1445221568473, 1)] []),
  (1681187, RCert.primeFac [(11, 1), (2137, 1), (4229, 1), (80207807136657917, 1)] []),
  (1681189, RCert.comp 167),
  (1681193, RCert.primeFac [(1279, 1), (29269, 1), (6124889, 1), (34775868403, 1)] []),
  (1681259, RCert.primeFac [(47, 1), (195469, 1), (436529, 1), (1988382279209, 1)] []),
  (1681279, RCert.primeFac [(2061558151, 1), (3868151511294793, 1)] []),
  (1681297, RCert.comp 757),
  (1681307, RCert.primeFac [(29, 1), (99991, 1), (2750138854381941889, 1)] []),
  (1681313, RCert.comp 157),
  (1681327, RCert.comp 113),
  (1681349, RCert.primeFac [(93096126787, 1), (85665038880599, 1)] []),
  (1681363, RCert.primeFac [(11, 1), (211, 1), (59327269, 1), (57917920980263, 1)] []),
  (1681397, RCert.primeFac [(64747, 1), (656491673, 1), (187633834231, 1)] []),
  (1681399, RCert.comp 409)
]

def chunk4bCerts : List (ℕ × RCert) :=
[
  (1681403, RCert.primeFac [(11, 1), (643, 1), (1127611423979259158299, 1)] []),
  (1681417, RCert.comp 977),
  (1681423, RCert.primeFac [(29, 1), (1747, 1), (1867, 1), (2253547, 1), (37417228481, 1)] []),
  (1681439, RCert.comp 307),
  (1681447, RCert.comp 419),
  (1681469, RCert.primeFac [(11, 1), (461, 1), (1429, 1), (10738711, 1), (102498904817, 1)] []),
  (1681483, RCert.comp 139),
  (1681489, RCert.comp 751),
  (1681517, RCert.primeFac [(11, 1), (73, 1), (10259, 1), (968281064376580853, 1)] []),
  (1681523, RCert.comp 167),
  (1681529, RCert.comp 503),
  (1681543, RCert.comp 109),
  (1681549, RCert.comp 101),
  (1681567, RCert.comp 941),
  (1681573, RCert.primeFac [(43, 1), (241, 1), (769777906552207706719, 1)] []),
  (1681579, RCert.primeFac [(11, 1), (40151, 1), (556401817, 1), (32462087839, 1)] []),
  (1681607, RCert.comp 127),
  (1681609, RCert.comp 193),
  (1681619, RCert.primeFac [(4027, 1), (1981039207893572323529, 1)] []),
  (1681627, RCert.comp 157),
  (1681643, RCert.comp 223),
  (1681649, RCert.primeFac [(11, 2), (6902939, 1), (9551482627492027, 1)] [])
]

def chunk4cCerts : List (ℕ × RCert) :=
[
  (1681679, RCert.primeFac [(1152623, 1), (6921789851215686241, 1)] []),
  (1681699, RCert.comp 701),
  (1681703, RCert.primeFac [(37273, 1), (349919, 1), (611724976991521, 1)] []),
  (1681717, RCert.primeFac [(433, 1), (189509, 1), (97231633447103873, 1)] []),
  (1681727, RCert.comp 991),
  (1681733, RCert.comp 173),
  (1681753, RCert.comp 383),
  (1681763, RCert.comp 149),
  (1681769, RCert.comp 479),
  (1681787, RCert.primeFac [(151, 1), (1049, 1), (13183, 1), (197759, 1), (19322286917, 1)] []),
  (1681789, RCert.comp 197),
  (1681817, RCert.primeFac [(683, 1), (1019, 1), (11465211689164400753, 1)] []),
  (1681819, RCert.comp 787),
  (1681837, RCert.primeFac [(101, 1), (471893, 1), (167425801120266757, 1)] []),
  (1681853, RCert.primeFac [(7979865249664070835289277, 1)] []),
  (1681879, RCert.primeFac [(563, 1), (8429, 1), (1681607116626515809, 1)] [])
]

def chunk4dCerts : List (ℕ × RCert) :=
[
  (1681903, RCert.primeFac [(43777, 1), (6398871191, 1), (28488659561, 1)] []),
  (1681907, RCert.primeFac [(23035609, 1), (346436583646927019, 1)] []),
  (1681949, RCert.comp 137),
  (1681957, RCert.primeFac [(11, 1), (725532015933248744410511, 1)] []),
  (1681969, RCert.comp 541),
  (1681973, RCert.primeFac [(15061, 1), (167593, 1), (3161897925684089, 1)] []),
  (1681987, RCert.comp 863),
  (1682027, RCert.comp 233),
  (1682033, RCert.comp 181),
  (1682039, RCert.comp 139),
  (1682047, RCert.primeFac [(29, 2), (9490732811836499700871, 1)] []),
  (1682053, RCert.comp 307),
  (1682063, RCert.comp 179),
  (1682069, RCert.primeFac [(41, 1), (82759, 1), (297501103, 1), (7907140069, 1)] []),
  (1682113, RCert.comp 293),
  (1682119, RCert.primeFac [(29, 1), (761, 1), (361701464645018381707, 1)] []),
  (1682123, RCert.primeFac [(97, 1), (173, 1), (2179, 1), (218303108508657853, 1)] []),
  (1682137, RCert.comp 191)
]

def chunk4eCerts : List (ℕ × RCert) :=
[
  (1682159, RCert.primeFac [(181, 1), (13151, 1), (355937, 1), (9421999744109, 1)] []),
  (1682173, RCert.comp 1291),
  (1682179, RCert.primeFac [(43, 1), (467, 1), (823, 1), (2608561, 1), (185173030901, 1)] []),
  (1682183, RCert.comp 197),
  (1682207, RCert.primeFac [(47, 1), (211, 1), (7853, 1), (6996989, 1), (14650459939, 1)] []),
  (1682209, RCert.comp 1297),
  (1682237, RCert.primeFac [(61, 1), (39590578897, 1), (3305766421553, 1)] []),
  (1682249, RCert.primeFac [(89, 1), (29015419, 1), (3091585017667843, 1)] []),
  (1682257, RCert.primeFac [(11617, 1), (117041, 1), (5871812302316993, 1)] []),
  (1682287, RCert.primeFac [(11, 1), (163, 1), (3580513, 1), (1243638398297039, 1)] []),
  (1682293, RCert.primeFac [(29, 1), (47, 1), (61, 1), (96027820997622114019, 1)] []),
  (1682299, RCert.comp 103),
  (1682309, RCert.comp 521),
  (1682323, RCert.comp 163),
  (1682333, RCert.primeFac [(24239, 1), (329403886301255797363, 1)] []),
  (1682347, RCert.comp 281),
  (1682357, RCert.comp 101),
  (1682363, RCert.primeFac [(823, 1), (1327, 1), (81707, 1), (3066067, 1), (29184163, 1)] []),
  (1682383, RCert.primeFac [(26683, 1), (299250287123437436029, 1)] []),
  (1682389, RCert.primeFac [(7984952365613598490109653, 1)] []),
  (1682399, RCert.primeFac [(426737, 1), (12397787, 1), (1509291138077, 1)] [])
]

def chunk4fCerts : List (ℕ × RCert) :=
[
  (1682407, RCert.primeFac [(9343, 1), (854663730036291276697, 1)] []),
  (1682413, RCert.primeFac [(571, 1), (4733, 1), (1684511, 1), (1754035005469, 1)] []),
  (1682419, RCert.comp 929),
  (1682449, RCert.primeFac [(131, 1), (37502441, 1), (1625445730151203, 1)] []),
  (1682453, RCert.comp 251),
  (1682467, RCert.comp 797),
  (1682477, RCert.primeFac [(487, 1), (49463, 1), (64679, 1), (5125604002859, 1)] []),
  (1682489, RCert.primeFac [(47, 1), (463, 1), (16067, 1), (22840747555336019, 1)] []),
  (1682497, RCert.comp 137),
  (1682509, RCert.primeFac [(487, 1), (16398545162725056644779, 1)] []),
  (1682533, RCert.comp 569),
  (1682537, RCert.primeFac [(61, 2), (101, 1), (229, 1), (241, 1), (385048262071129, 1)] []),
  (1682543, RCert.primeFac [(3631, 1), (820577, 1), (2680440953958241, 1)] []),
  (1682557, RCert.primeFac [(2442204875959, 1), (3270219975019, 1)] []),
  (1682567, RCert.primeFac [(113, 1), (9311, 1), (58779401, 1), (129141045217, 1)] []),
  (1682573, RCert.primeFac [(11, 1), (97, 1), (6444803, 1), (1161430574224397, 1)] []),
  (1682579, RCert.comp 257),
  (1682617, RCert.comp 911),
  (1682623, RCert.comp 127),
  (1682627, RCert.primeFac [(29, 1), (275421093676944313251679, 1)] [])
]

def chunk4KnownA : List ℕ := bankPrimes chunk4BankA chunk3Known
def chunk4KnownB : List ℕ := bankPrimes chunk4BankB chunk4KnownA
def chunk4KnownC : List ℕ := bankPrimes chunk4BankC chunk4KnownB
def chunk4Known : List ℕ := bankPrimes chunk4BankD chunk4KnownC

lemma chunk4BankA_ok : checkBank chunk4BankA chunk3Known = true := by decide +kernel
lemma chunk4BankB_ok : checkBank chunk4BankB chunk4KnownA = true := by decide +kernel
lemma chunk4BankC_ok : checkBank chunk4BankC chunk4KnownB = true := by decide +kernel
lemma chunk4BankD_ok : checkBank chunk4BankD chunk4KnownC = true := by decide +kernel

lemma chunk4_known_prime : ∀ q ∈ chunk4Known, q.Prime := by
  have hA : ∀ q ∈ chunk4KnownA, q.Prime :=
    checkBank_sound chunk4BankA chunk3Known chunk3_known_prime chunk4BankA_ok
  have hB : ∀ q ∈ chunk4KnownB, q.Prime :=
    checkBank_sound chunk4BankB chunk4KnownA hA chunk4BankB_ok
  have hC : ∀ q ∈ chunk4KnownC, q.Prime :=
    checkBank_sound chunk4BankC chunk4KnownB hB chunk4BankC_ok
  exact checkBank_sound chunk4BankD chunk4KnownC hC chunk4BankD_ok

lemma chunk4aRange_ok : checkRangeAuto chunk4Known 1681151 250 chunk4aCerts = true := by decide +kernel
lemma chunk4bRange_ok : checkRangeAuto chunk4Known 1681401 250 chunk4bCerts = true := by decide +kernel
lemma chunk4cRange_ok : checkRangeAuto chunk4Known 1681651 250 chunk4cCerts = true := by decide +kernel
lemma chunk4dRange_ok : checkRangeAuto chunk4Known 1681901 250 chunk4dCerts = true := by decide +kernel
lemma chunk4eRange_ok : checkRangeAuto chunk4Known 1682151 250 chunk4eCerts = true := by decide +kernel
lemma chunk4fRange_ok : checkRangeAuto chunk4Known 1682401 250 chunk4fCerts = true := by decide +kernel

lemma reduced_chunk4a : ReducedDivisorRange 1681151 1681400 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk4Known chunk4_known_prime 250 1681151 chunk4aCerts chunk4aRange_ok
    r hlo (by omega)

lemma reduced_chunk4b : ReducedDivisorRange 1681401 1681650 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk4Known chunk4_known_prime 250 1681401 chunk4bCerts chunk4bRange_ok
    r hlo (by omega)

lemma reduced_chunk4c : ReducedDivisorRange 1681651 1681900 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk4Known chunk4_known_prime 250 1681651 chunk4cCerts chunk4cRange_ok
    r hlo (by omega)

lemma reduced_chunk4d : ReducedDivisorRange 1681901 1682150 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk4Known chunk4_known_prime 250 1681901 chunk4dCerts chunk4dRange_ok
    r hlo (by omega)

lemma reduced_chunk4e : ReducedDivisorRange 1682151 1682400 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk4Known chunk4_known_prime 250 1682151 chunk4eCerts chunk4eRange_ok
    r hlo (by omega)

lemma reduced_chunk4f : ReducedDivisorRange 1682401 1682650 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk4Known chunk4_known_prime 250 1682401 chunk4fCerts chunk4fRange_ok
    r hlo (by omega)

lemma reduced_of_tail_v5 (hTail : ReducedDivisorRange 1682651 5038846) :
    ReducedDivisorProblem :=
  reduced_of_tail_v4
    (reduced_of_split reduced_chunk4a
      (reduced_of_split reduced_chunk4b
        (reduced_of_split reduced_chunk4c
          (reduced_of_split reduced_chunk4d
            (reduced_of_split reduced_chunk4e
              (reduced_of_split reduced_chunk4f hTail))))))

end P411Helper

theorem goal_conditional (hTail : P411Helper.ReducedDivisorRange 1682651 5038846) : (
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
    exact P411Helper.goal_of_reduced (P411Helper.reduced_of_tail_v5 hTail)

#print axioms P411Helper.reduced_chunk4a
#print axioms P411Helper.reduced_chunk4b
#print axioms P411Helper.reduced_chunk4c
#print axioms P411Helper.reduced_chunk4d
#print axioms P411Helper.reduced_chunk4e
#print axioms P411Helper.reduced_chunk4f
#print axioms goal_conditional
end ProofMesh.Node_p411_seven_37_1297_divisor_certificate
end
