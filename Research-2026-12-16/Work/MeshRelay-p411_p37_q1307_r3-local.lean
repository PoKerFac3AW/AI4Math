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
Node ID: p411_p37_q1307_r3
Imports: Mathlib only (standard axioms: propext, Classical.choice, Quot.sound; NO native_decide, NO sorry)

Proof summary:
- Fixes `p = 37`, eliminates composite `q` (if `q` is given as an interval) leaving `q = 1307`.
- Derives `r ∈ [170558, 178817]`, factors out `2` from `D, u, K/u` and `4` from `K` with
  `A2 = 1692576`, `B2 = 1692565`, `t = 11 * r - 1692576`, `K' = 1692576 * 1692565 * r * (r - 1) + t`.
- Proves the entire range `[170558, 178817]` (8260 integers, 413 surviving primes,
  197 surviving composites, 0 divisor witnesses) in 17 self-contained chunks
  using a shared small-prime bank (`≤ 199`) and per-chunk kernel-verified Pratt primality banks + `checkRangeAuto`.
-/

section
namespace ProofMesh.Node_p411_p37_q1307_r3

namespace P411Helper

lemma mod_ne_one_of_not_dvd_sub_one {d s : ℕ} (hs : 1 ≤ s)
    (hnd : ¬ d ∣ s - 1) : s % d ≠ 1 := by
  intro hmod
  apply hnd
  have hdiv := Nat.div_add_mod s d
  refine ⟨s / d, ?_⟩
  omega

def ReducedDivisorRange (lo hi : ℕ) : Prop :=
  ∀ r : ℕ,
    lo ≤ r → r ≤ hi →
    r.Prime →
    r % 5 ≠ 1 → r % 7 ≠ 1 → r % 37 ≠ 1 → r % 1307 ≠ 1 →
    let t := 11 * r - 1692576
    let K' := 1692576 * 1692565 * r * (r - 1) + t
    ∀ a : ℕ,
      0 < a → a ∣ K' → a * a ≤ K' →
      t * (r + 1) ≤ a + 1692576 * (r - 1) →
      t ∣ a + 1692576 * (r - 1) →
      t ∣ K' / a + 1692576 * (r - 1) →
      let x := (a + 1692576 * (r - 1)) / t
      let y := (K' / a + 1692576 * (r - 1)) / t
      r < x → x < y →
      x.Prime → y.Prime →
      x % 5 ≠ 1 → x % 7 ≠ 1 → x % 37 ≠ 1 → x % 1307 ≠ 1 → x % r ≠ 1 →
      y % 5 ≠ 1 → y % 7 ≠ 1 → y % 37 ≠ 1 → y % 1307 ≠ 1 → y % r ≠ 1 → y % x ≠ 1 →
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
  let t := 11 * r - 1692576
  let K' := 1692576 * 1692565 * r * (r - 1) + t
  if (a == 0) || decide (K' < a * a) then true
  else if decide (a + 1692576 * (r - 1) < t * (r + 1)) then true
  else if ((a + 1692576 * (r - 1)) % t != 0) then true
  else if ((K' / a + 1692576 * (r - 1)) % t != 0) then true
  else
    let x := (a + 1692576 * (r - 1)) / t
    let y := (K' / a + 1692576 * (r - 1)) / t
    if decide (x ≤ r) || decide (y ≤ x) then true
    else if (x % 5 == 1) || (x % 7 == 1) || (x % 37 == 1) || (x % 1307 == 1) || (x % r == 1) then true
    else if (y % 5 == 1) || (y % 7 == 1) || (y % 37 == 1) || (y % 1307 == 1) || (y % r == 1) || (y % x == 1) then true
    else
      wits.any (fun aw =>
        (aw.1 == a) && decide (1 < aw.2) &&
          ((decide (aw.2 < x) && (x % aw.2 == 0)) || (decide (aw.2 < y) && (y % aw.2 == 0))))

lemma checkDivisorLeaf_sound {r a : ℕ} {wits : List (ℕ × ℕ)}
    (hchk : checkDivisorLeaf r a wits = true) :
    let t := 11 * r - 1692576
    let K' := 1692576 * 1692565 * r * (r - 1) + t
    0 < a → a * a ≤ K' →
    t * (r + 1) ≤ a + 1692576 * (r - 1) →
    t ∣ a + 1692576 * (r - 1) →
    t ∣ K' / a + 1692576 * (r - 1) →
    let x := (a + 1692576 * (r - 1)) / t
    let y := (K' / a + 1692576 * (r - 1)) / t
    r < x → x < y →
    x.Prime → y.Prime →
    x % 5 ≠ 1 → x % 7 ≠ 1 → x % 37 ≠ 1 → x % 1307 ≠ 1 → x % r ≠ 1 →
    y % 5 ≠ 1 → y % 7 ≠ 1 → y % 37 ≠ 1 → y % 1307 ≠ 1 → y % r ≠ 1 → y % x ≠ 1 →
    False := by
  intro t K' ha_pos ha_sq ha_min ht_a ht_b x y hrx hxy hxP hyP
    hx5 hx7 hx37 hxQ hxr hy5 hy7 hy37 hyQ hyr hyx
  unfold checkDivisorLeaf at hchk
  dsimp only at hchk
  have h1 : ((a == 0) || decide (K' < a * a)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  have h2 : decide (a + 1692576 * (r - 1) < t * (r + 1)) = false := by
    simp only [decide_eq_false_iff_not]; omega
  have h3 : ((a + 1692576 * (r - 1)) % t != 0) = false := by
    simp only [bne_eq_false_iff_eq]
    exact Nat.mod_eq_zero_of_dvd ht_a
  have h4 : ((K' / a + 1692576 * (r - 1)) % t != 0) = false := by
    simp only [bne_eq_false_iff_eq]
    exact Nat.mod_eq_zero_of_dvd ht_b
  have h5 : (decide (x ≤ r) || decide (y ≤ x)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  have h6 : ((x % 5 == 1) || (x % 7 == 1) || (x % 37 == 1) || (x % 1307 == 1) || (x % r == 1)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨hx5, hx7⟩, hx37⟩, hxQ⟩, hxr⟩
  have h7 : ((y % 5 == 1) || (y % 7 == 1) || (y % 37 == 1) || (y % 1307 == 1) || (y % r == 1) || (y % x == 1)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨hy5, hy7⟩, hy37⟩, hyQ⟩, hyr⟩, hyx⟩
  change (if ((a == 0) || decide (K' < a * a)) = true then true
    else if decide (a + 1692576 * (r - 1) < t * (r + 1)) = true then true
    else if ((a + 1692576 * (r - 1)) % t != 0) = true then true
    else if ((K' / a + 1692576 * (r - 1)) % t != 0) = true then true
    else if (decide (x ≤ r) || decide (y ≤ x)) = true then true
    else if ((x % 5 == 1) || (x % 7 == 1) || (x % 37 == 1) || (x % 1307 == 1) || (x % r == 1)) = true then true
    else if ((y % 5 == 1) || (y % 7 == 1) || (y % 37 == 1) || (y % 1307 == 1) || (y % r == 1) || (y % x == 1)) = true then true
    else wits.any (fun aw =>
      (aw.1 == a) && decide (1 < aw.2) &&
        ((decide (aw.2 < x) && (x % aw.2 == 0)) || (decide (aw.2 < y) && (y % aw.2 == 0))))) = true at hchk
  rw [h1, h2, h3, h4, h5, h6, h7] at hchk
  simp only [Bool.false_eq_true, ite_false] at hchk
  obtain ⟨⟨_, d⟩, _, hcond⟩ := List.any_eq_true.mp hchk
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
    (r % 5 == 1) || (r % 7 == 1) || (r % 37 == 1) || (r % 1307 == 1)
  | RCert.comp d =>
    decide (1 < d) && decide (d < r) && (r % d == 0)
  | RCert.primeFac facs wits =>
    let t := 11 * r - 1692576
    let K' := 1692576 * 1692565 * r * (r - 1) + t
    (prodPow facs == K') &&
    facs.all (fun qe => known.any (fun x => x == qe.1)) &&
    checkDivisorsAux r K' wits facs 1

lemma checkOne_sound (known : List ℕ) (hknown : ∀ q ∈ known, q.Prime)
    (r : ℕ) (c : RCert) (hchk : checkOne known r c = true) :
    r.Prime →
    r % 5 ≠ 1 → r % 7 ≠ 1 → r % 37 ≠ 1 → r % 1307 ≠ 1 →
    let t := 11 * r - 1692576
    let K' := 1692576 * 1692565 * r * (r - 1) + t
    ∀ a : ℕ,
      0 < a → a ∣ K' → a * a ≤ K' →
      t * (r + 1) ≤ a + 1692576 * (r - 1) →
      t ∣ a + 1692576 * (r - 1) →
      t ∣ K' / a + 1692576 * (r - 1) →
      let x := (a + 1692576 * (r - 1)) / t
      let y := (K' / a + 1692576 * (r - 1)) / t
      r < x → x < y →
      x.Prime → y.Prime →
      x % 5 ≠ 1 → x % 7 ≠ 1 → x % 37 ≠ 1 → x % 1307 ≠ 1 → x % r ≠ 1 →
      y % 5 ≠ 1 → y % 7 ≠ 1 → y % 37 ≠ 1 → y % 1307 ≠ 1 → y % r ≠ 1 → y % x ≠ 1 →
      False := by
  intro hrP hr5 hr7 hr37 hrQ t K' a ha_pos ha_dvd ha_sq ha_min ht_a ht_b
    x y hrx hxy hxP hyP hx5 hx7 hx37 hxQ hxr hy5 hy7 hy37 hyQ hyr hyx
  cases c with
  | modBad =>
    simp only [checkOne, Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with ((h | h) | h) | h
    · exact hr5 h
    · exact hr7 h
    · exact hr37 h
    · exact hrQ h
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
      hx5 hx7 hx37 hxQ hxr hy5 hy7 hy37 hyQ hyr hyx

def smallSievePrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def autoExclude (r : ℕ) : Bool :=
  (r % 5 == 1) || (r % 7 == 1) || (r % 37 == 1) || (r % 1307 == 1) ||
  smallSievePrimes.any (fun d => decide (1 < d) && decide (d < r) && (r % d == 0))

lemma autoExclude_sound (r : ℕ) (h : autoExclude r = true)
    (hrP : r.Prime)
    (hr5 : r % 5 ≠ 1) (hr7 : r % 7 ≠ 1) (hr37 : r % 37 ≠ 1) (hrQ : r % 1307 ≠ 1) :
    False := by
  unfold autoExclude at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h5 | h7) | h37) | hQ) | hd
  · exact hr5 h5
  · exact hr7 h7
  · exact hr37 h37
  · exact hrQ hQ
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
        r % 5 ≠ 1 → r % 7 ≠ 1 → r % 37 ≠ 1 → r % 1307 ≠ 1 →
        let t := 11 * r - 1692576
        let K' := 1692576 * 1692565 * r * (r - 1) + t
        ∀ a : ℕ,
          0 < a → a ∣ K' → a * a ≤ K' →
          t * (r + 1) ≤ a + 1692576 * (r - 1) →
          t ∣ a + 1692576 * (r - 1) →
          t ∣ K' / a + 1692576 * (r - 1) →
          let x := (a + 1692576 * (r - 1)) / t
          let y := (K' / a + 1692576 * (r - 1)) / t
          r < x → x < y →
          x.Prime → y.Prime →
          x % 5 ≠ 1 → x % 7 ≠ 1 → x % 37 ≠ 1 → x % 1307 ≠ 1 → x % r ≠ 1 →
          y % 5 ≠ 1 → y % 7 ≠ 1 → y % 37 ≠ 1 → y % 1307 ≠ 1 → y % r ≠ 1 → y % x ≠ 1 →
          False := by
  intro n
  induction n with
  | zero =>
    intro lo _ _ r hlo hlt
    omega
  | succ n ih =>
    intro lo certs hchk r hlo hlt hrP hr5 hr7 hr37 hrQ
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
          exact checkOne_sound known hknown r c hc hrP hr5 hr7 hr37 hrQ
        · exact ih (lo + 1) rest hrest r (by omega) (by omega) hrP hr5 hr7 hr37 hrQ
    · rw [hauto] at hchk
      dsimp only at hchk
      by_cases hEq : r = lo
      · subst hEq
        exact False.elim (autoExclude_sound r hauto hrP hr5 hr7 hr37 hrQ)
      · exact ih (lo + 1) certs hchk r (by omega) (by omega) hrP hr5 hr7 hr37 hrQ

/-! ### Shared Small Prime Bank (all primes ≤ 199) -/

def smallBaseBank : List PrimeStep :=
[
  PrimeStep.small 2,
  PrimeStep.small 3,
  PrimeStep.small 5,
  PrimeStep.small 7,
  PrimeStep.small 11,
  PrimeStep.small 13,
  PrimeStep.small 17,
  PrimeStep.small 19,
  PrimeStep.small 23,
  PrimeStep.small 29,
  PrimeStep.small 31,
  PrimeStep.small 37,
  PrimeStep.small 41,
  PrimeStep.small 43,
  PrimeStep.small 47,
  PrimeStep.small 53,
  PrimeStep.small 59,
  PrimeStep.small 61,
  PrimeStep.small 67,
  PrimeStep.small 71,
  PrimeStep.small 73,
  PrimeStep.small 79,
  PrimeStep.small 83,
  PrimeStep.small 89,
  PrimeStep.small 97,
  PrimeStep.small 101,
  PrimeStep.small 103,
  PrimeStep.small 107,
  PrimeStep.small 109,
  PrimeStep.small 113,
  PrimeStep.small 127,
  PrimeStep.small 131,
  PrimeStep.small 137,
  PrimeStep.small 139,
  PrimeStep.small 149,
  PrimeStep.small 151,
  PrimeStep.small 157,
  PrimeStep.small 163,
  PrimeStep.small 167,
  PrimeStep.small 173,
  PrimeStep.small 179,
  PrimeStep.small 181,
  PrimeStep.small 191,
  PrimeStep.small 193,
  PrimeStep.small 197,
  PrimeStep.small 199
]

lemma smallBaseBank_ok : checkBank smallBaseBank [] = true := by decide +kernel

def smallBaseKnown : List ℕ := bankPrimes smallBaseBank []

lemma smallBaseKnown_prime : ∀ q ∈ smallBaseKnown, q.Prime :=
  checkBank_sound smallBaseBank [] (fun _ h => by simp at h) smallBaseBank_ok

/-! ### Chunk 1: `r ∈ [170558, 171057]` (500 ints, 37 sparse certs, 185 Pratt steps) -/
def chunk1Bank : List PrimeStep :=
[
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.lucas 263 5 [(2, 1), (131, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 383 5 [(2, 1), (191, 1)],
  PrimeStep.lucas 971 6 [(2, 1), (5, 1), (97, 1)],
  PrimeStep.lucas 491 2 [(2, 1), (5, 1), (7, 2)],
  PrimeStep.lucas 983 5 [(2, 1), (491, 1)],
  PrimeStep.lucas 1013 3 [(2, 2), (11, 1), (23, 1)],
  PrimeStep.lucas 2027 2 [(2, 1), (1013, 1)],
  PrimeStep.lucas 449 3 [(2, 6), (7, 1)],
  PrimeStep.lucas 3593 3 [(2, 3), (449, 1)],
  PrimeStep.lucas 463 3 [(2, 1), (3, 1), (7, 1), (11, 1)],
  PrimeStep.lucas 5557 2 [(2, 2), (3, 1), (463, 1)],
  PrimeStep.lucas 5657 3 [(2, 3), (7, 1), (101, 1)],
  PrimeStep.lucas 6709 2 [(2, 2), (3, 1), (13, 1), (43, 1)],
  PrimeStep.lucas 6791 7 [(2, 1), (5, 1), (7, 1), (97, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 479 13 [(2, 1), (239, 1)],
  PrimeStep.lucas 11497 7 [(2, 3), (3, 1), (479, 1)],
  PrimeStep.lucas 5849 3 [(2, 3), (17, 1), (43, 1)],
  PrimeStep.lucas 11699 2 [(2, 1), (5849, 1)],
  PrimeStep.lucas 541 2 [(2, 2), (3, 3), (5, 1)],
  PrimeStep.lucas 19477 6 [(2, 2), (3, 2), (541, 1)],
  PrimeStep.lucas 23623 6 [(2, 1), (3, 1), (31, 1), (127, 1)],
  PrimeStep.lucas 17959 6 [(2, 1), (3, 1), (41, 1), (73, 1)],
  PrimeStep.lucas 71837 2 [(2, 2), (17959, 1)],
  PrimeStep.lucas 83023 3 [(2, 1), (3, 1), (101, 1), (137, 1)],
  PrimeStep.lucas 189223 10 [(2, 1), (3, 1), (11, 1), (47, 1), (61, 1)],
  PrimeStep.lucas 883 2 [(2, 1), (3, 2), (7, 2)],
  PrimeStep.lucas 247241 3 [(2, 3), (5, 1), (7, 1), (883, 1)],
  PrimeStep.lucas 1601 3 [(2, 6), (5, 2)],
  PrimeStep.lucas 368231 17 [(2, 1), (5, 1), (23, 1), (1601, 1)],
  PrimeStep.lucas 1259 2 [(2, 1), (17, 1), (37, 1)],
  PrimeStep.lucas 78059 2 [(2, 1), (31, 1), (1259, 1)],
  PrimeStep.lucas 1092827 2 [(2, 1), (7, 1), (78059, 1)],
  PrimeStep.lucas 1033 5 [(2, 3), (3, 1), (43, 1)],
  PrimeStep.lucas 6199 3 [(2, 1), (3, 1), (1033, 1)],
  PrimeStep.lucas 61991 13 [(2, 1), (5, 1), (6199, 1)],
  PrimeStep.lucas 1115839 6 [(2, 1), (3, 2), (61991, 1)],
  PrimeStep.lucas 1406837 2 [(2, 2), (19, 1), (107, 1), (173, 1)],
  PrimeStep.lucas 229 6 [(2, 2), (3, 1), (19, 1)],
  PrimeStep.lucas 6871 3 [(2, 1), (3, 1), (5, 1), (229, 1)],
  PrimeStep.lucas 1855171 3 [(2, 1), (3, 3), (5, 1), (6871, 1)],
  PrimeStep.lucas 827 2 [(2, 1), (7, 1), (59, 1)],
  PrimeStep.lucas 6516761 3 [(2, 3), (5, 1), (197, 1), (827, 1)],
  PrimeStep.lucas 227 2 [(2, 1), (113, 1)],
  PrimeStep.lucas 8838019 2 [(2, 1), (3, 3), (7, 1), (103, 1), (227, 1)],
  PrimeStep.lucas 68993 3 [(2, 7), (7, 2), (11, 1)],
  PrimeStep.lucas 9659021 2 [(2, 2), (5, 1), (7, 1), (68993, 1)],
  PrimeStep.lucas 373 2 [(2, 2), (3, 1), (31, 1)],
  PrimeStep.lucas 2239 3 [(2, 1), (3, 1), (373, 1)],
  PrimeStep.lucas 10809893 3 [(2, 2), (17, 1), (71, 1), (2239, 1)],
  PrimeStep.lucas 3889 11 [(2, 4), (3, 5)],
  PrimeStep.lucas 108893 3 [(2, 2), (7, 1), (3889, 1)],
  PrimeStep.lucas 11978231 11 [(2, 1), (5, 1), (11, 1), (108893, 1)],
  PrimeStep.lucas 1871 14 [(2, 1), (5, 1), (11, 1), (17, 1)],
  PrimeStep.lucas 33679 3 [(2, 1), (3, 2), (1871, 1)],
  PrimeStep.lucas 15290267 2 [(2, 1), (227, 1), (33679, 1)],
  PrimeStep.lucas 643 11 [(2, 1), (3, 1), (107, 1)],
  PrimeStep.lucas 3401471 23 [(2, 1), (5, 1), (23, 2), (643, 1)],
  PrimeStep.lucas 20408827 3 [(2, 1), (3, 1), (3401471, 1)],
  PrimeStep.lucas 2333 2 [(2, 2), (11, 1), (53, 1)],
  PrimeStep.lucas 13999 3 [(2, 1), (3, 1), (2333, 1)],
  PrimeStep.lucas 20410543 3 [(2, 1), (3, 6), (13999, 1)],
  PrimeStep.lucas 45037801 11 [(2, 3), (3, 2), (5, 2), (131, 1), (191, 1)],
  PrimeStep.lucas 647 5 [(2, 1), (17, 1), (19, 1)],
  PrimeStep.lucas 16823 5 [(2, 1), (13, 1), (647, 1)],
  PrimeStep.lucas 457148203 2 [(2, 1), (3, 1), (7, 1), (647, 1), (16823, 1)],
  PrimeStep.lucas 937 5 [(2, 3), (3, 2), (13, 1)],
  PrimeStep.lucas 627027283 2 [(2, 1), (3, 2), (7, 1), (47, 1), (113, 1), (937, 1)],
  PrimeStep.lucas 809 3 [(2, 3), (101, 1)],
  PrimeStep.lucas 311 17 [(2, 1), (5, 1), (31, 1)],
  PrimeStep.lucas 6221 3 [(2, 2), (5, 1), (311, 1)],
  PrimeStep.lucas 1811804041 13 [(2, 3), (3, 2), (5, 1), (809, 1), (6221, 1)],
  PrimeStep.lucas 40419679 11 [(2, 1), (3, 1), (13, 1), (29, 1), (107, 1), (167, 1)],
  PrimeStep.lucas 2182662667 3 [(2, 1), (3, 3), (40419679, 1)],
  PrimeStep.lucas 1753 7 [(2, 3), (3, 1), (73, 1)],
  PrimeStep.lucas 220879 7 [(2, 1), (3, 2), (7, 1), (1753, 1)],
  PrimeStep.lucas 6184613 3 [(2, 2), (7, 1), (220879, 1)],
  PrimeStep.lucas 2968614241 11 [(2, 5), (3, 1), (5, 1), (6184613, 1)],
  PrimeStep.lucas 617 3 [(2, 3), (7, 1), (11, 1)],
  PrimeStep.lucas 3584771 2 [(2, 1), (5, 1), (7, 1), (83, 1), (617, 1)],
  PrimeStep.lucas 4179842987 2 [(2, 1), (11, 1), (53, 1), (3584771, 1)],
  PrimeStep.lucas 577 5 [(2, 6), (3, 2)],
  PrimeStep.lucas 19441 13 [(2, 4), (3, 5), (5, 1)],
  PrimeStep.lucas 7044562997 2 [(2, 2), (157, 1), (577, 1), (19441, 1)],
  PrimeStep.lucas 19099001 3 [(2, 3), (5, 3), (71, 1), (269, 1)],
  PrimeStep.lucas 4163582219 2 [(2, 1), (109, 1), (19099001, 1)],
  PrimeStep.lucas 74944479943 3 [(2, 1), (3, 2), (4163582219, 1)],
  PrimeStep.lucas 3037 2 [(2, 2), (3, 1), (11, 1), (23, 1)],
  PrimeStep.lucas 1723 3 [(2, 1), (3, 1), (7, 1), (41, 1)],
  PrimeStep.lucas 17231 13 [(2, 1), (5, 1), (1723, 1)],
  PrimeStep.lucas 210682782223 5 [(2, 1), (3, 1), (11, 1), (61, 1), (3037, 1), (17231, 1)],
  PrimeStep.lucas 23873 3 [(2, 6), (373, 1)],
  PrimeStep.lucas 32849249 6 [(2, 5), (43, 1), (23873, 1)],
  PrimeStep.lucas 277510455553 10 [(2, 8), (3, 1), (11, 1), (32849249, 1)],
  PrimeStep.lucas 773 2 [(2, 2), (193, 1)],
  PrimeStep.lucas 296833 5 [(2, 7), (3, 1), (773, 1)],
  PrimeStep.lucas 93799229 2 [(2, 2), (79, 1), (296833, 1)],
  PrimeStep.lucas 4502362993 5 [(2, 4), (3, 1), (93799229, 1)],
  PrimeStep.lucas 288151231553 3 [(2, 6), (4502362993, 1)],
  PrimeStep.lucas 2437 2 [(2, 2), (3, 1), (7, 1), (29, 1)],
  PrimeStep.lucas 65813623 3 [(2, 1), (3, 1), (7, 1), (643, 1), (2437, 1)],
  PrimeStep.lucas 378691586743 14 [(2, 1), (3, 1), (7, 1), (137, 1), (65813623, 1)],
  PrimeStep.lucas 1531 2 [(2, 1), (3, 2), (5, 1), (17, 1)],
  PrimeStep.lucas 147709 2 [(2, 2), (3, 2), (11, 1), (373, 1)],
  PrimeStep.lucas 2713709749 2 [(2, 2), (3, 1), (1531, 1), (147709, 1)],
  PrimeStep.lucas 515604852311 19 [(2, 1), (5, 1), (19, 1), (2713709749, 1)],
  PrimeStep.lucas 6481 7 [(2, 4), (3, 4), (5, 1)],
  PrimeStep.lucas 10957 5 [(2, 2), (3, 1), (11, 1), (83, 1)],
  PrimeStep.lucas 3814497619973 2 [(2, 2), (13, 1), (1033, 1), (6481, 1), (10957, 1)],
  PrimeStep.lucas 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)],
  PrimeStep.lucas 1598801 3 [(2, 4), (5, 2), (7, 1), (571, 1)],
  PrimeStep.lucas 156682499 2 [(2, 1), (7, 2), (1598801, 1)],
  PrimeStep.lucas 3760379977 5 [(2, 3), (3, 1), (156682499, 1)],
  PrimeStep.lucas 8934662825353 5 [(2, 3), (3, 3), (11, 1), (3760379977, 1)],
  PrimeStep.lucas 43261 2 [(2, 2), (3, 1), (5, 1), (7, 1), (103, 1)],
  PrimeStep.lucas 107641 11 [(2, 3), (3, 2), (5, 1), (13, 1), (23, 1)],
  PrimeStep.lucas 16484566845541 6 [(2, 2), (3, 1), (5, 1), (59, 1), (43261, 1), (107641, 1)],
  PrimeStep.lucas 1889 3 [(2, 5), (59, 1)],
  PrimeStep.lucas 3779 2 [(2, 1), (1889, 1)],
  PrimeStep.lucas 7559 13 [(2, 1), (3779, 1)],
  PrimeStep.lucas 9206863 3 [(2, 1), (3, 1), (7, 1), (29, 1), (7559, 1)],
  PrimeStep.lucas 11195545409 3 [(2, 6), (19, 1), (9206863, 1)],
  PrimeStep.lucas 18965253922847 5 [(2, 1), (7, 1), (11, 2), (11195545409, 1)],
  PrimeStep.lucas 433 5 [(2, 4), (3, 3)],
  PrimeStep.lucas 1733 2 [(2, 2), (433, 1)],
  PrimeStep.lucas 41593 5 [(2, 3), (3, 1), (1733, 1)],
  PrimeStep.lucas 499117 13 [(2, 2), (3, 1), (41593, 1)],
  PrimeStep.lucas 307 5 [(2, 1), (3, 2), (17, 1)],
  PrimeStep.lucas 603679889 3 [(2, 4), (7, 1), (97, 1), (181, 1), (307, 1)],
  PrimeStep.lucas 15065344757900651 6 [(2, 1), (5, 2), (499117, 1), (603679889, 1)],
  PrimeStep.lucas 6469 2 [(2, 2), (3, 1), (7, 2), (11, 1)],
  PrimeStep.lucas 881 3 [(2, 4), (5, 1), (11, 1)],
  PrimeStep.lucas 70481 3 [(2, 4), (5, 1), (881, 1)],
  PrimeStep.lucas 37219606481 6 [(2, 4), (5, 1), (7, 1), (23, 1), (41, 1), (70481, 1)],
  PrimeStep.lucas 30819025193675393 3 [(2, 7), (6469, 1), (37219606481, 1)],
  PrimeStep.lucas 3067513 5 [(2, 3), (3, 1), (7, 1), (19, 1), (31, 2)],
  PrimeStep.lucas 10369 13 [(2, 7), (3, 4)],
  PrimeStep.lucas 1783469 2 [(2, 2), (43, 1), (10369, 1)],
  PrimeStep.lucas 3566939 2 [(2, 1), (1783469, 1)],
  PrimeStep.lucas 7133879 7 [(2, 1), (3566939, 1)],
  PrimeStep.lucas 50725411916044787 2 [(2, 1), (19, 1), (61, 1), (3067513, 1), (7133879, 1)],
  PrimeStep.lucas 557 2 [(2, 2), (139, 1)],
  PrimeStep.lucas 1493 2 [(2, 2), (373, 1)],
  PrimeStep.lucas 11527 5 [(2, 1), (3, 1), (17, 1), (113, 1)],
  PrimeStep.lucas 3388939 2 [(2, 1), (3, 1), (7, 2), (11527, 1)],
  PrimeStep.lucas 196558463 5 [(2, 1), (29, 1), (3388939, 1)],
  PrimeStep.lucas 1179350779 2 [(2, 1), (3, 1), (196558463, 1)],
  PrimeStep.lucas 76498444399039963 2 [(2, 1), (3, 1), (13, 1), (557, 1), (1493, 1), (1179350779, 1)],
  PrimeStep.lucas 5743 10 [(2, 1), (3, 2), (11, 1), (29, 1)],
  PrimeStep.lucas 65424257 3 [(2, 7), (89, 1), (5743, 1)],
  PrimeStep.lucas 21491 2 [(2, 1), (5, 1), (7, 1), (307, 1)],
  PrimeStep.lucas 1123 2 [(2, 1), (3, 1), (11, 1), (17, 1)],
  PrimeStep.lucas 141499 13 [(2, 1), (3, 2), (7, 1), (1123, 1)],
  PrimeStep.lucas 54737190163 2 [(2, 1), (3, 2), (21491, 1), (141499, 1)],
  PrimeStep.lucas 7162279993363967783 5 [(2, 1), (65424257, 1), (54737190163, 1)],
  PrimeStep.lucas 641 3 [(2, 7), (5, 1)],
  PrimeStep.lucas 1283 2 [(2, 1), (641, 1)],
  PrimeStep.lucas 359 7 [(2, 1), (179, 1)],
  PrimeStep.lucas 110573 3 [(2, 2), (7, 1), (11, 1), (359, 1)],
  PrimeStep.lucas 432391 6 [(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (71, 1)],
  PrimeStep.lucas 857 3 [(2, 3), (107, 1)],
  PrimeStep.lucas 22283 2 [(2, 1), (13, 1), (857, 1)],
  PrimeStep.lucas 2807659 3 [(2, 1), (3, 2), (7, 1), (22283, 1)],
  PrimeStep.lucas 26708142618719 7 [(2, 1), (11, 1), (432391, 1), (2807659, 1)],
  PrimeStep.lucas 7577909798398494622643 2 [(2, 1), (1283, 1), (110573, 1), (26708142618719, 1)],
  PrimeStep.lucas 2153 3 [(2, 3), (269, 1)],
  PrimeStep.lucas 8317 6 [(2, 2), (3, 3), (7, 1), (11, 1)],
  PrimeStep.lucas 232877 2 [(2, 2), (7, 1), (8317, 1)],
  PrimeStep.lucas 499 7 [(2, 1), (3, 1), (83, 1)],
  PrimeStep.lucas 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 21881 3 [(2, 3), (5, 1), (547, 1)],
  PrimeStep.lucas 11551898903 5 [(2, 1), (23, 2), (499, 1), (21881, 1)],
  PrimeStep.lucas 83403926934846529579201 17 [(2, 6), (3, 2), (5, 2), (2153, 1), (232877, 1), (11551898903, 1)],
  PrimeStep.lucas 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 31379 2 [(2, 1), (29, 1), (541, 1)],
  PrimeStep.lucas 26421119 7 [(2, 1), (421, 1), (31379, 1)],
  PrimeStep.lucas 634106857 7 [(2, 3), (3, 1), (26421119, 1)],
  PrimeStep.lucas 2536427429 2 [(2, 2), (634106857, 1)],
  PrimeStep.lucas 15377 3 [(2, 4), (31, 2)],
  PrimeStep.lucas 2521829 2 [(2, 2), (41, 1), (15377, 1)],
  PrimeStep.lucas 741417727 6 [(2, 1), (3, 1), (7, 2), (2521829, 1)],
  PrimeStep.lucas 57830582707 2 [(2, 1), (3, 1), (13, 1), (741417727, 1)],
  PrimeStep.lucas 83609353441460086072711 3 [(2, 1), (3, 1), (5, 1), (19, 1), (2536427429, 1), (57830582707, 1)]
]
lemma chunk1Bank_ok : checkBank chunk1Bank smallBaseKnown = true := by decide +kernel
def chunk1Known : List ℕ := bankPrimes chunk1Bank smallBaseKnown
lemma chunk1Known_prime : ∀ q ∈ chunk1Known, q.Prime :=
  checkBank_sound chunk1Bank smallBaseKnown smallBaseKnown_prime chunk1Bank_ok
def chunk1Certs : List (ℕ × RCert) :=
[
  (170567, RCert.comp 281),
  (170579, RCert.primeFac [(11, 1), (7577909798398494622643, 1)] []),
  (170587, RCert.comp 179),
  (170603, RCert.primeFac [(383, 1), (3593, 1), (20410543, 1), (2968614241, 1)] []),
  (170609, RCert.primeFac [(11, 1), (1855171, 1), (6516761, 1), (627027283, 1)] []),
  (170627, RCert.primeFac [(83403926934846529579201, 1)] []),
  (170659, RCert.comp 157),
  (170669, RCert.primeFac [(263, 1), (11497, 1), (368231, 1), (74944479943, 1)] []),
  (170693, RCert.comp 131),
  (170699, RCert.comp 211),
  (170707, RCert.primeFac [(101, 1), (2182662667, 1), (378691586743, 1)] []),
  (170743, RCert.comp 113),
  (170749, RCert.primeFac [(41, 1), (269, 1), (1811804041, 1), (4179842987, 1)] []),
  (170767, RCert.primeFac [(23, 1), (7044562997, 1), (515604852311, 1)] []),
  (170777, RCert.primeFac [(11, 1), (23623, 1), (1115839, 1), (288151231553, 1)] []),
  (170789, RCert.comp 233),
  (170803, RCert.comp 109),
  (170809, RCert.primeFac [(2027, 1), (10809893, 1), (3814497619973, 1)] []),
  (170813, RCert.primeFac [(23, 1), (383, 1), (45037801, 1), (210682782223, 1)] []),
  (170827, RCert.primeFac [(1092827, 1), (76498444399039963, 1)] []),
  (170837, RCert.primeFac [(83609353441460086072711, 1)] []),
  (170869, RCert.comp 241),
  (170873, RCert.primeFac [(11, 1), (19477, 1), (1406837, 1), (277510455553, 1)] []),
  (170879, RCert.comp 107),
  (170887, RCert.primeFac [(11, 1), (5557, 1), (83023, 1), (16484566845541, 1)] []),
  (170909, RCert.comp 277),
  (170953, RCert.primeFac [(11, 1), (223, 1), (189223, 1), (8838019, 1), (20408827, 1)] []),
  (170957, RCert.primeFac [(11978231, 1), (15290267, 1), (457148203, 1)] []),
  (170987, RCert.comp 163),
  (170993, RCert.comp 101),
  (170999, RCert.comp 307),
  (171007, RCert.primeFac [(983, 1), (5657, 1), (15065344757900651, 1)] []),
  (171023, RCert.primeFac [(11699, 1), (7162279993363967783, 1)] []),
  (171029, RCert.primeFac [(971, 1), (9659021, 1), (8934662825353, 1)] []),
  (171043, RCert.primeFac [(23, 1), (71837, 1), (50725411916044787, 1)] []),
  (171047, RCert.primeFac [(97, 1), (6709, 1), (6791, 1), (18965253922847, 1)] []),
  (171049, RCert.primeFac [(11, 1), (247241, 1), (30819025193675393, 1)] [])
]
lemma chunk1Range_ok : checkRangeAuto chunk1Known 170558 500 chunk1Certs = true := by decide +kernel
lemma reduced_chunk1 : ReducedDivisorRange 170558 171057 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk1Known chunk1Known_prime 500 170558 chunk1Certs chunk1Range_ok
    r hlo (by omega)

/-! ### Chunk 2: `r ∈ [171058, 171557]` (500 ints, 37 sparse certs, 160 Pratt steps) -/
def chunk2Bank : List PrimeStep :=
[
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 257 3 [(2, 8)],
  PrimeStep.lucas 373 2 [(2, 2), (3, 1), (31, 1)],
  PrimeStep.lucas 439 15 [(2, 1), (3, 1), (73, 1)],
  PrimeStep.lucas 463 3 [(2, 1), (3, 1), (7, 1), (11, 1)],
  PrimeStep.lucas 293 2 [(2, 2), (73, 1)],
  PrimeStep.lucas 587 2 [(2, 1), (293, 1)],
  PrimeStep.lucas 359 7 [(2, 1), (179, 1)],
  PrimeStep.lucas 719 11 [(2, 1), (359, 1)],
  PrimeStep.lucas 1493 2 [(2, 2), (373, 1)],
  PrimeStep.lucas 2953 13 [(2, 3), (3, 2), (41, 1)],
  PrimeStep.lucas 3391 3 [(2, 1), (3, 1), (5, 1), (113, 1)],
  PrimeStep.lucas 3739 7 [(2, 1), (3, 1), (7, 1), (89, 1)],
  PrimeStep.lucas 4621 2 [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)],
  PrimeStep.lucas 1297 10 [(2, 4), (3, 4)],
  PrimeStep.lucas 5189 2 [(2, 2), (1297, 1)],
  PrimeStep.lucas 227 2 [(2, 1), (113, 1)],
  PrimeStep.lucas 5903 5 [(2, 1), (13, 1), (227, 1)],
  PrimeStep.lucas 7723 3 [(2, 1), (3, 3), (11, 1), (13, 1)],
  PrimeStep.lucas 509 2 [(2, 2), (127, 1)],
  PrimeStep.lucas 10181 2 [(2, 2), (5, 1), (509, 1)],
  PrimeStep.lucas 683 5 [(2, 1), (11, 1), (31, 1)],
  PrimeStep.lucas 1367 5 [(2, 1), (683, 1)],
  PrimeStep.lucas 10937 3 [(2, 3), (1367, 1)],
  PrimeStep.lucas 229 6 [(2, 2), (3, 1), (19, 1)],
  PrimeStep.lucas 20611 2 [(2, 1), (3, 2), (5, 1), (229, 1)],
  PrimeStep.lucas 25609 7 [(2, 3), (3, 1), (11, 1), (97, 1)],
  PrimeStep.lucas 2297 5 [(2, 3), (7, 1), (41, 1)],
  PrimeStep.lucas 32159 7 [(2, 1), (7, 1), (2297, 1)],
  PrimeStep.lucas 1223 5 [(2, 1), (13, 1), (47, 1)],
  PrimeStep.lucas 2447 5 [(2, 1), (1223, 1)],
  PrimeStep.lucas 14683 3 [(2, 1), (3, 1), (2447, 1)],
  PrimeStep.lucas 58733 2 [(2, 2), (14683, 1)],
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.lucas 65563 3 [(2, 1), (3, 1), (7, 2), (223, 1)],
  PrimeStep.lucas 97729 13 [(2, 6), (3, 1), (509, 1)],
  PrimeStep.lucas 123091 2 [(2, 1), (3, 1), (5, 1), (11, 1), (373, 1)],
  PrimeStep.lucas 1931 2 [(2, 1), (5, 1), (193, 1)],
  PrimeStep.lucas 34759 6 [(2, 1), (3, 2), (1931, 1)],
  PrimeStep.lucas 7021319 7 [(2, 1), (101, 1), (34759, 1)],
  PrimeStep.lucas 389 2 [(2, 2), (97, 1)],
  PrimeStep.lucas 12980153 3 [(2, 3), (43, 1), (97, 1), (389, 1)],
  PrimeStep.lucas 811 3 [(2, 1), (3, 4), (5, 1)],
  PrimeStep.lucas 14237917 5 [(2, 2), (3, 1), (7, 1), (11, 1), (19, 1), (811, 1)],
  PrimeStep.lucas 64747 5 [(2, 1), (3, 3), (11, 1), (109, 1)],
  PrimeStep.lucas 20460053 2 [(2, 2), (79, 1), (64747, 1)],
  PrimeStep.lucas 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 42667 7 [(2, 1), (3, 1), (13, 1), (547, 1)],
  PrimeStep.lucas 62123153 3 [(2, 4), (7, 1), (13, 1), (42667, 1)],
  PrimeStep.lucas 21529 11 [(2, 3), (3, 2), (13, 1), (23, 1)],
  PrimeStep.lucas 72940253 3 [(2, 2), (7, 1), (11, 2), (21529, 1)],
  PrimeStep.lucas 140281 26 [(2, 3), (3, 1), (5, 1), (7, 1), (167, 1)],
  PrimeStep.lucas 568979737 5 [(2, 3), (3, 1), (13, 2), (140281, 1)],
  PrimeStep.lucas 313 10 [(2, 3), (3, 1), (13, 1)],
  PrimeStep.lucas 1033 5 [(2, 3), (3, 1), (43, 1)],
  PrimeStep.lucas 651184607 5 [(2, 1), (19, 1), (53, 1), (313, 1), (1033, 1)],
  PrimeStep.lucas 5347 3 [(2, 1), (3, 5), (11, 1)],
  PrimeStep.lucas 9091 3 [(2, 1), (3, 2), (5, 1), (101, 1)],
  PrimeStep.lucas 1361068157 2 [(2, 2), (7, 1), (5347, 1), (9091, 1)],
  PrimeStep.lucas 494539 2 [(2, 1), (3, 1), (11, 1), (59, 1), (127, 1)],
  PrimeStep.lucas 6081840623 10 [(2, 1), (11, 1), (13, 1), (43, 1), (494539, 1)],
  PrimeStep.lucas 15739 2 [(2, 1), (3, 1), (43, 1), (61, 1)],
  PrimeStep.lucas 1716998989 2 [(2, 2), (3, 1), (9091, 1), (15739, 1)],
  PrimeStep.lucas 58377965627 2 [(2, 1), (17, 1), (1716998989, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 479 13 [(2, 1), (239, 1)],
  PrimeStep.lucas 1409 3 [(2, 7), (11, 1)],
  PrimeStep.lucas 1567 3 [(2, 1), (3, 3), (29, 1)],
  PrimeStep.lucas 278195779 3 [(2, 1), (3, 2), (7, 1), (1409, 1), (1567, 1)],
  PrimeStep.lucas 1066046225129 3 [(2, 3), (479, 1), (278195779, 1)],
  PrimeStep.lucas 1811 6 [(2, 1), (5, 1), (181, 1)],
  PrimeStep.lucas 3623 5 [(2, 1), (1811, 1)],
  PrimeStep.lucas 21739 2 [(2, 1), (3, 1), (3623, 1)],
  PrimeStep.lucas 6086921 3 [(2, 3), (5, 1), (7, 1), (21739, 1)],
  PrimeStep.lucas 1437779435569 17 [(2, 4), (3, 1), (7, 1), (19, 1), (37, 1), (6086921, 1)],
  PrimeStep.lucas 739 3 [(2, 1), (3, 2), (41, 1)],
  PrimeStep.lucas 7591 6 [(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)],
  PrimeStep.lucas 1602032119421 3 [(2, 2), (5, 1), (109, 1), (131, 1), (739, 1), (7591, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 16339 2 [(2, 1), (3, 1), (7, 1), (389, 1)],
  PrimeStep.lucas 20341 2 [(2, 2), (3, 2), (5, 1), (113, 1)],
  PrimeStep.lucas 2723289002207 5 [(2, 1), (17, 1), (241, 1), (16339, 1), (20341, 1)],
  PrimeStep.lucas 1423 3 [(2, 1), (3, 2), (79, 1)],
  PrimeStep.lucas 809 3 [(2, 3), (101, 1)],
  PrimeStep.lucas 967 5 [(2, 1), (3, 1), (7, 1), (23, 1)],
  PrimeStep.lucas 28162909 7 [(2, 2), (3, 2), (809, 1), (967, 1)],
  PrimeStep.lucas 3366368838589 2 [(2, 2), (3, 1), (7, 1), (1423, 1), (28162909, 1)],
  PrimeStep.lucas 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 7687 6 [(2, 1), (3, 2), (7, 1), (61, 1)],
  PrimeStep.lucas 17379522434033 3 [(2, 4), (11, 1), (59, 1), (239, 1), (911, 1), (7687, 1)],
  PrimeStep.lucas 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)],
  PrimeStep.lucas 263 5 [(2, 1), (131, 1)],
  PrimeStep.lucas 146011 2 [(2, 1), (3, 1), (5, 1), (31, 1), (157, 1)],
  PrimeStep.lucas 998423219 6 [(2, 1), (13, 1), (263, 1), (146011, 1)],
  PrimeStep.lucas 88200707166461 2 [(2, 2), (5, 1), (7, 1), (631, 1), (998423219, 1)],
  PrimeStep.lucas 12503 5 [(2, 1), (7, 1), (19, 1), (47, 1)],
  PrimeStep.lucas 487 3 [(2, 1), (3, 5)],
  PrimeStep.lucas 6763 2 [(2, 1), (3, 1), (7, 2), (23, 1)],
  PrimeStep.lucas 19761487 3 [(2, 1), (3, 1), (487, 1), (6763, 1)],
  PrimeStep.lucas 166036329957793 10 [(2, 5), (3, 1), (7, 1), (12503, 1), (19761487, 1)],
  PrimeStep.lucas 317 2 [(2, 2), (79, 1)],
  PrimeStep.lucas 18251 2 [(2, 1), (5, 3), (73, 1)],
  PrimeStep.lucas 224143534165549 2 [(2, 2), (3, 1), (17, 1), (23, 2), (317, 1), (359, 1), (18251, 1)],
  PrimeStep.lucas 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 647 5 [(2, 1), (17, 1), (19, 1)],
  PrimeStep.lucas 245374751 13 [(2, 1), (5, 3), (37, 1), (41, 1), (647, 1)],
  PrimeStep.lucas 621288869533 2 [(2, 2), (3, 1), (211, 1), (245374751, 1)],
  PrimeStep.lucas 252243281030399 7 [(2, 1), (7, 1), (29, 1), (621288869533, 1)],
  PrimeStep.lucas 761 6 [(2, 3), (5, 1), (19, 1)],
  PrimeStep.lucas 727 5 [(2, 1), (3, 1), (11, 2)],
  PrimeStep.lucas 4363 2 [(2, 1), (3, 1), (727, 1)],
  PrimeStep.lucas 549739 2 [(2, 1), (3, 2), (7, 1), (4363, 1)],
  PrimeStep.lucas 2226442951 3 [(2, 1), (3, 4), (5, 2), (549739, 1)],
  PrimeStep.lucas 318532740113669 2 [(2, 2), (47, 1), (761, 1), (2226442951, 1)],
  PrimeStep.lucas 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 1327 3 [(2, 1), (3, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 31849 14 [(2, 3), (3, 1), (1327, 1)],
  PrimeStep.lucas 235364111 11 [(2, 1), (5, 1), (739, 1), (31849, 1)],
  PrimeStep.lucas 91792003291 10 [(2, 1), (3, 1), (5, 1), (13, 1), (235364111, 1)],
  PrimeStep.lucas 3400710137924969 3 [(2, 3), (11, 1), (421, 1), (91792003291, 1)],
  PrimeStep.lucas 1619353 5 [(2, 3), (3, 5), (7, 2), (17, 1)],
  PrimeStep.lucas 433 5 [(2, 4), (3, 3)],
  PrimeStep.lucas 10151 7 [(2, 1), (5, 2), (7, 1), (29, 1)],
  PrimeStep.lucas 26372299 2 [(2, 1), (3, 1), (433, 1), (10151, 1)],
  PrimeStep.lucas 77895856180645729 11 [(2, 5), (3, 1), (19, 1), (1619353, 1), (26372299, 1)],
  PrimeStep.lucas 30773 3 [(2, 2), (7, 2), (157, 1)],
  PrimeStep.lucas 17579 2 [(2, 1), (11, 1), (17, 1), (47, 1)],
  PrimeStep.lucas 30798409 7 [(2, 3), (3, 1), (73, 1), (17579, 1)],
  PrimeStep.lucas 605532983910708871 15 [(2, 1), (3, 2), (5, 1), (31, 1), (229, 1), (30773, 1), (30798409, 1)],
  PrimeStep.lucas 353 3 [(2, 5), (11, 1)],
  PrimeStep.lucas 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 4373 2 [(2, 2), (1093, 1)],
  PrimeStep.lucas 271127 10 [(2, 1), (31, 1), (4373, 1)],
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 3187 2 [(2, 1), (3, 3), (59, 1)],
  PrimeStep.lucas 35311961 6 [(2, 3), (5, 1), (277, 1), (3187, 1)],
  PrimeStep.lucas 3251205210231260543 5 [(2, 1), (13, 1), (37, 1), (353, 1), (271127, 1), (35311961, 1)],
  PrimeStep.lucas 5953 7 [(2, 6), (3, 1), (31, 1)],
  PrimeStep.lucas 677 2 [(2, 2), (13, 2)],
  PrimeStep.lucas 32497 7 [(2, 4), (3, 1), (677, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 11731 3 [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)],
  PrimeStep.lucas 145512825569 3 [(2, 5), (11, 1), (131, 1), (269, 1), (11731, 1)],
  PrimeStep.lucas 56300262862693031459 2 [(2, 1), (5953, 1), (32497, 1), (145512825569, 1)],
  PrimeStep.lucas 19031 11 [(2, 1), (5, 1), (11, 1), (173, 1)],
  PrimeStep.lucas 599 7 [(2, 1), (13, 1), (23, 1)],
  PrimeStep.lucas 4793 3 [(2, 3), (599, 1)],
  PrimeStep.lucas 67103 5 [(2, 1), (7, 1), (4793, 1)],
  PrimeStep.lucas 35833003 2 [(2, 1), (3, 1), (89, 1), (67103, 1)],
  PrimeStep.lucas 1363875760187 2 [(2, 1), (19031, 1), (35833003, 1)],
  PrimeStep.lucas 581011073839663 3 [(2, 1), (3, 1), (71, 1), (1363875760187, 1)],
  PrimeStep.lucas 1586078890031942437181 2 [(2, 2), (5, 1), (7, 1), (17, 1), (31, 1), (37, 1), (581011073839663, 1)],
  PrimeStep.lucas 457 13 [(2, 3), (3, 1), (19, 1)],
  PrimeStep.lucas 21937 7 [(2, 4), (3, 1), (457, 1)],
  PrimeStep.lucas 1607 5 [(2, 1), (11, 1), (73, 1)],
  PrimeStep.lucas 281 3 [(2, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 27539 2 [(2, 1), (7, 2), (281, 1)],
  PrimeStep.lucas 55079 13 [(2, 1), (27539, 1)],
  PrimeStep.lucas 3717502027 3 [(2, 1), (3, 1), (7, 1), (1607, 1), (55079, 1)],
  PrimeStep.lucas 84079848562361104471591 3 [(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (17, 1), (67, 1), (211, 1), (21937, 1), (3717502027, 1)]
]
lemma chunk2Bank_ok : checkBank chunk2Bank smallBaseKnown = true := by decide +kernel
def chunk2Known : List ℕ := bankPrimes chunk2Bank smallBaseKnown
lemma chunk2Known_prime : ∀ q ∈ chunk2Known, q.Prime :=
  checkBank_sound chunk2Bank smallBaseKnown smallBaseKnown_prime chunk2Bank_ok
def chunk2Certs : List (ℕ × RCert) :=
[
  (171077, RCert.primeFac [(41, 1), (587, 1), (10937, 1), (318532740113669, 1)] []),
  (171079, RCert.primeFac [(7723, 1), (123091, 1), (88200707166461, 1)] []),
  (171103, RCert.primeFac [(233, 1), (4621, 1), (77895856180645729, 1)] []),
  (171107, RCert.comp 397),
  (171113, RCert.comp 137),
  (171167, RCert.primeFac [(53, 1), (67, 1), (7021319, 1), (3366368838589, 1)] []),
  (171169, RCert.primeFac [(58377965627, 1), (1437779435569, 1)] []),
  (171203, RCert.primeFac [(11, 1), (137, 1), (20460053, 1), (2723289002207, 1)] []),
  (171217, RCert.comp 131),
  (171233, RCert.primeFac [(2953, 1), (32159, 1), (14237917, 1), (62123153, 1)] []),
  (171239, RCert.comp 109),
  (171253, RCert.primeFac [(719, 1), (72940253, 1), (1602032119421, 1)] []),
  (171287, RCert.comp 157),
  (171289, RCert.comp 103),
  (171293, RCert.primeFac [(1493, 1), (56300262862693031459, 1)] []),
  (171299, RCert.primeFac [(53, 1), (1586078890031942437181, 1)] []),
  (171307, RCert.comp 107),
  (171313, RCert.comp 163),
  (171317, RCert.primeFac [(84079848562361104471591, 1)] []),
  (171329, RCert.primeFac [(59, 1), (71, 1), (5903, 1), (3400710137924969, 1)] []),
  (171359, RCert.comp 349),
  (171383, RCert.primeFac [(373, 1), (12980153, 1), (17379522434033, 1)] []),
  (171397, RCert.comp 101),
  (171407, RCert.comp 181),
  (171427, RCert.primeFac [(41, 1), (3391, 1), (605532983910708871, 1)] []),
  (171433, RCert.comp 251),
  (171439, RCert.primeFac [(5189, 1), (97729, 1), (166036329957793, 1)] []),
  (171443, RCert.comp 173),
  (171449, RCert.primeFac [(59, 1), (439, 1), (3251205210231260543, 1)] []),
  (171463, RCert.comp 277),
  (171467, RCert.primeFac [(11, 1), (463, 1), (65563, 1), (252243281030399, 1)] []),
  (171469, RCert.primeFac [(23, 1), (3739, 1), (25609, 1), (58733, 1), (651184607, 1)] []),
  (171497, RCert.comp 317),
  (171499, RCert.comp 149),
  (171517, RCert.primeFac [(10181, 1), (1361068157, 1), (6081840623, 1)] []),
  (171539, RCert.primeFac [(71, 1), (257, 1), (20611, 1), (224143534165549, 1)] []),
  (171553, RCert.primeFac [(139, 1), (568979737, 1), (1066046225129, 1)] [])
]
lemma chunk2Range_ok : checkRangeAuto chunk2Known 171058 500 chunk2Certs = true := by decide +kernel
lemma reduced_chunk2 : ReducedDivisorRange 171058 171557 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk2Known chunk2Known_prime 500 171058 chunk2Certs chunk2Range_ok
    r hlo (by omega)

/-! ### Chunk 3: `r ∈ [171558, 172057]` (500 ints, 38 sparse certs, 244 Pratt steps) -/
def chunk3Bank : List PrimeStep :=
[
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 379 2 [(2, 1), (3, 3), (7, 1)],
  PrimeStep.lucas 521 3 [(2, 3), (5, 1), (13, 1)],
  PrimeStep.lucas 733 6 [(2, 2), (3, 1), (61, 1)],
  PrimeStep.lucas 419 2 [(2, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 839 11 [(2, 1), (419, 1)],
  PrimeStep.lucas 881 3 [(2, 4), (5, 1), (11, 1)],
  PrimeStep.lucas 929 3 [(2, 5), (29, 1)],
  PrimeStep.lucas 1031 14 [(2, 1), (5, 1), (103, 1)],
  PrimeStep.lucas 1039 3 [(2, 1), (3, 1), (173, 1)],
  PrimeStep.lucas 1049 3 [(2, 3), (131, 1)],
  PrimeStep.lucas 1153 5 [(2, 7), (3, 2)],
  PrimeStep.lucas 1181 7 [(2, 2), (5, 1), (59, 1)],
  PrimeStep.lucas 367 6 [(2, 1), (3, 1), (61, 1)],
  PrimeStep.lucas 2203 5 [(2, 1), (3, 1), (367, 1)],
  PrimeStep.lucas 4159 3 [(2, 1), (3, 3), (7, 1), (11, 1)],
  PrimeStep.lucas 4447 3 [(2, 1), (3, 2), (13, 1), (19, 1)],
  PrimeStep.lucas 5147 2 [(2, 1), (31, 1), (83, 1)],
  PrimeStep.lucas 5237 3 [(2, 2), (7, 1), (11, 1), (17, 1)],
  PrimeStep.lucas 6151 3 [(2, 1), (3, 1), (5, 2), (41, 1)],
  PrimeStep.lucas 251 6 [(2, 1), (5, 3)],
  PrimeStep.lucas 503 5 [(2, 1), (251, 1)],
  PrimeStep.lucas 7043 2 [(2, 1), (7, 1), (503, 1)],
  PrimeStep.lucas 389 2 [(2, 2), (97, 1)],
  PrimeStep.lucas 9337 5 [(2, 3), (3, 1), (389, 1)],
  PrimeStep.lucas 307 5 [(2, 1), (3, 2), (17, 1)],
  PrimeStep.lucas 1229 2 [(2, 2), (307, 1)],
  PrimeStep.lucas 2459 2 [(2, 1), (1229, 1)],
  PrimeStep.lucas 4919 13 [(2, 1), (2459, 1)],
  PrimeStep.lucas 9839 7 [(2, 1), (4919, 1)],
  PrimeStep.lucas 11317 2 [(2, 2), (3, 1), (23, 1), (41, 1)],
  PrimeStep.lucas 349 2 [(2, 2), (3, 1), (29, 1)],
  PrimeStep.lucas 11867 2 [(2, 1), (17, 1), (349, 1)],
  PrimeStep.lucas 257 3 [(2, 8)],
  PrimeStep.lucas 13879 6 [(2, 1), (3, 3), (257, 1)],
  PrimeStep.lucas 3853 2 [(2, 2), (3, 2), (107, 1)],
  PrimeStep.lucas 15413 2 [(2, 2), (3853, 1)],
  PrimeStep.lucas 27073 5 [(2, 6), (3, 2), (47, 1)],
  PrimeStep.lucas 29989 2 [(2, 2), (3, 2), (7, 2), (17, 1)],
  PrimeStep.lucas 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 30313 5 [(2, 3), (3, 2), (421, 1)],
  PrimeStep.lucas 569 3 [(2, 3), (71, 1)],
  PrimeStep.lucas 10243 7 [(2, 1), (3, 2), (569, 1)],
  PrimeStep.lucas 40973 2 [(2, 2), (10243, 1)],
  PrimeStep.lucas 48889 34 [(2, 3), (3, 2), (7, 1), (97, 1)],
  PrimeStep.lucas 3121 7 [(2, 4), (3, 1), (5, 1), (13, 1)],
  PrimeStep.lucas 56179 3 [(2, 1), (3, 2), (3121, 1)],
  PrimeStep.lucas 1249 7 [(2, 5), (3, 1), (13, 1)],
  PrimeStep.lucas 74941 6 [(2, 2), (3, 1), (5, 1), (1249, 1)],
  PrimeStep.lucas 619 2 [(2, 1), (3, 1), (103, 1)],
  PrimeStep.lucas 80471 17 [(2, 1), (5, 1), (13, 1), (619, 1)],
  PrimeStep.lucas 271 6 [(2, 1), (3, 3), (5, 1)],
  PrimeStep.lucas 2711 7 [(2, 1), (5, 1), (271, 1)],
  PrimeStep.lucas 86753 3 [(2, 5), (2711, 1)],
  PrimeStep.lucas 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 111143 5 [(2, 1), (61, 1), (911, 1)],
  PrimeStep.lucas 641 3 [(2, 7), (5, 1)],
  PrimeStep.lucas 1283 2 [(2, 1), (641, 1)],
  PrimeStep.lucas 161659 2 [(2, 1), (3, 2), (7, 1), (1283, 1)],
  PrimeStep.lucas 7331 2 [(2, 1), (5, 1), (733, 1)],
  PrimeStep.lucas 219931 2 [(2, 1), (3, 1), (5, 1), (7331, 1)],
  PrimeStep.lucas 701531 2 [(2, 1), (5, 1), (31, 2), (73, 1)],
  PrimeStep.lucas 1809601 11 [(2, 6), (3, 1), (5, 2), (13, 1), (29, 1)],
  PrimeStep.lucas 15541 6 [(2, 2), (3, 1), (5, 1), (7, 1), (37, 1)],
  PrimeStep.lucas 5594761 11 [(2, 3), (3, 2), (5, 1), (15541, 1)],
  PrimeStep.lucas 383 5 [(2, 1), (191, 1)],
  PrimeStep.lucas 4013 2 [(2, 2), (17, 1), (59, 1)],
  PrimeStep.lucas 6147917 2 [(2, 2), (383, 1), (4013, 1)],
  PrimeStep.lucas 24841 14 [(2, 3), (3, 3), (5, 1), (23, 1)],
  PrimeStep.lucas 8942761 38 [(2, 3), (3, 2), (5, 1), (24841, 1)],
  PrimeStep.lucas 953 3 [(2, 3), (7, 1), (17, 1)],
  PrimeStep.lucas 1549 2 [(2, 2), (3, 2), (43, 1)],
  PrimeStep.lucas 20666759 11 [(2, 1), (7, 1), (953, 1), (1549, 1)],
  PrimeStep.lucas 91121 6 [(2, 4), (5, 1), (17, 1), (67, 1)],
  PrimeStep.lucas 728969 3 [(2, 3), (91121, 1)],
  PrimeStep.lucas 268260593 3 [(2, 4), (23, 1), (728969, 1)],
  PrimeStep.lucas 1609563559 13 [(2, 1), (3, 1), (268260593, 1)],
  PrimeStep.lucas 1423 3 [(2, 1), (3, 2), (79, 1)],
  PrimeStep.lucas 8803 2 [(2, 1), (3, 3), (163, 1)],
  PrimeStep.lucas 1628466971 2 [(2, 1), (5, 1), (13, 1), (1423, 1), (8803, 1)],
  PrimeStep.lucas 797 2 [(2, 2), (199, 1)],
  PrimeStep.lucas 14347 3 [(2, 1), (3, 2), (797, 1)],
  PrimeStep.lucas 57389 2 [(2, 2), (14347, 1)],
  PrimeStep.lucas 4136140009 23 [(2, 3), (3, 2), (7, 1), (11, 1), (13, 1), (57389, 1)],
  PrimeStep.lucas 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)],
  PrimeStep.lucas 380329 7 [(2, 3), (3, 1), (13, 1), (23, 1), (53, 1)],
  PrimeStep.lucas 10553369093 2 [(2, 2), (7, 1), (991, 1), (380329, 1)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 1013 3 [(2, 2), (11, 1), (23, 1)],
  PrimeStep.lucas 1874051 2 [(2, 1), (5, 2), (37, 1), (1013, 1)],
  PrimeStep.lucas 55018389259 2 [(2, 1), (3, 2), (7, 1), (233, 1), (1874051, 1)],
  PrimeStep.lucas 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 4373 2 [(2, 2), (1093, 1)],
  PrimeStep.lucas 122137891 10 [(2, 1), (3, 1), (5, 1), (7, 2), (19, 1), (4373, 1)],
  PrimeStep.lucas 131664646499 6 [(2, 1), (7, 2), (11, 1), (122137891, 1)],
  PrimeStep.lucas 373 2 [(2, 2), (3, 1), (31, 1)],
  PrimeStep.lucas 509 2 [(2, 2), (127, 1)],
  PrimeStep.lucas 1019 2 [(2, 1), (509, 1)],
  PrimeStep.lucas 2039 7 [(2, 1), (1019, 1)],
  PrimeStep.lucas 4079 11 [(2, 1), (2039, 1)],
  PrimeStep.lucas 9128803 2 [(2, 1), (3, 1), (373, 1), (4079, 1)],
  PrimeStep.lucas 397029900077 2 [(2, 2), (83, 1), (131, 1), (9128803, 1)],
  PrimeStep.lucas 3673 5 [(2, 3), (3, 3), (17, 1)],
  PrimeStep.lucas 487 3 [(2, 1), (3, 5)],
  PrimeStep.lucas 57467 2 [(2, 1), (59, 1), (487, 1)],
  PrimeStep.lucas 453391873069 10 [(2, 2), (3, 1), (179, 1), (3673, 1), (57467, 1)],
  PrimeStep.lucas 283 3 [(2, 1), (3, 1), (47, 1)],
  PrimeStep.lucas 3571 2 [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 248605879 3 [(2, 1), (3, 1), (41, 1), (283, 1), (3571, 1)],
  PrimeStep.lucas 11933082193 13 [(2, 4), (3, 1), (248605879, 1)],
  PrimeStep.lucas 859181917897 5 [(2, 3), (3, 2), (11933082193, 1)],
  PrimeStep.lucas 227 2 [(2, 1), (113, 1)],
  PrimeStep.lucas 5903 5 [(2, 1), (13, 1), (227, 1)],
  PrimeStep.lucas 35419 2 [(2, 1), (3, 1), (5903, 1)],
  PrimeStep.lucas 11071 3 [(2, 1), (3, 3), (5, 1), (41, 1)],
  PrimeStep.lucas 398557 5 [(2, 2), (3, 2), (11071, 1)],
  PrimeStep.lucas 1157552211407 5 [(2, 1), (41, 1), (35419, 1), (398557, 1)],
  PrimeStep.lucas 599 7 [(2, 1), (13, 1), (23, 1)],
  PrimeStep.lucas 4793 3 [(2, 3), (599, 1)],
  PrimeStep.lucas 10132403 2 [(2, 1), (7, 1), (151, 1), (4793, 1)],
  PrimeStep.lucas 2357019850667 2 [(2, 1), (13, 1), (23, 1), (389, 1), (10132403, 1)],
  PrimeStep.lucas 593 3 [(2, 4), (37, 1)],
  PrimeStep.lucas 1187 2 [(2, 1), (593, 1)],
  PrimeStep.lucas 12451 3 [(2, 1), (3, 1), (5, 2), (83, 1)],
  PrimeStep.lucas 1117 2 [(2, 2), (3, 2), (31, 1)],
  PrimeStep.lucas 11171 2 [(2, 1), (5, 1), (1117, 1)],
  PrimeStep.lucas 22343 5 [(2, 1), (11171, 1)],
  PrimeStep.lucas 44687 5 [(2, 1), (22343, 1)],
  PrimeStep.lucas 2641776930077 2 [(2, 2), (1187, 1), (12451, 1), (44687, 1)],
  PrimeStep.lucas 701 2 [(2, 2), (5, 2), (7, 1)],
  PrimeStep.lucas 1009 11 [(2, 4), (3, 2), (7, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 2153 3 [(2, 3), (269, 1)],
  PrimeStep.lucas 12919 6 [(2, 1), (3, 1), (2153, 1)],
  PrimeStep.lucas 3074723 2 [(2, 1), (7, 1), (17, 1), (12919, 1)],
  PrimeStep.lucas 8699117001629 2 [(2, 2), (701, 1), (1009, 1), (3074723, 1)],
  PrimeStep.lucas 1553 3 [(2, 4), (97, 1)],
  PrimeStep.lucas 6271 11 [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 56629 2 [(2, 2), (3, 2), (11, 2), (13, 1)],
  PrimeStep.lucas 13236049747849 7 [(2, 3), (3, 1), (1553, 1), (6271, 1), (56629, 1)],
  PrimeStep.lucas 1151 17 [(2, 1), (5, 2), (23, 1)],
  PrimeStep.lucas 6907 2 [(2, 1), (3, 1), (1151, 1)],
  PrimeStep.lucas 4181251 2 [(2, 1), (3, 1), (5, 5), (223, 1)],
  PrimeStep.lucas 14728749335071 13 [(2, 1), (3, 1), (5, 1), (17, 1), (6907, 1), (4181251, 1)],
  PrimeStep.lucas 3019 2 [(2, 1), (3, 1), (503, 1)],
  PrimeStep.lucas 120349417 5 [(2, 3), (3, 1), (11, 1), (151, 1), (3019, 1)],
  PrimeStep.lucas 82349088582251 2 [(2, 1), (5, 3), (7, 1), (17, 1), (23, 1), (120349417, 1)],
  PrimeStep.lucas 709 2 [(2, 2), (3, 1), (59, 1)],
  PrimeStep.lucas 28627 5 [(2, 1), (3, 1), (13, 1), (367, 1)],
  PrimeStep.lucas 41801 3 [(2, 3), (5, 2), (11, 1), (19, 1)],
  PrimeStep.lucas 43078940173 5 [(2, 2), (3, 2), (28627, 1), (41801, 1)],
  PrimeStep.lucas 183257811495943 5 [(2, 1), (3, 1), (709, 1), (43078940173, 1)],
  PrimeStep.lucas 1889 3 [(2, 5), (59, 1)],
  PrimeStep.lucas 60449 3 [(2, 5), (1889, 1)],
  PrimeStep.lucas 330246741910801 41 [(2, 4), (3, 1), (5, 2), (11, 1), (13, 2), (31, 1), (79, 1), (60449, 1)],
  PrimeStep.lucas 78277 6 [(2, 2), (3, 1), (11, 1), (593, 1)],
  PrimeStep.lucas 1069 6 [(2, 2), (3, 1), (89, 1)],
  PrimeStep.lucas 42383713 5 [(2, 5), (3, 1), (7, 1), (59, 1), (1069, 1)],
  PrimeStep.lucas 2946090873420889 14 [(2, 3), (3, 1), (37, 1), (78277, 1), (42383713, 1)],
  PrimeStep.lucas 1063 3 [(2, 1), (3, 2), (59, 1)],
  PrimeStep.lucas 6805327 3 [(2, 1), (3, 1), (11, 1), (97, 1), (1063, 1)],
  PrimeStep.lucas 811 3 [(2, 1), (3, 4), (5, 1)],
  PrimeStep.lucas 1223 5 [(2, 1), (13, 1), (47, 1)],
  PrimeStep.lucas 2447 5 [(2, 1), (1223, 1)],
  PrimeStep.lucas 14683 3 [(2, 1), (3, 1), (2447, 1)],
  PrimeStep.lucas 58733 2 [(2, 2), (14683, 1)],
  PrimeStep.lucas 1143179113 7 [(2, 3), (3, 1), (811, 1), (58733, 1)],
  PrimeStep.lucas 46678246101209707 2 [(2, 1), (3, 1), (6805327, 1), (1143179113, 1)],
  PrimeStep.lucas 1381 2 [(2, 2), (3, 1), (5, 1), (23, 1)],
  PrimeStep.lucas 5077 2 [(2, 2), (3, 3), (47, 1)],
  PrimeStep.lucas 7229 2 [(2, 2), (13, 1), (139, 1)],
  PrimeStep.lucas 101207 5 [(2, 1), (7, 1), (7229, 1)],
  PrimeStep.lucas 992840671 3 [(2, 1), (3, 2), (5, 1), (109, 1), (101207, 1)],
  PrimeStep.lucas 111378248506994033 3 [(2, 4), (1381, 1), (5077, 1), (992840671, 1)],
  PrimeStep.lucas 1571 2 [(2, 1), (5, 1), (157, 1)],
  PrimeStep.lucas 3221 10 [(2, 2), (5, 1), (7, 1), (23, 1)],
  PrimeStep.lucas 5218021 10 [(2, 2), (3, 4), (5, 1), (3221, 1)],
  PrimeStep.lucas 4813414503695381 7 [(2, 2), (5, 1), (11, 1), (17, 1), (157, 1), (1571, 1), (5218021, 1)],
  PrimeStep.lucas 385073160295630481 3 [(2, 4), (5, 1), (4813414503695381, 1)],
  PrimeStep.lucas 773 2 [(2, 2), (193, 1)],
  PrimeStep.lucas 1327 3 [(2, 1), (3, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 42379 2 [(2, 1), (3, 1), (7, 1), (1009, 1)],
  PrimeStep.lucas 127411785437 3 [(2, 2), (13, 1), (17, 1), (19, 1), (179, 1), (42379, 1)],
  PrimeStep.lucas 522781258237987709 2 [(2, 2), (773, 1), (1327, 1), (127411785437, 1)],
  PrimeStep.lucas 281 3 [(2, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 7723 3 [(2, 1), (3, 3), (11, 1), (13, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 479 13 [(2, 1), (239, 1)],
  PrimeStep.lucas 468463 3 [(2, 1), (3, 1), (163, 1), (479, 1)],
  PrimeStep.lucas 519499 2 [(2, 1), (3, 2), (7, 2), (19, 1), (31, 1)],
  PrimeStep.lucas 1056288037896152063 5 [(2, 1), (281, 1), (7723, 1), (468463, 1), (519499, 1)],
  PrimeStep.lucas 1061 2 [(2, 2), (5, 1), (53, 1)],
  PrimeStep.lucas 6367 3 [(2, 1), (3, 1), (1061, 1)],
  PrimeStep.lucas 25469 2 [(2, 2), (6367, 1)],
  PrimeStep.lucas 4253 2 [(2, 2), (1063, 1)],
  PrimeStep.lucas 85061 2 [(2, 2), (5, 1), (4253, 1)],
  PrimeStep.lucas 341777 3 [(2, 4), (41, 1), (521, 1)],
  PrimeStep.lucas 2065805427669658471 3 [(2, 1), (3, 2), (5, 1), (31, 1), (25469, 1), (85061, 1), (341777, 1)],
  PrimeStep.lucas 2221 2 [(2, 2), (3, 1), (5, 1), (37, 1)],
  PrimeStep.lucas 62189 2 [(2, 2), (7, 1), (2221, 1)],
  PrimeStep.lucas 96289 11 [(2, 5), (3, 1), (17, 1), (59, 1)],
  PrimeStep.lucas 119762332421 2 [(2, 2), (5, 1), (62189, 1), (96289, 1)],
  PrimeStep.lucas 239524664843 2 [(2, 1), (119762332421, 1)],
  PrimeStep.lucas 2874295978117 5 [(2, 2), (3, 1), (239524664843, 1)],
  PrimeStep.lucas 2786365515554444737 10 [(2, 6), (3, 4), (11, 1), (17, 1), (2874295978117, 1)],
  PrimeStep.lucas 2237 2 [(2, 2), (13, 1), (43, 1)],
  PrimeStep.lucas 12979 2 [(2, 1), (3, 2), (7, 1), (103, 1)],
  PrimeStep.lucas 9656377 7 [(2, 3), (3, 1), (31, 1), (12979, 1)],
  PrimeStep.lucas 18347116301 7 [(2, 2), (5, 2), (19, 1), (9656377, 1)],
  PrimeStep.lucas 2823559772578524253 5 [(2, 2), (3, 3), (7, 2), (13, 1), (2237, 1), (18347116301, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 2161 23 [(2, 4), (3, 3), (5, 1)],
  PrimeStep.lucas 123803 5 [(2, 1), (7, 1), (37, 1), (239, 1)],
  PrimeStep.lucas 247607 5 [(2, 1), (123803, 1)],
  PrimeStep.lucas 2648639698651 2 [(2, 1), (3, 2), (5, 2), (11, 1), (2161, 1), (247607, 1)],
  PrimeStep.lucas 5487653024282239277 2 [(2, 2), (29, 1), (53, 1), (337, 1), (2648639698651, 1)],
  PrimeStep.lucas 661 2 [(2, 2), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 407177 3 [(2, 3), (7, 1), (11, 1), (661, 1)],
  PrimeStep.lucas 2131 2 [(2, 1), (3, 1), (5, 1), (71, 1)],
  PrimeStep.lucas 3793 5 [(2, 4), (3, 1), (79, 1)],
  PrimeStep.lucas 565801811 6 [(2, 1), (5, 1), (7, 1), (2131, 1), (3793, 1)],
  PrimeStep.lucas 102975929603 2 [(2, 1), (7, 1), (13, 1), (565801811, 1)],
  PrimeStep.lucas 7044144254777402809 37 [(2, 3), (3, 1), (7, 1), (407177, 1), (102975929603, 1)],
  PrimeStep.lucas 7487 5 [(2, 1), (19, 1), (197, 1)],
  PrimeStep.lucas 359377 10 [(2, 4), (3, 1), (7487, 1)],
  PrimeStep.lucas 19425764359 3 [(2, 1), (3, 3), (7, 1), (11, 1), (13, 1), (359377, 1)],
  PrimeStep.lucas 1503165646099421 3 [(2, 2), (5, 1), (53, 1), (73, 1), (19425764359, 1)],
  PrimeStep.lucas 20346850185601762657 5 [(2, 5), (3, 2), (47, 1), (1503165646099421, 1)],
  PrimeStep.lucas 1289 6 [(2, 3), (7, 1), (23, 1)],
  PrimeStep.lucas 2671 7 [(2, 1), (3, 1), (5, 1), (89, 1)],
  PrimeStep.lucas 1583 5 [(2, 1), (7, 1), (113, 1)],
  PrimeStep.lucas 69653 2 [(2, 2), (11, 1), (1583, 1)],
  PrimeStep.lucas 109765466171 6 [(2, 1), (5, 1), (59, 1), (2671, 1), (69653, 1)],
  PrimeStep.lucas 335021617045100029151 7 [(2, 1), (5, 2), (23, 1), (29, 1), (71, 1), (1289, 1), (109765466171, 1)],
  PrimeStep.lucas 15321491 2 [(2, 1), (5, 1), (709, 1), (2161, 1)],
  PrimeStep.lucas 158100320620261 2 [(2, 2), (3, 3), (5, 1), (97, 1), (197, 1), (15321491, 1)],
  PrimeStep.lucas 50908303239724043 2 [(2, 1), (7, 1), (23, 1), (158100320620261, 1)],
  PrimeStep.lucas 777980690109462825127 3 [(2, 1), (3, 3), (283, 1), (50908303239724043, 1)],
  PrimeStep.lucas 39761 3 [(2, 4), (5, 1), (7, 1), (71, 1)],
  PrimeStep.lucas 715699 3 [(2, 1), (3, 2), (39761, 1)],
  PrimeStep.lucas 287710999 6 [(2, 1), (3, 1), (67, 1), (715699, 1)],
  PrimeStep.lucas 558311944001823587 2 [(2, 1), (59, 1), (61, 1), (257, 1), (1049, 1), (287710999, 1)],
  PrimeStep.lucas 7692421964457125381687 5 [(2, 1), (83, 2), (558311944001823587, 1)]
]
lemma chunk3Bank_ok : checkBank chunk3Bank smallBaseKnown = true := by decide +kernel
def chunk3Known : List ℕ := bankPrimes chunk3Bank smallBaseKnown
lemma chunk3Known_prime : ∀ q ∈ chunk3Known, q.Prime :=
  checkBank_sound chunk3Bank smallBaseKnown smallBaseKnown_prime chunk3Bank_ok
def chunk3Certs : List (ℕ × RCert) :=
[
  (171559, RCert.primeFac [(277, 1), (20666759, 1), (14728749335071, 1)] []),
  (171583, RCert.primeFac [(929, 1), (9337, 1), (11317, 1), (859181917897, 1)] []),
  (171617, RCert.primeFac [(43, 1), (53, 1), (839, 1), (111143, 1), (397029900077, 1)] []),
  (171629, RCert.primeFac [(97, 1), (1181, 1), (5594761, 1), (131664646499, 1)] []),
  (171637, RCert.primeFac [(109, 1), (733, 1), (1056288037896152063, 1)] []),
  (171653, RCert.primeFac [(23, 1), (521, 1), (7044144254777402809, 1)] []),
  (171659, RCert.primeFac [(127, 1), (7043, 1), (8942761, 1), (10553369093, 1)] []),
  (171673, RCert.primeFac [(41, 1), (223, 1), (881, 1), (4447, 1), (2357019850667, 1)] []),
  (171679, RCert.primeFac [(11, 1), (1153, 1), (1609563559, 1), (4136140009, 1)] []),
  (171707, RCert.primeFac [(30313, 1), (2786365515554444737, 1)] []),
  (171713, RCert.primeFac [(1809601, 1), (46678246101209707, 1)] []),
  (171719, RCert.primeFac [(6151, 1), (74941, 1), (183257811495943, 1)] []),
  (171733, RCert.primeFac [(23, 1), (41, 1), (1628466971, 1), (55018389259, 1)] []),
  (171737, RCert.comp 199),
  (171757, RCert.primeFac [(161659, 1), (522781258237987709, 1)] []),
  (171763, RCert.primeFac [(379, 1), (1049, 1), (80471, 1), (2641776930077, 1)] []),
  (171793, RCert.primeFac [(1039, 1), (6147917, 1), (13236049747849, 1)] []),
  (171797, RCert.comp 149),
  (171799, RCert.primeFac [(5237, 1), (48889, 1), (330246741910801, 1)] []),
  (171803, RCert.primeFac [(53, 1), (59, 1), (2203, 1), (27073, 1), (453391873069, 1)] []),
  (171827, RCert.primeFac [(15413, 1), (5487653024282239277, 1)] []),
  (171839, RCert.comp 227),
  (171863, RCert.primeFac [(11, 1), (7692421964457125381687, 1)] []),
  (171869, RCert.primeFac [(4159, 1), (20346850185601762657, 1)] []),
  (171877, RCert.primeFac [(11, 1), (67, 1), (1031, 1), (111378248506994033, 1)] []),
  (171889, RCert.primeFac [(40973, 1), (2065805427669658471, 1)] []),
  (171917, RCert.primeFac [(23, 1), (127, 1), (9839, 1), (2946090873420889, 1)] []),
  (171923, RCert.primeFac [(29989, 1), (2823559772578524253, 1)] []),
  (171929, RCert.primeFac [(11, 1), (23, 1), (5147, 1), (56179, 1), (1157552211407, 1)] []),
  (171937, RCert.primeFac [(219931, 1), (385073160295630481, 1)] []),
  (171943, RCert.comp 139),
  (171947, RCert.primeFac [(13879, 1), (701531, 1), (8699117001629, 1)] []),
  (171953, RCert.comp 373),
  (171967, RCert.comp 383),
  (171979, RCert.comp 229),
  (172009, RCert.primeFac [(11, 1), (23, 1), (335021617045100029151, 1)] []),
  (172027, RCert.primeFac [(11867, 1), (86753, 1), (82349088582251, 1)] []),
  (172049, RCert.primeFac [(109, 1), (777980690109462825127, 1)] [])
]
lemma chunk3Range_ok : checkRangeAuto chunk3Known 171558 500 chunk3Certs = true := by decide +kernel
lemma reduced_chunk3 : ReducedDivisorRange 171558 172057 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk3Known chunk3Known_prime 500 171558 chunk3Certs chunk3Range_ok
    r hlo (by omega)

/-! ### Chunk 4: `r ∈ [172058, 172557]` (500 ints, 40 sparse certs, 245 Pratt steps) -/
def chunk4Bank : List PrimeStep :=
[
  PrimeStep.lucas 941 2 [(2, 2), (5, 1), (47, 1)],
  PrimeStep.lucas 1181 7 [(2, 2), (5, 1), (59, 1)],
  PrimeStep.lucas 1301 2 [(2, 2), (5, 2), (13, 1)],
  PrimeStep.lucas 1787 2 [(2, 1), (19, 1), (47, 1)],
  PrimeStep.lucas 2339 2 [(2, 1), (7, 1), (167, 1)],
  PrimeStep.lucas 3527 5 [(2, 1), (41, 1), (43, 1)],
  PrimeStep.lucas 641 3 [(2, 7), (5, 1)],
  PrimeStep.lucas 3847 5 [(2, 1), (3, 1), (641, 1)],
  PrimeStep.lucas 4603 2 [(2, 1), (3, 1), (13, 1), (59, 1)],
  PrimeStep.lucas 2399 11 [(2, 1), (11, 1), (109, 1)],
  PrimeStep.lucas 4799 7 [(2, 1), (2399, 1)],
  PrimeStep.lucas 5101 6 [(2, 2), (3, 1), (5, 2), (17, 1)],
  PrimeStep.lucas 7411 2 [(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)],
  PrimeStep.lucas 7753 10 [(2, 3), (3, 1), (17, 1), (19, 1)],
  PrimeStep.lucas 9439 22 [(2, 1), (3, 1), (11, 2), (13, 1)],
  PrimeStep.lucas 743 5 [(2, 1), (7, 1), (53, 1)],
  PrimeStep.lucas 1487 5 [(2, 1), (743, 1)],
  PrimeStep.lucas 11897 3 [(2, 3), (1487, 1)],
  PrimeStep.lucas 12451 3 [(2, 1), (3, 1), (5, 2), (83, 1)],
  PrimeStep.lucas 491 2 [(2, 1), (5, 1), (7, 2)],
  PrimeStep.lucas 983 5 [(2, 1), (491, 1)],
  PrimeStep.lucas 19661 2 [(2, 2), (5, 1), (983, 1)],
  PrimeStep.lucas 20201 6 [(2, 3), (5, 2), (101, 1)],
  PrimeStep.lucas 1151 17 [(2, 1), (5, 2), (23, 1)],
  PrimeStep.lucas 20719 3 [(2, 1), (3, 2), (1151, 1)],
  PrimeStep.lucas 30977 3 [(2, 8), (11, 2)],
  PrimeStep.lucas 599 7 [(2, 1), (13, 1), (23, 1)],
  PrimeStep.lucas 11981 2 [(2, 2), (5, 1), (599, 1)],
  PrimeStep.lucas 71887 3 [(2, 1), (3, 1), (11981, 1)],
  PrimeStep.lucas 509 2 [(2, 2), (127, 1)],
  PrimeStep.lucas 1019 2 [(2, 1), (509, 1)],
  PrimeStep.lucas 91711 11 [(2, 1), (3, 2), (5, 1), (1019, 1)],
  PrimeStep.lucas 1511 11 [(2, 1), (5, 1), (151, 1)],
  PrimeStep.lucas 407971 7 [(2, 1), (3, 3), (5, 1), (1511, 1)],
  PrimeStep.lucas 505969 11 [(2, 4), (3, 1), (83, 1), (127, 1)],
  PrimeStep.lucas 1727639 7 [(2, 1), (11, 4), (59, 1)],
  PrimeStep.lucas 2531 2 [(2, 1), (5, 1), (11, 1), (23, 1)],
  PrimeStep.lucas 20249 3 [(2, 3), (2531, 1)],
  PrimeStep.lucas 40499 2 [(2, 1), (20249, 1)],
  PrimeStep.lucas 2429941 2 [(2, 2), (3, 1), (5, 1), (40499, 1)],
  PrimeStep.lucas 860383 3 [(2, 1), (3, 4), (47, 1), (113, 1)],
  PrimeStep.lucas 3441533 2 [(2, 2), (860383, 1)],
  PrimeStep.lucas 7211 2 [(2, 1), (5, 1), (7, 1), (103, 1)],
  PrimeStep.lucas 14423 5 [(2, 1), (7211, 1)],
  PrimeStep.lucas 9894179 2 [(2, 1), (7, 3), (14423, 1)],
  PrimeStep.lucas 98369 3 [(2, 6), (29, 1), (53, 1)],
  PrimeStep.lucas 15935779 2 [(2, 1), (3, 4), (98369, 1)],
  PrimeStep.lucas 257 3 [(2, 8)],
  PrimeStep.lucas 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 17793653 2 [(2, 2), (19, 1), (257, 1), (911, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 1447 3 [(2, 1), (3, 1), (241, 1)],
  PrimeStep.lucas 8641 17 [(2, 6), (3, 3), (5, 1)],
  PrimeStep.lucas 50014109 2 [(2, 2), (1447, 1), (8641, 1)],
  PrimeStep.lucas 1321 13 [(2, 3), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 2274763 5 [(2, 1), (3, 1), (7, 1), (41, 1), (1321, 1)],
  PrimeStep.lucas 145584833 3 [(2, 6), (2274763, 1)],
  PrimeStep.lucas 22271 7 [(2, 1), (5, 1), (17, 1), (131, 1)],
  PrimeStep.lucas 44543 5 [(2, 1), (22271, 1)],
  PrimeStep.lucas 267259 2 [(2, 1), (3, 1), (44543, 1)],
  PrimeStep.lucas 336746341 2 [(2, 2), (3, 2), (5, 1), (7, 1), (267259, 1)],
  PrimeStep.lucas 293 2 [(2, 2), (73, 1)],
  PrimeStep.lucas 1759 6 [(2, 1), (3, 1), (293, 1)],
  PrimeStep.lucas 311 17 [(2, 1), (5, 1), (31, 1)],
  PrimeStep.lucas 52249 13 [(2, 3), (3, 1), (7, 1), (311, 1)],
  PrimeStep.lucas 1102871893 2 [(2, 2), (3, 1), (1759, 1), (52249, 1)],
  PrimeStep.lucas 218417 3 [(2, 4), (11, 1), (17, 1), (73, 1)],
  PrimeStep.lucas 671413859 2 [(2, 1), (29, 1), (53, 1), (218417, 1)],
  PrimeStep.lucas 1342827719 7 [(2, 1), (671413859, 1)],
  PrimeStep.lucas 4231 3 [(2, 1), (3, 2), (5, 1), (47, 1)],
  PrimeStep.lucas 346943 5 [(2, 1), (41, 1), (4231, 1)],
  PrimeStep.lucas 2148271057 15 [(2, 4), (3, 2), (43, 1), (346943, 1)],
  PrimeStep.lucas 383 5 [(2, 1), (191, 1)],
  PrimeStep.lucas 174649 7 [(2, 3), (3, 1), (19, 1), (383, 1)],
  PrimeStep.lucas 2291394881 3 [(2, 6), (5, 1), (41, 1), (174649, 1)],
  PrimeStep.lucas 28703 5 [(2, 1), (113, 1), (127, 1)],
  PrimeStep.lucas 5531 10 [(2, 1), (5, 1), (7, 1), (79, 1)],
  PrimeStep.lucas 44249 3 [(2, 3), (5531, 1)],
  PrimeStep.lucas 88499 2 [(2, 1), (44249, 1)],
  PrimeStep.lucas 10160747189 2 [(2, 2), (28703, 1), (88499, 1)],
  PrimeStep.lucas 281 3 [(2, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 3373 5 [(2, 2), (3, 1), (281, 1)],
  PrimeStep.lucas 21617 3 [(2, 4), (7, 1), (193, 1)],
  PrimeStep.lucas 1469957 2 [(2, 2), (17, 1), (21617, 1)],
  PrimeStep.lucas 39665319689 3 [(2, 3), (3373, 1), (1469957, 1)],
  PrimeStep.lucas 1427 2 [(2, 1), (23, 1), (31, 1)],
  PrimeStep.lucas 222613 2 [(2, 2), (3, 1), (13, 1), (1427, 1)],
  PrimeStep.lucas 401 3 [(2, 4), (5, 2)],
  PrimeStep.lucas 16843 2 [(2, 1), (3, 1), (7, 1), (401, 1)],
  PrimeStep.lucas 370547 2 [(2, 1), (11, 1), (16843, 1)],
  PrimeStep.lucas 164977158623 5 [(2, 1), (222613, 1), (370547, 1)],
  PrimeStep.lucas 16763 2 [(2, 1), (17, 2), (29, 1)],
  PrimeStep.lucas 1153731076151 11 [(2, 1), (5, 2), (911, 1), (1511, 1), (16763, 1)],
  PrimeStep.lucas 919 7 [(2, 1), (3, 3), (17, 1)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 138869 2 [(2, 2), (149, 1), (233, 1)],
  PrimeStep.lucas 8609879 11 [(2, 1), (31, 1), (138869, 1)],
  PrimeStep.lucas 4525937874173 2 [(2, 2), (11, 1), (13, 1), (919, 1), (8609879, 1)],
  PrimeStep.lucas 8603831 11 [(2, 1), (5, 1), (860383, 1)],
  PrimeStep.lucas 9137268523 3 [(2, 1), (3, 2), (59, 1), (8603831, 1)],
  PrimeStep.lucas 8716954170943 3 [(2, 1), (3, 2), (53, 1), (9137268523, 1)],
  PrimeStep.lucas 21341 2 [(2, 2), (5, 1), (11, 1), (97, 1)],
  PrimeStep.lucas 3631 15 [(2, 1), (3, 1), (5, 1), (11, 2)],
  PrimeStep.lucas 21787 23 [(2, 1), (3, 1), (3631, 1)],
  PrimeStep.lucas 232478183501 2 [(2, 2), (5, 3), (21341, 1), (21787, 1)],
  PrimeStep.lucas 39521291195171 2 [(2, 1), (5, 1), (17, 1), (232478183501, 1)],
  PrimeStep.lucas 1097 3 [(2, 3), (137, 1)],
  PrimeStep.lucas 14629 2 [(2, 2), (3, 1), (23, 1), (53, 1)],
  PrimeStep.lucas 3247639 13 [(2, 1), (3, 1), (37, 1), (14629, 1)],
  PrimeStep.lucas 3345068171 2 [(2, 1), (5, 1), (103, 1), (3247639, 1)],
  PrimeStep.lucas 58712636537393 3 [(2, 4), (1097, 1), (3345068171, 1)],
  PrimeStep.lucas 461 2 [(2, 2), (5, 1), (23, 1)],
  PrimeStep.lucas 251 6 [(2, 1), (5, 3)],
  PrimeStep.lucas 503 5 [(2, 1), (251, 1)],
  PrimeStep.lucas 7043 2 [(2, 1), (7, 1), (503, 1)],
  PrimeStep.lucas 54521 3 [(2, 3), (5, 1), (29, 1), (47, 1)],
  PrimeStep.lucas 93820619494991 7 [(2, 1), (5, 1), (53, 1), (461, 1), (7043, 1), (54521, 1)],
  PrimeStep.lucas 6971 2 [(2, 1), (5, 1), (17, 1), (41, 1)],
  PrimeStep.lucas 83653 5 [(2, 2), (3, 1), (6971, 1)],
  PrimeStep.lucas 2689 19 [(2, 7), (3, 1), (7, 1)],
  PrimeStep.lucas 5243551 3 [(2, 1), (3, 1), (5, 2), (13, 1), (2689, 1)],
  PrimeStep.lucas 207914777834623 3 [(2, 1), (3, 1), (79, 1), (83653, 1), (5243551, 1)],
  PrimeStep.lucas 325081 19 [(2, 3), (3, 3), (5, 1), (7, 1), (43, 1)],
  PrimeStep.lucas 313 10 [(2, 3), (3, 1), (13, 1)],
  PrimeStep.lucas 1879 6 [(2, 1), (3, 1), (313, 1)],
  PrimeStep.lucas 4813 2 [(2, 2), (3, 1), (401, 1)],
  PrimeStep.lucas 253221557 2 [(2, 2), (7, 1), (1879, 1), (4813, 1)],
  PrimeStep.lucas 2140255441249043 2 [(2, 1), (13, 1), (325081, 1), (253221557, 1)],
  PrimeStep.lucas 1697 3 [(2, 5), (53, 1)],
  PrimeStep.lucas 13577 3 [(2, 3), (1697, 1)],
  PrimeStep.lucas 407311 3 [(2, 1), (3, 1), (5, 1), (13577, 1)],
  PrimeStep.lucas 1009 11 [(2, 4), (3, 2), (7, 1)],
  PrimeStep.lucas 1820237 2 [(2, 2), (11, 1), (41, 1), (1009, 1)],
  PrimeStep.lucas 1561763347 5 [(2, 1), (3, 1), (11, 1), (13, 1), (1820237, 1)],
  PrimeStep.lucas 2544493562519669 2 [(2, 2), (407311, 1), (1561763347, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 733 6 [(2, 2), (3, 1), (61, 1)],
  PrimeStep.lucas 1777 5 [(2, 4), (3, 1), (37, 1)],
  PrimeStep.lucas 7109 2 [(2, 2), (1777, 1)],
  PrimeStep.lucas 4777249 17 [(2, 5), (3, 1), (7, 1), (7109, 1)],
  PrimeStep.lucas 1883927252147 2 [(2, 1), (269, 1), (733, 1), (4777249, 1)],
  PrimeStep.lucas 24204697335584657 3 [(2, 4), (11, 1), (73, 1), (1883927252147, 1)],
  PrimeStep.lucas 7879 3 [(2, 1), (3, 1), (13, 1), (101, 1)],
  PrimeStep.lucas 31517 2 [(2, 2), (7879, 1)],
  PrimeStep.lucas 7723 3 [(2, 1), (3, 3), (11, 1), (13, 1)],
  PrimeStep.lucas 44851 10 [(2, 1), (3, 1), (5, 2), (13, 1), (23, 1)],
  PrimeStep.lucas 1883743 3 [(2, 1), (3, 1), (7, 1), (44851, 1)],
  PrimeStep.lucas 58192588757 2 [(2, 2), (7723, 1), (1883743, 1)],
  PrimeStep.lucas 95370902632427189 2 [(2, 2), (13, 1), (31517, 1), (58192588757, 1)],
  PrimeStep.lucas 4051 10 [(2, 1), (3, 4), (5, 2)],
  PrimeStep.lucas 2251 7 [(2, 1), (3, 2), (5, 3)],
  PrimeStep.lucas 67531 10 [(2, 1), (3, 1), (5, 1), (2251, 1)],
  PrimeStep.lucas 1485683 2 [(2, 1), (11, 1), (67531, 1)],
  PrimeStep.lucas 4112884590319 3 [(2, 1), (3, 2), (7, 1), (127, 1), (173, 1), (1485683, 1)],
  PrimeStep.lucas 166612954753822691 2 [(2, 1), (5, 1), (4051, 1), (4112884590319, 1)],
  PrimeStep.lucas 6029 2 [(2, 2), (11, 1), (137, 1)],
  PrimeStep.lucas 3457 7 [(2, 7), (3, 3)],
  PrimeStep.lucas 13829 2 [(2, 2), (3457, 1)],
  PrimeStep.lucas 13807 5 [(2, 1), (3, 2), (13, 1), (59, 1)],
  PrimeStep.lucas 55229 2 [(2, 2), (13807, 1)],
  PrimeStep.lucas 110459 2 [(2, 1), (55229, 1)],
  PrimeStep.lucas 171849711380262541 2 [(2, 2), (3, 1), (5, 1), (311, 1), (6029, 1), (13829, 1), (110459, 1)],
  PrimeStep.lucas 709 2 [(2, 2), (3, 1), (59, 1)],
  PrimeStep.lucas 2837 2 [(2, 2), (709, 1)],
  PrimeStep.lucas 13841 6 [(2, 4), (5, 1), (173, 1)],
  PrimeStep.lucas 1455007 3 [(2, 1), (3, 1), (7, 4), (101, 1)],
  PrimeStep.lucas 208994851840306703 10 [(2, 1), (31, 1), (59, 1), (2837, 1), (13841, 1), (1455007, 1)],
  PrimeStep.lucas 2707 2 [(2, 1), (3, 1), (11, 1), (41, 1)],
  PrimeStep.lucas 341083 3 [(2, 1), (3, 2), (7, 1), (2707, 1)],
  PrimeStep.lucas 307 5 [(2, 1), (3, 2), (17, 1)],
  PrimeStep.lucas 357349 2 [(2, 2), (3, 1), (97, 1), (307, 1)],
  PrimeStep.lucas 1429397 2 [(2, 2), (357349, 1)],
  PrimeStep.lucas 891943729 11 [(2, 4), (3, 1), (13, 1), (1429397, 1)],
  PrimeStep.lucas 4867629486696113 3 [(2, 4), (341083, 1), (891943729, 1)],
  PrimeStep.lucas 360204582015512363 2 [(2, 1), (37, 1), (4867629486696113, 1)],
  PrimeStep.lucas 2039 7 [(2, 1), (1019, 1)],
  PrimeStep.lucas 4079 11 [(2, 1), (2039, 1)],
  PrimeStep.lucas 155003 2 [(2, 1), (19, 1), (4079, 1)],
  PrimeStep.lucas 229 6 [(2, 2), (3, 1), (19, 1)],
  PrimeStep.lucas 1013 3 [(2, 2), (11, 1), (23, 1)],
  PrimeStep.lucas 2027 2 [(2, 1), (1013, 1)],
  PrimeStep.lucas 89189 2 [(2, 2), (11, 1), (2027, 1)],
  PrimeStep.lucas 163394249 3 [(2, 3), (229, 1), (89189, 1)],
  PrimeStep.lucas 1529321340595474849 21 [(2, 5), (3, 1), (17, 1), (37, 1), (155003, 1), (163394249, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 1913 3 [(2, 3), (239, 1)],
  PrimeStep.lucas 195127 3 [(2, 1), (3, 1), (17, 1), (1913, 1)],
  PrimeStep.lucas 38244893 3 [(2, 2), (7, 2), (195127, 1)],
  PrimeStep.lucas 593 3 [(2, 4), (37, 1)],
  PrimeStep.lucas 154181 2 [(2, 2), (5, 1), (13, 1), (593, 1)],
  PrimeStep.lucas 925087 3 [(2, 1), (3, 1), (154181, 1)],
  PrimeStep.lucas 375585323 2 [(2, 1), (7, 1), (29, 1), (925087, 1)],
  PrimeStep.lucas 7153381804271708623 5 [(2, 1), (3, 1), (83, 1), (38244893, 1), (375585323, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 979171 10 [(2, 1), (3, 1), (5, 1), (127, 1), (257, 1)],
  PrimeStep.lucas 3395765029 2 [(2, 2), (3, 1), (17, 2), (979171, 1)],
  PrimeStep.lucas 366742623133 5 [(2, 2), (3, 3), (3395765029, 1)],
  PrimeStep.lucas 2200455738799 3 [(2, 1), (3, 1), (366742623133, 1)],
  PrimeStep.lucas 8996528080787890717 5 [(2, 2), (3, 2), (337, 2), (2200455738799, 1)],
  PrimeStep.lucas 359 7 [(2, 1), (179, 1)],
  PrimeStep.lucas 719 11 [(2, 1), (359, 1)],
  PrimeStep.lucas 307733 2 [(2, 2), (107, 1), (719, 1)],
  PrimeStep.lucas 6154661 2 [(2, 2), (5, 1), (307733, 1)],
  PrimeStep.lucas 1069 6 [(2, 2), (3, 1), (89, 1)],
  PrimeStep.lucas 7639 7 [(2, 1), (3, 1), (19, 1), (67, 1)],
  PrimeStep.lucas 30557 2 [(2, 2), (7639, 1)],
  PrimeStep.lucas 550027 3 [(2, 1), (3, 2), (30557, 1)],
  PrimeStep.lucas 444512020429 2 [(2, 2), (3, 3), (7, 1), (1069, 1), (550027, 1)],
  PrimeStep.lucas 5471641592331139139 2 [(2, 1), (6154661, 1), (444512020429, 1)],
  PrimeStep.lucas 10943283184662278279 7 [(2, 1), (5471641592331139139, 1)],
  PrimeStep.lucas 1553 3 [(2, 4), (97, 1)],
  PrimeStep.lucas 2791 6 [(2, 1), (3, 2), (5, 1), (31, 1)],
  PrimeStep.lucas 7351 6 [(2, 1), (3, 1), (5, 2), (7, 2)],
  PrimeStep.lucas 11731 3 [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)],
  PrimeStep.lucas 22156014419377783589 2 [(2, 2), (7, 1), (29, 1), (73, 1), (1553, 1), (2791, 1), (7351, 1), (11731, 1)],
  PrimeStep.lucas 1303 6 [(2, 1), (3, 1), (7, 1), (31, 1)],
  PrimeStep.lucas 2633 3 [(2, 3), (7, 1), (47, 1)],
  PrimeStep.lucas 1611397 2 [(2, 2), (3, 2), (17, 1), (2633, 1)],
  PrimeStep.lucas 729323799623329 23 [(2, 5), (3, 1), (7, 1), (13, 1), (103, 1), (503, 1), (1611397, 1)],
  PrimeStep.lucas 203366106934568305019 2 [(2, 1), (107, 1), (1303, 1), (729323799623329, 1)],
  PrimeStep.lucas 7727912063513595590723 2 [(2, 1), (19, 1), (203366106934568305019, 1)],
  PrimeStep.lucas 6163 3 [(2, 1), (3, 1), (13, 1), (79, 1)],
  PrimeStep.lucas 347 2 [(2, 1), (173, 1)],
  PrimeStep.lucas 16657 5 [(2, 4), (3, 1), (347, 1)],
  PrimeStep.lucas 479 13 [(2, 1), (239, 1)],
  PrimeStep.lucas 3833 3 [(2, 3), (479, 1)],
  PrimeStep.lucas 8509261 6 [(2, 2), (3, 1), (5, 1), (37, 1), (3833, 1)],
  PrimeStep.lucas 84819611714445895148663 5 [(2, 1), (109, 1), (157, 1), (2837, 1), (6163, 1), (16657, 1), (8509261, 1)],
  PrimeStep.lucas 671233 5 [(2, 9), (3, 1), (19, 1), (23, 1)],
  PrimeStep.lucas 2684933 2 [(2, 2), (671233, 1)],
  PrimeStep.lucas 2017 5 [(2, 5), (3, 2), (7, 1)],
  PrimeStep.lucas 9151 3 [(2, 1), (3, 1), (5, 2), (61, 1)],
  PrimeStep.lucas 6201742513 11 [(2, 4), (3, 1), (7, 1), (2017, 1), (9151, 1)],
  PrimeStep.lucas 84961638115546213002407 5 [(2, 1), (17, 1), (31, 1), (47, 1), (103, 1), (2684933, 1), (6201742513, 1)],
  PrimeStep.lucas 3911 13 [(2, 1), (5, 1), (17, 1), (23, 1)],
  PrimeStep.lucas 7243 2 [(2, 1), (3, 1), (17, 1), (71, 1)],
  PrimeStep.lucas 1189749667 2 [(2, 1), (3, 1), (7, 1), (3911, 1), (7243, 1)],
  PrimeStep.lucas 707153 3 [(2, 4), (193, 1), (229, 1)],
  PrimeStep.lucas 48581411101 2 [(2, 2), (3, 1), (5, 2), (229, 1), (707153, 1)],
  PrimeStep.lucas 84965584989313134449491 2 [(2, 1), (3, 1), (5, 1), (7, 2), (1189749667, 1), (48581411101, 1)],
  PrimeStep.lucas 419 2 [(2, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 364103 5 [(2, 1), (307, 1), (593, 1)],
  PrimeStep.lucas 1433 3 [(2, 3), (179, 1)],
  PrimeStep.lucas 99487459 2 [(2, 1), (3, 2), (7, 1), (19, 1), (29, 1), (1433, 1)],
  PrimeStep.lucas 85145264724744928430693 2 [(2, 2), (7, 1), (23, 1), (31, 1), (281, 1), (419, 1), (364103, 1), (99487459, 1)]
]
lemma chunk4Bank_ok : checkBank chunk4Bank smallBaseKnown = true := by decide +kernel
def chunk4Known : List ℕ := bankPrimes chunk4Bank smallBaseKnown
lemma chunk4Known_prime : ∀ q ∈ chunk4Known, q.Prime :=
  checkBank_sound chunk4Bank smallBaseKnown smallBaseKnown_prime chunk4Bank_ok
def chunk4Certs : List (ℕ × RCert) :=
[
  (172069, RCert.primeFac [(84819611714445895148663, 1)] []),
  (172079, RCert.primeFac [(1787, 1), (505969, 1), (93820619494991, 1)] []),
  (172093, RCert.primeFac [(7753, 1), (10943283184662278279, 1)] []),
  (172097, RCert.primeFac [(11, 1), (43, 1), (7411, 1), (24204697335584657, 1)] []),
  (172099, RCert.comp 113),
  (172127, RCert.primeFac [(11, 1), (19661, 1), (9894179, 1), (39665319689, 1)] []),
  (172147, RCert.primeFac [(23, 1), (53, 1), (4603, 1), (91711, 1), (164977158623, 1)] []),
  (172153, RCert.primeFac [(2148271057, 1), (39521291195171, 1)] []),
  (172157, RCert.primeFac [(59, 1), (941, 1), (1529321340595474849, 1)] []),
  (172163, RCert.comp 107),
  (172169, RCert.primeFac [(9439, 1), (8996528080787890717, 1)] []),
  (172177, RCert.comp 167),
  (172189, RCert.comp 409),
  (172213, RCert.primeFac [(84961638115546213002407, 1)] []),
  (172217, RCert.primeFac [(84965584989313134449491, 1)] []),
  (172219, RCert.primeFac [(43, 1), (20719, 1), (95370902632427189, 1)] []),
  (172223, RCert.primeFac [(2429941, 1), (3441533, 1), (10160747189, 1)] []),
  (172253, RCert.comp 281),
  (172259, RCert.primeFac [(11, 1), (7727912063513595590723, 1)] []),
  (172279, RCert.primeFac [(67, 1), (145584833, 1), (8716954170943, 1)] []),
  (172283, RCert.primeFac [(97, 1), (5101, 1), (171849711380262541, 1)] []),
  (172297, RCert.primeFac [(23, 1), (1727639, 1), (2140255441249043, 1)] []),
  (172307, RCert.primeFac [(41, 1), (12451, 1), (166612954753822691, 1)] []),
  (172343, RCert.primeFac [(23, 1), (17793653, 1), (207914777834623, 1)] []),
  (172357, RCert.primeFac [(11897, 1), (7153381804271708623, 1)] []),
  (172373, RCert.primeFac [(67, 1), (3527, 1), (360204582015512363, 1)] []),
  (172379, RCert.comp 223),
  (172399, RCert.primeFac [(85145264724744928430693, 1)] []),
  (172423, RCert.primeFac [(23, 1), (4799, 1), (336746341, 1), (2291394881, 1)] []),
  (172427, RCert.primeFac [(11, 1), (1301, 1), (2339, 1), (2544493562519669, 1)] []),
  (172429, RCert.comp 269),
  (172433, RCert.primeFac [(1181, 1), (15935779, 1), (4525937874173, 1)] []),
  (172483, RCert.comp 137),
  (172489, RCert.primeFac [(3847, 1), (22156014419377783589, 1)] []),
  (172493, RCert.comp 181),
  (172507, RCert.primeFac [(67, 1), (1102871893, 1), (1153731076151, 1)] []),
  (172517, RCert.primeFac [(20201, 1), (71887, 1), (58712636537393, 1)] []),
  (172519, RCert.primeFac [(407971, 1), (208994851840306703, 1)] []),
  (172547, RCert.comp 109),
  (172553, RCert.primeFac [(41, 1), (30977, 1), (50014109, 1), (1342827719, 1)] [])
]
lemma chunk4Range_ok : checkRangeAuto chunk4Known 172058 500 chunk4Certs = true := by decide +kernel
lemma reduced_chunk4 : ReducedDivisorRange 172058 172557 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk4Known chunk4Known_prime 500 172058 chunk4Certs chunk4Range_ok
    r hlo (by omega)

/-! ### Chunk 5: `r ∈ [172558, 173057]` (500 ints, 34 sparse certs, 217 Pratt steps) -/
def chunk5Bank : List PrimeStep :=
[
  PrimeStep.lucas 263 5 [(2, 1), (131, 1)],
  PrimeStep.lucas 373 2 [(2, 2), (3, 1), (31, 1)],
  PrimeStep.lucas 659 2 [(2, 1), (7, 1), (47, 1)],
  PrimeStep.lucas 491 2 [(2, 1), (5, 1), (7, 2)],
  PrimeStep.lucas 983 5 [(2, 1), (491, 1)],
  PrimeStep.lucas 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)],
  PrimeStep.lucas 1031 14 [(2, 1), (5, 1), (103, 1)],
  PrimeStep.lucas 2131 2 [(2, 1), (3, 1), (5, 1), (71, 1)],
  PrimeStep.lucas 2399 11 [(2, 1), (11, 1), (109, 1)],
  PrimeStep.lucas 461 2 [(2, 2), (5, 1), (23, 1)],
  PrimeStep.lucas 2767 3 [(2, 1), (3, 1), (461, 1)],
  PrimeStep.lucas 3821 3 [(2, 2), (5, 1), (191, 1)],
  PrimeStep.lucas 5171 2 [(2, 1), (5, 1), (11, 1), (47, 1)],
  PrimeStep.lucas 7351 6 [(2, 1), (3, 1), (5, 2), (7, 2)],
  PrimeStep.lucas 18217 7 [(2, 3), (3, 2), (11, 1), (23, 1)],
  PrimeStep.lucas 36563 2 [(2, 1), (101, 1), (181, 1)],
  PrimeStep.lucas 73127 5 [(2, 1), (36563, 1)],
  PrimeStep.lucas 251 6 [(2, 1), (5, 3)],
  PrimeStep.lucas 503 5 [(2, 1), (251, 1)],
  PrimeStep.lucas 97583 5 [(2, 1), (97, 1), (503, 1)],
  PrimeStep.lucas 60041 3 [(2, 3), (5, 1), (19, 1), (79, 1)],
  PrimeStep.lucas 480329 3 [(2, 3), (60041, 1)],
  PrimeStep.lucas 236407 3 [(2, 1), (3, 1), (31, 2), (41, 1)],
  PrimeStep.lucas 945629 2 [(2, 2), (236407, 1)],
  PrimeStep.lucas 853 2 [(2, 2), (3, 1), (71, 1)],
  PrimeStep.lucas 172307 2 [(2, 1), (101, 1), (853, 1)],
  PrimeStep.lucas 1033843 2 [(2, 1), (3, 1), (172307, 1)],
  PrimeStep.lucas 2362049 3 [(2, 6), (13, 1), (17, 1), (167, 1)],
  PrimeStep.lucas 4034689 11 [(2, 7), (3, 1), (7, 1), (19, 1), (79, 1)],
  PrimeStep.lucas 10529 3 [(2, 5), (7, 1), (47, 1)],
  PrimeStep.lucas 21059 2 [(2, 1), (10529, 1)],
  PrimeStep.lucas 10487383 5 [(2, 1), (3, 1), (83, 1), (21059, 1)],
  PrimeStep.lucas 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 28121761 7 [(2, 5), (3, 2), (5, 1), (59, 1), (331, 1)],
  PrimeStep.lucas 1951 3 [(2, 1), (3, 1), (5, 2), (13, 1)],
  PrimeStep.lucas 81943 5 [(2, 1), (3, 1), (7, 1), (1951, 1)],
  PrimeStep.lucas 4916581 2 [(2, 2), (3, 1), (5, 1), (81943, 1)],
  PrimeStep.lucas 29499487 19 [(2, 1), (3, 1), (4916581, 1)],
  PrimeStep.lucas 1069 6 [(2, 2), (3, 1), (89, 1)],
  PrimeStep.lucas 48502669 6 [(2, 2), (3, 1), (19, 1), (199, 1), (1069, 1)],
  PrimeStep.lucas 11317 2 [(2, 2), (3, 1), (23, 1), (41, 1)],
  PrimeStep.lucas 51333913 5 [(2, 3), (3, 4), (7, 1), (11317, 1)],
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 1109 2 [(2, 2), (277, 1)],
  PrimeStep.lucas 14066557 2 [(2, 2), (3, 1), (7, 1), (151, 1), (1109, 1)],
  PrimeStep.lucas 140665571 2 [(2, 1), (5, 1), (14066557, 1)],
  PrimeStep.lucas 174799 6 [(2, 1), (3, 4), (13, 1), (83, 1)],
  PrimeStep.lucas 164660659 2 [(2, 1), (3, 1), (157, 1), (174799, 1)],
  PrimeStep.lucas 757 2 [(2, 2), (3, 3), (7, 1)],
  PrimeStep.lucas 311 17 [(2, 1), (5, 1), (31, 1)],
  PrimeStep.lucas 21149 3 [(2, 2), (17, 1), (311, 1)],
  PrimeStep.lucas 192117517 5 [(2, 2), (3, 1), (757, 1), (21149, 1)],
  PrimeStep.lucas 1621 2 [(2, 2), (3, 4), (5, 1)],
  PrimeStep.lucas 366347 2 [(2, 1), (113, 1), (1621, 1)],
  PrimeStep.lucas 386862433 5 [(2, 5), (3, 1), (11, 1), (366347, 1)],
  PrimeStep.lucas 3001 14 [(2, 3), (3, 1), (5, 3)],
  PrimeStep.lucas 229 6 [(2, 2), (3, 1), (19, 1)],
  PrimeStep.lucas 5039 11 [(2, 1), (11, 1), (229, 1)],
  PrimeStep.lucas 816590107 2 [(2, 1), (3, 3), (3001, 1), (5039, 1)],
  PrimeStep.lucas 577 5 [(2, 6), (3, 2)],
  PrimeStep.lucas 3463 3 [(2, 1), (3, 1), (577, 1)],
  PrimeStep.lucas 34631 7 [(2, 1), (5, 1), (3463, 1)],
  PrimeStep.lucas 69263 5 [(2, 1), (34631, 1)],
  PrimeStep.lucas 1263080069 2 [(2, 2), (47, 1), (97, 1), (69263, 1)],
  PrimeStep.lucas 941 2 [(2, 2), (5, 1), (47, 1)],
  PrimeStep.lucas 1201 11 [(2, 4), (3, 1), (5, 2)],
  PrimeStep.lucas 1446580481 3 [(2, 8), (5, 1), (941, 1), (1201, 1)],
  PrimeStep.lucas 6781 2 [(2, 2), (3, 1), (5, 1), (113, 1)],
  PrimeStep.lucas 1423 3 [(2, 1), (3, 2), (79, 1)],
  PrimeStep.lucas 8539 2 [(2, 1), (3, 1), (1423, 1)],
  PrimeStep.lucas 34157 2 [(2, 2), (8539, 1)],
  PrimeStep.lucas 3242660639 7 [(2, 1), (7, 1), (6781, 1), (34157, 1)],
  PrimeStep.lucas 281 3 [(2, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 383 5 [(2, 1), (191, 1)],
  PrimeStep.lucas 1582703839 3 [(2, 1), (3, 2), (19, 1), (43, 1), (281, 1), (383, 1)],
  PrimeStep.lucas 6330815357 2 [(2, 2), (1582703839, 1)],
  PrimeStep.lucas 227 2 [(2, 1), (113, 1)],
  PrimeStep.lucas 4967 5 [(2, 1), (13, 1), (191, 1)],
  PrimeStep.lucas 38073723913 5 [(2, 3), (3, 2), (7, 1), (67, 1), (227, 1), (4967, 1)],
  PrimeStep.lucas 9941 2 [(2, 2), (5, 1), (7, 1), (71, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 84467 2 [(2, 1), (157, 1), (269, 1)],
  PrimeStep.lucas 105800492323 2 [(2, 1), (3, 2), (7, 1), (9941, 1), (84467, 1)],
  PrimeStep.lucas 13451 2 [(2, 1), (5, 2), (269, 1)],
  PrimeStep.lucas 26903 5 [(2, 1), (13451, 1)],
  PrimeStep.lucas 821 2 [(2, 2), (5, 1), (41, 1)],
  PrimeStep.lucas 41051 2 [(2, 1), (5, 2), (821, 1)],
  PrimeStep.lucas 4417580213 2 [(2, 2), (26903, 1), (41051, 1)],
  PrimeStep.lucas 159032887669 2 [(2, 2), (3, 2), (4417580213, 1)],
  PrimeStep.lucas 5552101 6 [(2, 2), (3, 2), (5, 2), (31, 1), (199, 1)],
  PrimeStep.lucas 214366619611 3 [(2, 1), (3, 3), (5, 1), (11, 1), (13, 1), (5552101, 1)],
  PrimeStep.lucas 20983 3 [(2, 1), (3, 1), (13, 1), (269, 1)],
  PrimeStep.lucas 2069 2 [(2, 2), (11, 1), (47, 1)],
  PrimeStep.lucas 360007 31 [(2, 1), (3, 1), (29, 1), (2069, 1)],
  PrimeStep.lucas 226620806431 3 [(2, 1), (3, 1), (5, 1), (20983, 1), (360007, 1)],
  PrimeStep.lucas 283 3 [(2, 1), (3, 1), (47, 1)],
  PrimeStep.lucas 16981 2 [(2, 2), (3, 1), (5, 1), (283, 1)],
  PrimeStep.lucas 4754681 6 [(2, 3), (5, 1), (7, 1), (16981, 1)],
  PrimeStep.lucas 262401335029 2 [(2, 2), (3, 3), (7, 1), (73, 1), (4754681, 1)],
  PrimeStep.lucas 10343 5 [(2, 1), (5171, 1)],
  PrimeStep.lucas 969180473 3 [(2, 3), (13, 1), (17, 1), (53, 1), (10343, 1)],
  PrimeStep.lucas 1302578555713 10 [(2, 6), (3, 1), (7, 1), (969180473, 1)],
  PrimeStep.lucas 2927 5 [(2, 1), (7, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 368803 2 [(2, 1), (3, 2), (7, 1), (2927, 1)],
  PrimeStep.lucas 1475213 2 [(2, 2), (368803, 1)],
  PrimeStep.lucas 505850537701 2 [(2, 2), (3, 3), (5, 2), (127, 1), (1475213, 1)],
  PrimeStep.lucas 5058505377011 2 [(2, 1), (5, 1), (505850537701, 1)],
  PrimeStep.lucas 3257 3 [(2, 3), (11, 1), (37, 1)],
  PrimeStep.lucas 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)],
  PrimeStep.lucas 3851213 2 [(2, 2), (23, 1), (41, 1), (1021, 1)],
  PrimeStep.lucas 13546872800281 11 [(2, 3), (3, 3), (5, 1), (3257, 1), (3851213, 1)],
  PrimeStep.lucas 3163 3 [(2, 1), (3, 1), (17, 1), (31, 1)],
  PrimeStep.lucas 876781699 3 [(2, 1), (3, 1), (13, 1), (17, 1), (67, 1), (71, 1), (139, 1)],
  PrimeStep.lucas 3507126797 2 [(2, 2), (876781699, 1)],
  PrimeStep.lucas 354977345885153 3 [(2, 5), (3163, 1), (3507126797, 1)],
  PrimeStep.lucas 1321 13 [(2, 3), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 11369 3 [(2, 3), (7, 2), (29, 1)],
  PrimeStep.lucas 22739 2 [(2, 1), (11369, 1)],
  PrimeStep.lucas 1315624489215089 3 [(2, 4), (13, 1), (29, 1), (53, 1), (137, 1), (1321, 1), (22739, 1)],
  PrimeStep.lucas 457 13 [(2, 3), (3, 1), (19, 1)],
  PrimeStep.lucas 2687 5 [(2, 1), (17, 1), (79, 1)],
  PrimeStep.lucas 150473 3 [(2, 3), (7, 1), (2687, 1)],
  PrimeStep.lucas 464961571 2 [(2, 1), (3, 1), (5, 1), (103, 1), (150473, 1)],
  PrimeStep.lucas 10229154563 2 [(2, 1), (11, 1), (464961571, 1)],
  PrimeStep.lucas 1664201614163597 2 [(2, 2), (89, 1), (457, 1), (10229154563, 1)],
  PrimeStep.lucas 439 15 [(2, 1), (3, 1), (73, 1)],
  PrimeStep.lucas 49477 11 [(2, 2), (3, 1), (7, 1), (19, 1), (31, 1)],
  PrimeStep.lucas 197909 2 [(2, 2), (49477, 1)],
  PrimeStep.lucas 7520543 5 [(2, 1), (19, 1), (197909, 1)],
  PrimeStep.lucas 67730010259 3 [(2, 1), (3, 1), (19, 1), (79, 1), (7520543, 1)],
  PrimeStep.lucas 654136439081423 5 [(2, 1), (11, 1), (439, 1), (67730010259, 1)],
  PrimeStep.lucas 3924818634488539 7 [(2, 1), (3, 1), (654136439081423, 1)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 66173 2 [(2, 2), (71, 1), (233, 1)],
  PrimeStep.lucas 132347 2 [(2, 1), (66173, 1)],
  PrimeStep.lucas 31233893 2 [(2, 2), (59, 1), (132347, 1)],
  PrimeStep.lucas 8620554469 2 [(2, 2), (3, 1), (23, 1), (31233893, 1)],
  PrimeStep.lucas 155169980443 2 [(2, 1), (3, 2), (8620554469, 1)],
  PrimeStep.lucas 36124192127052173 5 [(2, 2), (11, 2), (13, 1), (37, 1), (155169980443, 1)],
  PrimeStep.lucas 13859 2 [(2, 1), (13, 2), (41, 1)],
  PrimeStep.lucas 23059 3 [(2, 1), (3, 3), (7, 1), (61, 1)],
  PrimeStep.lucas 10949 2 [(2, 2), (7, 1), (17, 1), (23, 1)],
  PrimeStep.lucas 153287 5 [(2, 1), (7, 1), (10949, 1)],
  PrimeStep.lucas 1226297 3 [(2, 3), (153287, 1)],
  PrimeStep.lucas 331541877807973423 3 [(2, 1), (3, 2), (47, 1), (13859, 1), (23059, 1), (1226297, 1)],
  PrimeStep.lucas 506113 7 [(2, 8), (3, 1), (659, 1)],
  PrimeStep.lucas 303667801 14 [(2, 3), (3, 1), (5, 2), (506113, 1)],
  PrimeStep.lucas 1156366986209 3 [(2, 5), (7, 1), (17, 1), (303667801, 1)],
  PrimeStep.lucas 1503647119507286881 44 [(2, 5), (3, 3), (5, 1), (7, 1), (43, 1), (1156366986209, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 38153 3 [(2, 3), (19, 1), (251, 1)],
  PrimeStep.lucas 6742090974935801 3 [(2, 3), (5, 2), (11, 1), (23, 1), (43, 1), (241, 1), (337, 1), (38153, 1)],
  PrimeStep.lucas 27076237355342176817 3 [(2, 4), (251, 1), (6742090974935801, 1)],
  PrimeStep.lucas 1123 2 [(2, 1), (3, 1), (11, 1), (17, 1)],
  PrimeStep.lucas 953 3 [(2, 3), (7, 1), (17, 1)],
  PrimeStep.lucas 1907 2 [(2, 1), (953, 1)],
  PrimeStep.lucas 2699 2 [(2, 1), (19, 1), (71, 1)],
  PrimeStep.lucas 5399 7 [(2, 1), (2699, 1)],
  PrimeStep.lucas 4831 3 [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)],
  PrimeStep.lucas 1594075409 3 [(2, 4), (41, 1), (503, 1), (4831, 1)],
  PrimeStep.lucas 479210126614170929927 5 [(2, 1), (13, 1), (1123, 1), (1907, 1), (5399, 1), (1594075409, 1)],
  PrimeStep.lucas 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 317029 2 [(2, 2), (3, 1), (29, 1), (911, 1)],
  PrimeStep.lucas 3137 3 [(2, 6), (7, 2)],
  PrimeStep.lucas 81563 2 [(2, 1), (13, 1), (3137, 1)],
  PrimeStep.lucas 163127 5 [(2, 1), (81563, 1)],
  PrimeStep.lucas 82542263 5 [(2, 1), (11, 1), (23, 1), (163127, 1)],
  PrimeStep.lucas 1993790988445381806209 3 [(2, 7), (11, 1), (53, 1), (1021, 1), (317029, 1), (82542263, 1)],
  PrimeStep.lucas 409 21 [(2, 3), (3, 1), (17, 1)],
  PrimeStep.lucas 3761 3 [(2, 4), (5, 1), (47, 1)],
  PrimeStep.lucas 112831 12 [(2, 1), (3, 1), (5, 1), (3761, 1)],
  PrimeStep.lucas 1015253339 2 [(2, 1), (11, 1), (409, 1), (112831, 1)],
  PrimeStep.lucas 2030506679 11 [(2, 1), (1015253339, 1)],
  PrimeStep.lucas 367 6 [(2, 1), (3, 1), (61, 1)],
  PrimeStep.lucas 32297 3 [(2, 3), (11, 1), (367, 1)],
  PrimeStep.lucas 185836939 3 [(2, 1), (3, 1), (7, 1), (137, 1), (32297, 1)],
  PrimeStep.lucas 34193996777 3 [(2, 3), (23, 1), (185836939, 1)],
  PrimeStep.lucas 2082934165122089207491 2 [(2, 1), (3, 1), (5, 1), (2030506679, 1), (34193996777, 1)],
  PrimeStep.lucas 3067 2 [(2, 1), (3, 1), (7, 1), (73, 1)],
  PrimeStep.lucas 846493 2 [(2, 2), (3, 1), (23, 1), (3067, 1)],
  PrimeStep.lucas 2063 5 [(2, 1), (1031, 1)],
  PrimeStep.lucas 53639 11 [(2, 1), (13, 1), (2063, 1)],
  PrimeStep.lucas 1087 3 [(2, 1), (3, 1), (181, 1)],
  PrimeStep.lucas 358711 3 [(2, 1), (3, 1), (5, 1), (11, 1), (1087, 1)],
  PrimeStep.lucas 38481798659 2 [(2, 1), (53639, 1), (358711, 1)],
  PrimeStep.lucas 307854389273 3 [(2, 3), (38481798659, 1)],
  PrimeStep.lucas 615708778547 2 [(2, 1), (307854389273, 1)],
  PrimeStep.lucas 3721319241501101690941 6 [(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (846493, 1), (615708778547, 1)],
  PrimeStep.lucas 3455761 19 [(2, 4), (3, 1), (5, 1), (7, 1), (11, 2), (17, 1)],
  PrimeStep.lucas 1213 2 [(2, 2), (3, 1), (101, 1)],
  PrimeStep.lucas 55799 7 [(2, 1), (23, 1), (1213, 1)],
  PrimeStep.lucas 618141323 2 [(2, 1), (29, 1), (191, 1), (55799, 1)],
  PrimeStep.lucas 2166054757982968243 2 [(2, 1), (3, 1), (13, 2), (3455761, 1), (618141323, 1)],
  PrimeStep.lucas 7758808143094992246427 2 [(2, 1), (3, 2), (199, 1), (2166054757982968243, 1)],
  PrimeStep.lucas 4447 3 [(2, 1), (3, 2), (13, 1), (19, 1)],
  PrimeStep.lucas 9689 3 [(2, 3), (7, 1), (173, 1)],
  PrimeStep.lucas 607 3 [(2, 1), (3, 1), (101, 1)],
  PrimeStep.lucas 397 5 [(2, 2), (3, 2), (11, 1)],
  PrimeStep.lucas 2383 5 [(2, 1), (3, 1), (397, 1)],
  PrimeStep.lucas 49235320279 6 [(2, 1), (3, 2), (31, 1), (61, 1), (607, 1), (2383, 1)],
  PrimeStep.lucas 7781300364033518046677 2 [(2, 2), (7, 1), (131, 1), (4447, 1), (9689, 1), (49235320279, 1)],
  PrimeStep.lucas 1427 2 [(2, 1), (23, 1), (31, 1)],
  PrimeStep.lucas 2411 6 [(2, 1), (5, 1), (241, 1)],
  PrimeStep.lucas 21313 5 [(2, 6), (3, 2), (37, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 1281041 3 [(2, 4), (5, 1), (67, 1), (239, 1)],
  PrimeStep.lucas 40993313 3 [(2, 5), (1281041, 1)],
  PrimeStep.lucas 85548752865953804716781 2 [(2, 2), (5, 1), (1423, 1), (1427, 1), (2411, 1), (21313, 1), (40993313, 1)],
  PrimeStep.lucas 349 2 [(2, 2), (3, 1), (29, 1)],
  PrimeStep.lucas 3491 2 [(2, 1), (5, 1), (349, 1)],
  PrimeStep.lucas 8011 14 [(2, 1), (3, 2), (5, 1), (89, 1)],
  PrimeStep.lucas 683 5 [(2, 1), (11, 1), (31, 1)],
  PrimeStep.lucas 1367 5 [(2, 1), (683, 1)],
  PrimeStep.lucas 688969 11 [(2, 3), (3, 2), (7, 1), (1367, 1)],
  PrimeStep.lucas 13965641 3 [(2, 3), (5, 1), (13, 1), (107, 1), (251, 1)],
  PrimeStep.lucas 85570536680410091553823 3 [(2, 1), (3, 1), (53, 1), (3491, 1), (8011, 1), (688969, 1), (13965641, 1)]
]
lemma chunk5Bank_ok : checkBank chunk5Bank smallBaseKnown = true := by decide +kernel
def chunk5Known : List ℕ := bankPrimes chunk5Bank smallBaseKnown
lemma chunk5Known_prime : ∀ q ∈ chunk5Known, q.Prime :=
  checkBank_sound chunk5Bank smallBaseKnown smallBaseKnown_prime chunk5Bank_ok
def chunk5Certs : List (ℕ × RCert) :=
[
  (172573, RCert.primeFac [(23, 1), (137, 1), (27076237355342176817, 1)] []),
  (172583, RCert.primeFac [(2362049, 1), (36124192127052173, 1)] []),
  (172589, RCert.primeFac [(11, 1), (2131, 1), (2767, 1), (1315624489215089, 1)] []),
  (172597, RCert.primeFac [(480329, 1), (140665571, 1), (1263080069, 1)] []),
  (172603, RCert.primeFac [(11, 1), (7758808143094992246427, 1)] []),
  (172609, RCert.comp 101),
  (172619, RCert.primeFac [(23, 1), (945629, 1), (3924818634488539, 1)] []),
  (172633, RCert.primeFac [(11, 2), (659, 1), (28121761, 1), (38073723913, 1)] []),
  (172657, RCert.primeFac [(41, 1), (2082934165122089207491, 1)] []),
  (172673, RCert.primeFac [(2399, 1), (3821, 1), (48502669, 1), (192117517, 1)] []),
  (172687, RCert.primeFac [(51333913, 1), (1664201614163597, 1)] []),
  (172699, RCert.comp 373),
  (172709, RCert.primeFac [(18217, 1), (1446580481, 1), (3242660639, 1)] []),
  (172759, RCert.primeFac [(1031, 1), (386862433, 1), (214366619611, 1)] []),
  (172769, RCert.comp 197),
  (172787, RCert.primeFac [(11, 1), (5171, 1), (1503647119507286881, 1)] []),
  (172807, RCert.primeFac [(85548752865953804716781, 1)] []),
  (172829, RCert.primeFac [(85570536680410091553823, 1)] []),
  (172847, RCert.comp 127),
  (172849, RCert.primeFac [(23, 1), (3721319241501101690941, 1)] []),
  (172853, RCert.primeFac [(11, 1), (7781300364033518046677, 1)] []),
  (172867, RCert.primeFac [(11, 1), (7351, 1), (4034689, 1), (262401335029, 1)] []),
  (172877, RCert.primeFac [(991, 1), (816590107, 1), (105800492323, 1)] []),
  (172883, RCert.primeFac [(23, 1), (10487383, 1), (354977345885153, 1)] []),
  (172933, RCert.primeFac [(11, 1), (127, 1), (373, 1), (1033843, 1), (159032887669, 1)] []),
  (172967, RCert.comp 269),
  (172969, RCert.primeFac [(53, 1), (73127, 1), (97583, 1), (226620806431, 1)] []),
  (172973, RCert.primeFac [(263, 1), (983, 1), (331541877807973423, 1)] []),
  (172987, RCert.primeFac [(23, 1), (97, 1), (29499487, 1), (1302578555713, 1)] []),
  (172993, RCert.primeFac [(43, 1), (1993790988445381806209, 1)] []),
  (173003, RCert.comp 113),
  (173023, RCert.primeFac [(6330815357, 1), (13546872800281, 1)] []),
  (173039, RCert.primeFac [(179, 1), (479210126614170929927, 1)] []),
  (173053, RCert.primeFac [(103, 1), (164660659, 1), (5058505377011, 1)] [])
]
lemma chunk5Range_ok : checkRangeAuto chunk5Known 172558 500 chunk5Certs = true := by decide +kernel
lemma reduced_chunk5 : ReducedDivisorRange 172558 173057 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk5Known chunk5Known_prime 500 172558 chunk5Certs chunk5Range_ok
    r hlo (by omega)

/-! ### Chunk 6: `r ∈ [173058, 173557]` (500 ints, 39 sparse certs, 189 Pratt steps) -/
def chunk6Bank : List PrimeStep :=
[
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 491 2 [(2, 1), (5, 1), (7, 2)],
  PrimeStep.lucas 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)],
  PrimeStep.lucas 593 3 [(2, 4), (37, 1)],
  PrimeStep.lucas 751 3 [(2, 1), (3, 1), (5, 3)],
  PrimeStep.lucas 769 11 [(2, 8), (3, 1)],
  PrimeStep.lucas 1237 2 [(2, 2), (3, 1), (103, 1)],
  PrimeStep.lucas 1747 2 [(2, 1), (3, 2), (97, 1)],
  PrimeStep.lucas 2089 7 [(2, 3), (3, 2), (29, 1)],
  PrimeStep.lucas 2677 2 [(2, 2), (3, 1), (223, 1)],
  PrimeStep.lucas 3673 5 [(2, 3), (3, 3), (17, 1)],
  PrimeStep.lucas 9157 6 [(2, 2), (3, 1), (7, 1), (109, 1)],
  PrimeStep.lucas 293 2 [(2, 2), (73, 1)],
  PrimeStep.lucas 9377 3 [(2, 5), (293, 1)],
  PrimeStep.lucas 18773 2 [(2, 2), (13, 1), (19, 2)],
  PrimeStep.lucas 35153 3 [(2, 4), (13, 3)],
  PrimeStep.lucas 523 2 [(2, 1), (3, 2), (29, 1)],
  PrimeStep.lucas 20921 3 [(2, 3), (5, 1), (523, 1)],
  PrimeStep.lucas 41843 2 [(2, 1), (20921, 1)],
  PrimeStep.lucas 115837 11 [(2, 2), (3, 1), (7, 2), (197, 1)],
  PrimeStep.lucas 118423 3 [(2, 1), (3, 4), (17, 1), (43, 1)],
  PrimeStep.lucas 6073 10 [(2, 3), (3, 1), (11, 1), (23, 1)],
  PrimeStep.lucas 145753 7 [(2, 3), (3, 1), (6073, 1)],
  PrimeStep.lucas 173431 13 [(2, 1), (3, 2), (5, 1), (41, 1), (47, 1)],
  PrimeStep.lucas 3137 3 [(2, 6), (7, 2)],
  PrimeStep.lucas 357619 2 [(2, 1), (3, 1), (19, 1), (3137, 1)],
  PrimeStep.lucas 8269 2 [(2, 2), (3, 1), (13, 1), (53, 1)],
  PrimeStep.lucas 694597 2 [(2, 2), (3, 1), (7, 1), (8269, 1)],
  PrimeStep.lucas 1187 2 [(2, 1), (593, 1)],
  PrimeStep.lucas 23741 2 [(2, 2), (5, 1), (1187, 1)],
  PrimeStep.lucas 189929 3 [(2, 3), (23741, 1)],
  PrimeStep.lucas 379859 2 [(2, 1), (189929, 1)],
  PrimeStep.lucas 759719 7 [(2, 1), (379859, 1)],
  PrimeStep.lucas 367 6 [(2, 1), (3, 1), (61, 1)],
  PrimeStep.lucas 2203 5 [(2, 1), (3, 1), (367, 1)],
  PrimeStep.lucas 1189621 2 [(2, 2), (3, 3), (5, 1), (2203, 1)],
  PrimeStep.lucas 674501 2 [(2, 2), (5, 3), (19, 1), (71, 1)],
  PrimeStep.lucas 1349003 2 [(2, 1), (674501, 1)],
  PrimeStep.lucas 1201 11 [(2, 4), (3, 1), (5, 2)],
  PrimeStep.lucas 12011 2 [(2, 1), (5, 1), (1201, 1)],
  PrimeStep.lucas 1513387 3 [(2, 1), (3, 2), (7, 1), (12011, 1)],
  PrimeStep.lucas 1063 3 [(2, 1), (3, 2), (59, 1)],
  PrimeStep.lucas 31891 2 [(2, 1), (3, 1), (5, 1), (1063, 1)],
  PrimeStep.lucas 318911 13 [(2, 1), (5, 1), (31891, 1)],
  PrimeStep.lucas 1913467 5 [(2, 1), (3, 1), (318911, 1)],
  PrimeStep.lucas 787 2 [(2, 1), (3, 1), (131, 1)],
  PrimeStep.lucas 2273 3 [(2, 5), (71, 1)],
  PrimeStep.lucas 3577703 5 [(2, 1), (787, 1), (2273, 1)],
  PrimeStep.lucas 1171 2 [(2, 1), (3, 2), (5, 1), (13, 1)],
  PrimeStep.lucas 25763 5 [(2, 1), (11, 1), (1171, 1)],
  PrimeStep.lucas 3709873 5 [(2, 4), (3, 2), (25763, 1)],
  PrimeStep.lucas 227977 5 [(2, 3), (3, 1), (7, 1), (23, 1), (59, 1)],
  PrimeStep.lucas 6839311 3 [(2, 1), (3, 1), (5, 1), (227977, 1)],
  PrimeStep.lucas 3931 2 [(2, 1), (3, 1), (5, 1), (131, 1)],
  PrimeStep.lucas 9552331 2 [(2, 1), (3, 5), (5, 1), (3931, 1)],
  PrimeStep.lucas 227 2 [(2, 1), (113, 1)],
  PrimeStep.lucas 659 2 [(2, 1), (7, 1), (47, 1)],
  PrimeStep.lucas 1319 13 [(2, 1), (659, 1)],
  PrimeStep.lucas 4790609 3 [(2, 4), (227, 1), (1319, 1)],
  PrimeStep.lucas 9581219 2 [(2, 1), (4790609, 1)],
  PrimeStep.lucas 1295867 2 [(2, 1), (11, 1), (13, 1), (23, 1), (197, 1)],
  PrimeStep.lucas 62201617 5 [(2, 4), (3, 1), (1295867, 1)],
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 1663 3 [(2, 1), (3, 1), (277, 1)],
  PrimeStep.lucas 104489617 5 [(2, 4), (3, 1), (7, 1), (11, 1), (17, 1), (1663, 1)],
  PrimeStep.lucas 1301 2 [(2, 2), (5, 2), (13, 1)],
  PrimeStep.lucas 173667889 7 [(2, 4), (3, 4), (103, 1), (1301, 1)],
  PrimeStep.lucas 307 5 [(2, 1), (3, 2), (17, 1)],
  PrimeStep.lucas 16103 5 [(2, 1), (83, 1), (97, 1)],
  PrimeStep.lucas 177970357 2 [(2, 2), (3, 2), (307, 1), (16103, 1)],
  PrimeStep.lucas 7541 2 [(2, 2), (5, 1), (13, 1), (29, 1)],
  PrimeStep.lucas 7706903 5 [(2, 1), (7, 1), (73, 1), (7541, 1)],
  PrimeStep.lucas 570310823 5 [(2, 1), (37, 1), (7706903, 1)],
  PrimeStep.lucas 140593 7 [(2, 4), (3, 1), (29, 1), (101, 1)],
  PrimeStep.lucas 4524845113 5 [(2, 3), (3, 3), (149, 1), (140593, 1)],
  PrimeStep.lucas 263 5 [(2, 1), (131, 1)],
  PrimeStep.lucas 1531 2 [(2, 1), (3, 2), (5, 1), (17, 1)],
  PrimeStep.lucas 16741 6 [(2, 2), (3, 3), (5, 1), (31, 1)],
  PrimeStep.lucas 40444883239 3 [(2, 1), (3, 1), (263, 1), (1531, 1), (16741, 1)],
  PrimeStep.lucas 311 17 [(2, 1), (5, 1), (31, 1)],
  PrimeStep.lucas 89101 2 [(2, 2), (3, 4), (5, 2), (11, 1)],
  PrimeStep.lucas 534607 3 [(2, 1), (3, 1), (89101, 1)],
  PrimeStep.lucas 73155621881 6 [(2, 3), (5, 1), (11, 1), (311, 1), (534607, 1)],
  PrimeStep.lucas 487 3 [(2, 1), (3, 5)],
  PrimeStep.lucas 1949 2 [(2, 2), (487, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 2411 6 [(2, 1), (5, 1), (241, 1)],
  PrimeStep.lucas 209595935557 6 [(2, 2), (3, 3), (7, 1), (59, 1), (1949, 1), (2411, 1)],
  PrimeStep.lucas 8209 7 [(2, 4), (3, 3), (19, 1)],
  PrimeStep.lucas 281 3 [(2, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 7307 2 [(2, 1), (13, 1), (281, 1)],
  PrimeStep.lucas 350737 5 [(2, 4), (3, 1), (7307, 1)],
  PrimeStep.lucas 380054404357 2 [(2, 2), (3, 1), (11, 1), (8209, 1), (350737, 1)],
  PrimeStep.lucas 2897 3 [(2, 4), (181, 1)],
  PrimeStep.lucas 3613 2 [(2, 2), (3, 1), (7, 1), (43, 1)],
  PrimeStep.lucas 36131 2 [(2, 1), (5, 1), (3613, 1)],
  PrimeStep.lucas 628029043 2 [(2, 1), (3, 1), (2897, 1), (36131, 1)],
  PrimeStep.lucas 138166389461 2 [(2, 2), (5, 1), (11, 1), (628029043, 1)],
  PrimeStep.lucas 828998336767 3 [(2, 1), (3, 1), (138166389461, 1)],
  PrimeStep.lucas 12923 2 [(2, 1), (7, 1), (13, 1), (71, 1)],
  PrimeStep.lucas 3671 13 [(2, 1), (5, 1), (367, 1)],
  PrimeStep.lucas 44053 2 [(2, 2), (3, 1), (3671, 1)],
  PrimeStep.lucas 4229089 11 [(2, 5), (3, 1), (44053, 1)],
  PrimeStep.lucas 983745308647 5 [(2, 1), (3, 2), (12923, 1), (4229089, 1)],
  PrimeStep.lucas 457 13 [(2, 3), (3, 1), (19, 1)],
  PrimeStep.lucas 2550857 3 [(2, 3), (7, 1), (11, 1), (41, 1), (101, 1)],
  PrimeStep.lucas 2331483299 2 [(2, 1), (457, 1), (2550857, 1)],
  PrimeStep.lucas 9792229855801 29 [(2, 3), (3, 1), (5, 2), (7, 1), (2331483299, 1)],
  PrimeStep.lucas 433 5 [(2, 4), (3, 3)],
  PrimeStep.lucas 36373 2 [(2, 2), (3, 1), (7, 1), (433, 1)],
  PrimeStep.lucas 1381 2 [(2, 2), (3, 1), (5, 1), (23, 1)],
  PrimeStep.lucas 24859 2 [(2, 1), (3, 2), (1381, 1)],
  PrimeStep.lucas 19638611 2 [(2, 1), (5, 1), (79, 1), (24859, 1)],
  PrimeStep.lucas 72860150186107 3 [(2, 1), (3, 1), (17, 1), (36373, 1), (19638611, 1)],
  PrimeStep.lucas 971 6 [(2, 1), (5, 1), (97, 1)],
  PrimeStep.lucas 4853059 2 [(2, 1), (3, 1), (7, 2), (17, 1), (971, 1)],
  PrimeStep.lucas 5969262571 2 [(2, 1), (3, 1), (5, 1), (41, 1), (4853059, 1)],
  PrimeStep.lucas 2423520603827 2 [(2, 1), (7, 1), (29, 1), (5969262571, 1)],
  PrimeStep.lucas 470162997142439 17 [(2, 1), (97, 1), (2423520603827, 1)],
  PrimeStep.lucas 262651 2 [(2, 1), (3, 1), (5, 2), (17, 1), (103, 1)],
  PrimeStep.lucas 251 6 [(2, 1), (5, 3)],
  PrimeStep.lucas 108165439 6 [(2, 1), (3, 2), (89, 1), (251, 1), (269, 1)],
  PrimeStep.lucas 6273595463 5 [(2, 1), (29, 1), (108165439, 1)],
  PrimeStep.lucas 3295532243904827 2 [(2, 1), (262651, 1), (6273595463, 1)],
  PrimeStep.lucas 1429 6 [(2, 2), (3, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 1777 5 [(2, 4), (3, 1), (37, 1)],
  PrimeStep.lucas 7109 2 [(2, 2), (1777, 1)],
  PrimeStep.lucas 341233 10 [(2, 4), (3, 1), (7109, 1)],
  PrimeStep.lucas 58692077 2 [(2, 2), (43, 1), (341233, 1)],
  PrimeStep.lucas 5794645872299971 2 [(2, 1), (3, 1), (5, 1), (7, 2), (47, 1), (1429, 1), (58692077, 1)],
  PrimeStep.lucas 124753 5 [(2, 4), (3, 1), (23, 1), (113, 1)],
  PrimeStep.lucas 1091 2 [(2, 1), (5, 1), (109, 1)],
  PrimeStep.lucas 6547 2 [(2, 1), (3, 1), (1091, 1)],
  PrimeStep.lucas 183317 2 [(2, 2), (7, 1), (6547, 1)],
  PrimeStep.lucas 11284421249244431 7 [(2, 1), (5, 1), (7, 2), (19, 1), (53, 1), (124753, 1), (183317, 1)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 467 2 [(2, 1), (233, 1)],
  PrimeStep.lucas 3136373 2 [(2, 2), (23, 1), (73, 1), (467, 1)],
  PrimeStep.lucas 37636477 2 [(2, 2), (3, 1), (3136373, 1)],
  PrimeStep.lucas 379 2 [(2, 1), (3, 3), (7, 1)],
  PrimeStep.lucas 383 5 [(2, 1), (191, 1)],
  PrimeStep.lucas 271 6 [(2, 1), (3, 3), (5, 1)],
  PrimeStep.lucas 3253 2 [(2, 2), (3, 1), (271, 1)],
  PrimeStep.lucas 2833174327 3 [(2, 1), (3, 1), (379, 1), (383, 1), (3253, 1)],
  PrimeStep.lucas 426522801580503917 2 [(2, 2), (37636477, 1), (2833174327, 1)],
  PrimeStep.lucas 9463 3 [(2, 1), (3, 1), (19, 1), (83, 1)],
  PrimeStep.lucas 1607 5 [(2, 1), (11, 1), (73, 1)],
  PrimeStep.lucas 78759071 19 [(2, 1), (5, 1), (13, 2), (29, 1), (1607, 1)],
  PrimeStep.lucas 157518143 5 [(2, 1), (78759071, 1)],
  PrimeStep.lucas 24572830309 2 [(2, 2), (3, 1), (13, 1), (157518143, 1)],
  PrimeStep.lucas 16277288524984691 2 [(2, 1), (5, 1), (7, 1), (9463, 1), (24572830309, 1)],
  PrimeStep.lucas 2734584472197428089 11 [(2, 3), (3, 1), (7, 1), (16277288524984691, 1)],
  PrimeStep.lucas 5003 2 [(2, 1), (41, 1), (61, 1)],
  PrimeStep.lucas 330199 3 [(2, 1), (3, 1), (11, 1), (5003, 1)],
  PrimeStep.lucas 509 2 [(2, 2), (127, 1)],
  PrimeStep.lucas 4073 3 [(2, 3), (509, 1)],
  PrimeStep.lucas 47057 3 [(2, 4), (17, 1), (173, 1)],
  PrimeStep.lucas 78965222333 2 [(2, 2), (103, 1), (4073, 1), (47057, 1)],
  PrimeStep.lucas 157930444667 2 [(2, 1), (78965222333, 1)],
  PrimeStep.lucas 104296949797197467 2 [(2, 1), (330199, 1), (157930444667, 1)],
  PrimeStep.lucas 41301592119690196933 5 [(2, 2), (3, 2), (11, 1), (104296949797197467, 1)],
  PrimeStep.lucas 809 3 [(2, 3), (101, 1)],
  PrimeStep.lucas 283 3 [(2, 1), (3, 1), (47, 1)],
  PrimeStep.lucas 1447 3 [(2, 1), (3, 1), (241, 1)],
  PrimeStep.lucas 49199 13 [(2, 1), (17, 1), (1447, 1)],
  PrimeStep.lucas 590389 2 [(2, 2), (3, 1), (49199, 1)],
  PrimeStep.lucas 9022324699 2 [(2, 1), (3, 3), (283, 1), (590389, 1)],
  PrimeStep.lucas 1102167185229841 14 [(2, 4), (3, 1), (5, 1), (509, 1), (9022324699, 1)],
  PrimeStep.lucas 884520026828133838049 3 [(2, 5), (31, 1), (809, 1), (1102167185229841, 1)],
  PrimeStep.lucas 691 3 [(2, 1), (3, 1), (5, 1), (23, 1)],
  PrimeStep.lucas 9886829 2 [(2, 2), (7, 2), (73, 1), (691, 1)],
  PrimeStep.lucas 19773659 2 [(2, 1), (9886829, 1)],
  PrimeStep.lucas 11270985631 12 [(2, 1), (3, 1), (5, 1), (19, 1), (19773659, 1)],
  PrimeStep.lucas 30223 3 [(2, 1), (3, 2), (23, 1), (73, 1)],
  PrimeStep.lucas 82085669 2 [(2, 2), (7, 1), (97, 1), (30223, 1)],
  PrimeStep.lucas 58609167667 5 [(2, 1), (3, 1), (7, 1), (17, 1), (82085669, 1)],
  PrimeStep.lucas 85875801260551483074011 2 [(2, 1), (5, 1), (13, 1), (11270985631, 1), (58609167667, 1)],
  PrimeStep.lucas 643 11 [(2, 1), (3, 1), (107, 1)],
  PrimeStep.lucas 1373 2 [(2, 2), (7, 3)],
  PrimeStep.lucas 9491 2 [(2, 1), (5, 1), (13, 1), (73, 1)],
  PrimeStep.lucas 1973 2 [(2, 2), (17, 1), (29, 1)],
  PrimeStep.lucas 891797 2 [(2, 2), (113, 1), (1973, 1)],
  PrimeStep.lucas 86004809821643011157041 11 [(2, 4), (3, 1), (5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (643, 1), (1373, 1), (9491, 1), (891797, 1)],
  PrimeStep.lucas 2221 2 [(2, 2), (3, 1), (5, 1), (37, 1)],
  PrimeStep.lucas 21943 5 [(2, 1), (3, 2), (23, 1), (53, 1)],
  PrimeStep.lucas 62191 3 [(2, 1), (3, 2), (5, 1), (691, 1)],
  PrimeStep.lucas 86084247833945920815521 3 [(2, 5), (5, 1), (11, 1), (43, 1), (53, 1), (73, 1), (97, 1), (2221, 1), (21943, 1), (62191, 1)]
]
lemma chunk6Bank_ok : checkBank chunk6Bank smallBaseKnown = true := by decide +kernel
def chunk6Known : List ℕ := bankPrimes chunk6Bank smallBaseKnown
lemma chunk6Known_prime : ∀ q ∈ chunk6Known, q.Prime :=
  checkBank_sound chunk6Bank smallBaseKnown smallBaseKnown_prime chunk6Bank_ok
def chunk6Certs : List (ℕ × RCert) :=
[
  (173059, RCert.primeFac [(97, 1), (884520026828133838049, 1)] []),
  (173093, RCert.comp 179),
  (173099, RCert.primeFac [(59, 1), (137, 1), (145753, 1), (72860150186107, 1)] []),
  (173113, RCert.comp 331),
  (173119, RCert.comp 233),
  (173137, RCert.primeFac [(85875801260551483074011, 1)] []),
  (173149, RCert.primeFac [(41, 1), (35153, 1), (104489617, 1), (570310823, 1)] []),
  (173177, RCert.primeFac [(67, 1), (115837, 1), (62201617, 1), (177970357, 1)] []),
  (173183, RCert.primeFac [(11, 1), (127, 1), (223, 1), (491, 1), (571, 1), (983745308647, 1)] []),
  (173189, RCert.primeFac [(769, 1), (173431, 1), (3709873, 1), (173667889, 1)] []),
  (173203, RCert.comp 379),
  (173207, RCert.primeFac [(53, 1), (593, 1), (2734584472197428089, 1)] []),
  (173219, RCert.primeFac [(11, 1), (59, 1), (9157, 1), (357619, 1), (40444883239, 1)] []),
  (173227, RCert.comp 311),
  (173233, RCert.comp 107),
  (173249, RCert.primeFac [(11, 1), (1349003, 1), (5794645872299971, 1)] []),
  (173263, RCert.primeFac [(11, 2), (23, 1), (9377, 1), (3295532243904827, 1)] []),
  (173267, RCert.primeFac [(86004809821643011157041, 1)] []),
  (173269, RCert.comp 163),
  (173273, RCert.primeFac [(1237, 1), (759719, 1), (9552331, 1), (9581219, 1)] []),
  (173287, RCert.comp 149),
  (173297, RCert.primeFac [(23, 2), (18773, 1), (118423, 1), (73155621881, 1)] []),
  (173317, RCert.comp 263),
  (173323, RCert.comp 353),
  (173347, RCert.primeFac [(86084247833945920815521, 1)] []),
  (173353, RCert.comp 229),
  (173357, RCert.primeFac [(109, 1), (1747, 1), (1189621, 1), (380054404357, 1)] []),
  (173359, RCert.primeFac [(11, 2), (1513387, 1), (470162997142439, 1)] []),
  (173399, RCert.comp 317),
  (173429, RCert.primeFac [(269, 1), (751, 1), (426522801580503917, 1)] []),
  (173473, RCert.primeFac [(43, 1), (107, 1), (1913467, 1), (9792229855801, 1)] []),
  (173479, RCert.comp 283),
  (173483, RCert.primeFac [(11, 1), (694597, 1), (11284421249244431, 1)] []),
  (173497, RCert.primeFac [(2677, 1), (3673, 1), (41843, 1), (209595935557, 1)] []),
  (173513, RCert.comp 167),
  (173539, RCert.primeFac [(23, 1), (4524845113, 1), (828998336767, 1)] []),
  (173543, RCert.primeFac [(2089, 1), (41301592119690196933, 1)] []),
  (173549, RCert.primeFac [(11, 1), (337, 1), (769, 1), (1237, 1), (3577703, 1), (6839311, 1)] []),
  (173557, RCert.comp 197)
]
lemma chunk6Range_ok : checkRangeAuto chunk6Known 173058 500 chunk6Certs = true := by decide +kernel
lemma reduced_chunk6 : ReducedDivisorRange 173058 173557 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk6Known chunk6Known_prime 500 173058 chunk6Certs chunk6Range_ok
    r hlo (by omega)

/-! ### Chunk 7: `r ∈ [173558, 174057]` (500 ints, 34 sparse certs, 178 Pratt steps) -/
def chunk7Bank : List PrimeStep :=
[
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 401 3 [(2, 4), (5, 2)],
  PrimeStep.lucas 449 3 [(2, 6), (7, 1)],
  PrimeStep.lucas 569 3 [(2, 3), (71, 1)],
  PrimeStep.lucas 1201 11 [(2, 4), (3, 1), (5, 2)],
  PrimeStep.lucas 1459 3 [(2, 1), (3, 6)],
  PrimeStep.lucas 2011 3 [(2, 1), (3, 1), (5, 1), (67, 1)],
  PrimeStep.lucas 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 2111 7 [(2, 1), (5, 1), (211, 1)],
  PrimeStep.lucas 2297 5 [(2, 3), (7, 1), (41, 1)],
  PrimeStep.lucas 2713 5 [(2, 3), (3, 1), (113, 1)],
  PrimeStep.lucas 3121 7 [(2, 4), (3, 1), (5, 1), (13, 1)],
  PrimeStep.lucas 919 7 [(2, 1), (3, 3), (17, 1)],
  PrimeStep.lucas 3677 2 [(2, 2), (919, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 5393 3 [(2, 4), (337, 1)],
  PrimeStep.lucas 809 3 [(2, 3), (101, 1)],
  PrimeStep.lucas 6473 3 [(2, 3), (809, 1)],
  PrimeStep.lucas 6491 2 [(2, 1), (5, 1), (11, 1), (59, 1)],
  PrimeStep.lucas 13177 5 [(2, 3), (3, 3), (61, 1)],
  PrimeStep.lucas 4261 2 [(2, 2), (3, 1), (5, 1), (71, 1)],
  PrimeStep.lucas 51133 2 [(2, 2), (3, 1), (4261, 1)],
  PrimeStep.lucas 79609 14 [(2, 3), (3, 1), (31, 1), (107, 1)],
  PrimeStep.lucas 619 2 [(2, 1), (3, 1), (103, 1)],
  PrimeStep.lucas 95327 5 [(2, 1), (7, 1), (11, 1), (619, 1)],
  PrimeStep.lucas 1277 2 [(2, 2), (11, 1), (29, 1)],
  PrimeStep.lucas 355007 5 [(2, 1), (139, 1), (1277, 1)],
  PrimeStep.lucas 685459 2 [(2, 1), (3, 2), (113, 1), (337, 1)],
  PrimeStep.lucas 190837 5 [(2, 2), (3, 4), (19, 1), (31, 1)],
  PrimeStep.lucas 763349 2 [(2, 2), (190837, 1)],
  PrimeStep.lucas 3469387 3 [(2, 1), (3, 1), (29, 1), (127, 1), (157, 1)],
  PrimeStep.lucas 87691 7 [(2, 1), (3, 1), (5, 1), (37, 1), (79, 1)],
  PrimeStep.lucas 7716809 3 [(2, 3), (11, 1), (87691, 1)],
  PrimeStep.lucas 37879 7 [(2, 1), (3, 1), (59, 1), (107, 1)],
  PrimeStep.lucas 30227443 3 [(2, 1), (3, 1), (7, 1), (19, 1), (37879, 1)],
  PrimeStep.lucas 1289 6 [(2, 3), (7, 1), (23, 1)],
  PrimeStep.lucas 74728487 5 [(2, 1), (7, 1), (41, 1), (101, 1), (1289, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 2333 2 [(2, 2), (11, 1), (53, 1)],
  PrimeStep.lucas 13999 3 [(2, 1), (3, 1), (2333, 1)],
  PrimeStep.lucas 86989787 5 [(2, 1), (13, 1), (239, 1), (13999, 1)],
  PrimeStep.lucas 641 3 [(2, 7), (5, 1)],
  PrimeStep.lucas 1283 2 [(2, 1), (641, 1)],
  PrimeStep.lucas 211633417 10 [(2, 3), (3, 2), (29, 1), (79, 1), (1283, 1)],
  PrimeStep.lucas 54521 3 [(2, 3), (5, 1), (29, 1), (47, 1)],
  PrimeStep.lucas 327127 13 [(2, 1), (3, 1), (54521, 1)],
  PrimeStep.lucas 3271271 11 [(2, 1), (5, 1), (327127, 1)],
  PrimeStep.lucas 333669643 3 [(2, 1), (3, 1), (17, 1), (3271271, 1)],
  PrimeStep.lucas 47161 17 [(2, 3), (3, 2), (5, 1), (131, 1)],
  PrimeStep.lucas 3728548661 2 [(2, 2), (5, 1), (59, 1), (67, 1), (47161, 1)],
  PrimeStep.lucas 271 6 [(2, 1), (3, 3), (5, 1)],
  PrimeStep.lucas 3253 2 [(2, 2), (3, 1), (271, 1)],
  PrimeStep.lucas 204939001 13 [(2, 3), (3, 2), (5, 3), (7, 1), (3253, 1)],
  PrimeStep.lucas 2049390011 6 [(2, 1), (5, 1), (204939001, 1)],
  PrimeStep.lucas 16395120089 3 [(2, 3), (2049390011, 1)],
  PrimeStep.lucas 2339 2 [(2, 1), (7, 1), (167, 1)],
  PrimeStep.lucas 2221 2 [(2, 2), (3, 1), (5, 1), (37, 1)],
  PrimeStep.lucas 13327 3 [(2, 1), (3, 1), (2221, 1)],
  PrimeStep.lucas 256107944249 3 [(2, 3), (13, 1), (79, 1), (2339, 1), (13327, 1)],
  PrimeStep.lucas 311 17 [(2, 1), (5, 1), (31, 1)],
  PrimeStep.lucas 136841 3 [(2, 3), (5, 1), (11, 1), (311, 1)],
  PrimeStep.lucas 1323526153 5 [(2, 3), (3, 1), (13, 1), (31, 1), (136841, 1)],
  PrimeStep.lucas 267352282907 2 [(2, 1), (101, 1), (1323526153, 1)],
  PrimeStep.lucas 6323 2 [(2, 1), (29, 1), (109, 1)],
  PrimeStep.lucas 11356109 2 [(2, 2), (449, 1), (6323, 1)],
  PrimeStep.lucas 681366541 2 [(2, 2), (3, 1), (5, 1), (11356109, 1)],
  PrimeStep.lucas 337957804337 3 [(2, 4), (31, 1), (681366541, 1)],
  PrimeStep.lucas 29581 10 [(2, 2), (3, 1), (5, 1), (17, 1), (29, 1)],
  PrimeStep.lucas 2034421679249 3 [(2, 4), (7, 1), (167, 1), (3677, 1), (29581, 1)],
  PrimeStep.lucas 4019 2 [(2, 1), (7, 2), (41, 1)],
  PrimeStep.lucas 8039 11 [(2, 1), (4019, 1)],
  PrimeStep.lucas 65710787 5 [(2, 1), (61, 1), (67, 1), (8039, 1)],
  PrimeStep.lucas 17479069343 5 [(2, 1), (7, 1), (19, 1), (65710787, 1)],
  PrimeStep.lucas 3705562700717 2 [(2, 2), (53, 1), (17479069343, 1)],
  PrimeStep.lucas 283 3 [(2, 1), (3, 1), (47, 1)],
  PrimeStep.lucas 1699 3 [(2, 1), (3, 1), (283, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 5303 5 [(2, 1), (11, 1), (241, 1)],
  PrimeStep.lucas 540907 3 [(2, 1), (3, 1), (17, 1), (5303, 1)],
  PrimeStep.lucas 7124095697737 11 [(2, 3), (3, 1), (17, 1), (19, 1), (1699, 1), (540907, 1)],
  PrimeStep.lucas 419 2 [(2, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 839 11 [(2, 1), (419, 1)],
  PrimeStep.lucas 3001 14 [(2, 3), (3, 1), (5, 3)],
  PrimeStep.lucas 4027 3 [(2, 1), (3, 1), (11, 1), (61, 1)],
  PrimeStep.lucas 112757 2 [(2, 2), (7, 1), (4027, 1)],
  PrimeStep.lucas 45992443483927 3 [(2, 1), (3, 4), (839, 1), (3001, 1), (112757, 1)],
  PrimeStep.lucas 443 2 [(2, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 11519 7 [(2, 1), (13, 1), (443, 1)],
  PrimeStep.lucas 677 2 [(2, 2), (13, 2)],
  PrimeStep.lucas 1811 6 [(2, 1), (5, 1), (181, 1)],
  PrimeStep.lucas 360457819 2 [(2, 1), (3, 1), (7, 2), (677, 1), (1811, 1)],
  PrimeStep.lucas 274039498726027 2 [(2, 1), (3, 1), (11, 1), (11519, 1), (360457819, 1)],
  PrimeStep.lucas 1429 6 [(2, 2), (3, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.lucas 45496907 2 [(2, 1), (7, 1), (13, 1), (19, 1), (59, 1), (223, 1)],
  PrimeStep.lucas 363975257 3 [(2, 3), (45496907, 1)],
  PrimeStep.lucas 6551554627 2 [(2, 1), (3, 2), (363975257, 1)],
  PrimeStep.lucas 280865146859491 2 [(2, 1), (3, 1), (5, 1), (1429, 1), (6551554627, 1)],
  PrimeStep.lucas 389 2 [(2, 2), (97, 1)],
  PrimeStep.lucas 3259 3 [(2, 1), (3, 2), (181, 1)],
  PrimeStep.lucas 4721 6 [(2, 4), (5, 1), (59, 1)],
  PrimeStep.lucas 84979 2 [(2, 1), (3, 2), (4721, 1)],
  PrimeStep.lucas 4985038099 2 [(2, 1), (3, 2), (3259, 1), (84979, 1)],
  PrimeStep.lucas 430497920153443 2 [(2, 1), (3, 1), (37, 1), (389, 1), (4985038099, 1)],
  PrimeStep.lucas 39023 5 [(2, 1), (109, 1), (179, 1)],
  PrimeStep.lucas 307 5 [(2, 1), (3, 2), (17, 1)],
  PrimeStep.lucas 200779 2 [(2, 1), (3, 1), (109, 1), (307, 1)],
  PrimeStep.lucas 59029027 3 [(2, 1), (3, 1), (7, 2), (200779, 1)],
  PrimeStep.lucas 15299778724364683 2 [(2, 1), (3, 4), (41, 1), (39023, 1), (59029027, 1)],
  PrimeStep.lucas 487 3 [(2, 1), (3, 5)],
  PrimeStep.lucas 1427 2 [(2, 1), (23, 1), (31, 1)],
  PrimeStep.lucas 9721 7 [(2, 3), (3, 5), (5, 1)],
  PrimeStep.lucas 738797 2 [(2, 2), (19, 1), (9721, 1)],
  PrimeStep.lucas 212773537 5 [(2, 5), (3, 2), (738797, 1)],
  PrimeStep.lucas 28686150812334923 2 [(2, 1), (97, 1), (487, 1), (1427, 1), (212773537, 1)],
  PrimeStep.lucas 29017 5 [(2, 3), (3, 2), (13, 1), (31, 1)],
  PrimeStep.lucas 1160681 3 [(2, 3), (5, 1), (29017, 1)],
  PrimeStep.lucas 60109404733505201 3 [(2, 4), (5, 2), (19, 2), (29, 1), (83, 1), (149, 1), (1160681, 1)],
  PrimeStep.lucas 60737 3 [(2, 6), (13, 1), (73, 1)],
  PrimeStep.lucas 257 3 [(2, 8)],
  PrimeStep.lucas 1543 5 [(2, 1), (3, 1), (257, 1)],
  PrimeStep.lucas 101839 15 [(2, 1), (3, 1), (11, 1), (1543, 1)],
  PrimeStep.lucas 407357 2 [(2, 2), (101839, 1)],
  PrimeStep.lucas 7332427 2 [(2, 1), (3, 2), (407357, 1)],
  PrimeStep.lucas 31896057451 3 [(2, 1), (3, 1), (5, 2), (29, 1), (7332427, 1)],
  PrimeStep.lucas 3905538016265196193 5 [(2, 5), (3, 2), (7, 1), (60737, 1), (31896057451, 1)],
  PrimeStep.lucas 997 7 [(2, 2), (3, 1), (83, 1)],
  PrimeStep.lucas 1619 2 [(2, 1), (809, 1)],
  PrimeStep.lucas 2402597 3 [(2, 2), (7, 1), (53, 1), (1619, 1)],
  PrimeStep.lucas 13096171831481 3 [(2, 3), (5, 1), (29, 1), (37, 1), (127, 1), (2402597, 1)],
  PrimeStep.lucas 78577030988887 5 [(2, 1), (3, 1), (13096171831481, 1)],
  PrimeStep.lucas 23502389968776101701 2 [(2, 2), (3, 1), (5, 2), (997, 1), (78577030988887, 1)],
  PrimeStep.lucas 751 3 [(2, 1), (3, 1), (5, 3)],
  PrimeStep.lucas 491 2 [(2, 1), (5, 1), (7, 2)],
  PrimeStep.lucas 821 2 [(2, 2), (5, 1), (41, 1)],
  PrimeStep.lucas 6569 3 [(2, 3), (821, 1)],
  PrimeStep.lucas 985351 3 [(2, 1), (3, 1), (5, 2), (6569, 1)],
  PrimeStep.lucas 632820002029 2 [(2, 2), (3, 1), (109, 1), (491, 1), (985351, 1)],
  PrimeStep.lucas 59459205446483038249 19 [(2, 3), (3, 1), (13, 1), (401, 1), (751, 1), (632820002029, 1)],
  PrimeStep.lucas 397 5 [(2, 2), (3, 2), (11, 1)],
  PrimeStep.lucas 367 6 [(2, 1), (3, 1), (61, 1)],
  PrimeStep.lucas 1069 6 [(2, 2), (3, 1), (89, 1)],
  PrimeStep.lucas 876581 2 [(2, 2), (5, 1), (41, 1), (1069, 1)],
  PrimeStep.lucas 5259487 5 [(2, 1), (3, 1), (876581, 1)],
  PrimeStep.lucas 21037949 2 [(2, 2), (5259487, 1)],
  PrimeStep.lucas 4632556369801 14 [(2, 3), (3, 1), (5, 2), (367, 1), (21037949, 1)],
  PrimeStep.lucas 33104247818597947 2 [(2, 1), (3, 2), (397, 1), (4632556369801, 1)],
  PrimeStep.lucas 72034843253269132673 3 [(2, 7), (17, 1), (33104247818597947, 1)],
  PrimeStep.lucas 5011 2 [(2, 1), (3, 1), (5, 1), (167, 1)],
  PrimeStep.lucas 953 3 [(2, 3), (7, 1), (17, 1)],
  PrimeStep.lucas 1907 2 [(2, 1), (953, 1)],
  PrimeStep.lucas 472937 3 [(2, 3), (31, 1), (1907, 1)],
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 2055341 2 [(2, 2), (5, 1), (7, 1), (53, 1), (277, 1)],
  PrimeStep.lucas 5183570003 2 [(2, 1), (13, 1), (97, 1), (2055341, 1)],
  PrimeStep.lucas 7886634076745728533283 2 [(2, 1), (3, 1), (107, 1), (5011, 1), (472937, 1), (5183570003, 1)],
  PrimeStep.lucas 13841 6 [(2, 4), (5, 1), (173, 1)],
  PrimeStep.lucas 34464091 3 [(2, 1), (3, 1), (5, 1), (83, 1), (13841, 1)],
  PrimeStep.lucas 620353639 3 [(2, 1), (3, 2), (34464091, 1)],
  PrimeStep.lucas 949951 3 [(2, 1), (3, 2), (5, 2), (2111, 1)],
  PrimeStep.lucas 28498531 2 [(2, 1), (3, 1), (5, 1), (949951, 1)],
  PrimeStep.lucas 626967683 2 [(2, 1), (11, 1), (28498531, 1)],
  PrimeStep.lucas 86464069933154994235723 2 [(2, 1), (3, 1), (7, 1), (67, 1), (79, 1), (620353639, 1), (626967683, 1)],
  PrimeStep.lucas 3527 5 [(2, 1), (41, 1), (43, 1)],
  PrimeStep.lucas 11681 3 [(2, 5), (5, 1), (73, 1)],
  PrimeStep.lucas 1509971 2 [(2, 1), (5, 1), (7, 1), (11, 1), (37, 1), (53, 1)],
  PrimeStep.lucas 492250547 2 [(2, 1), (163, 1), (1509971, 1)],
  PrimeStep.lucas 86651305078113653652191 14 [(2, 1), (5, 1), (13, 1), (23, 1), (1429, 1), (3527, 1), (11681, 1), (492250547, 1)],
  PrimeStep.lucas 1181 7 [(2, 2), (5, 1), (59, 1)],
  PrimeStep.lucas 373 2 [(2, 2), (3, 1), (31, 1)],
  PrimeStep.lucas 1493 2 [(2, 2), (373, 1)],
  PrimeStep.lucas 8093 2 [(2, 2), (7, 1), (17, 2)],
  PrimeStep.lucas 13913 3 [(2, 3), (37, 1), (47, 1)],
  PrimeStep.lucas 27827 2 [(2, 1), (13913, 1)],
  PrimeStep.lucas 2549 2 [(2, 2), (7, 2), (13, 1)],
  PrimeStep.lucas 5099 2 [(2, 1), (2549, 1)],
  PrimeStep.lucas 36376267 2 [(2, 1), (3, 1), (29, 1), (41, 1), (5099, 1)],
  PrimeStep.lucas 86667249334758127357327 3 [(2, 1), (3, 1), (1181, 1), (1493, 1), (8093, 1), (27827, 1), (36376267, 1)]
]
lemma chunk7Bank_ok : checkBank chunk7Bank smallBaseKnown = true := by decide +kernel
def chunk7Known : List ℕ := bankPrimes chunk7Bank smallBaseKnown
lemma chunk7Known_prime : ∀ q ∈ chunk7Known, q.Prime :=
  checkBank_sound chunk7Bank smallBaseKnown smallBaseKnown_prime chunk7Bank_ok
def chunk7Certs : List (ℕ × RCert) :=
[
  (173599, RCert.primeFac [(109, 1), (13177, 1), (60109404733505201, 1)] []),
  (173609, RCert.comp 127),
  (173617, RCert.primeFac [(401, 1), (30227443, 1), (7124095697737, 1)] []),
  (173633, RCert.comp 401),
  (173647, RCert.primeFac [(101, 1), (137, 1), (569, 1), (5393, 1), (2034421679249, 1)] []),
  (173653, RCert.comp 211),
  (173659, RCert.primeFac [(11, 1), (2011, 1), (3905538016265196193, 1)] []),
  (173669, RCert.primeFac [(71, 1), (137, 1), (3121, 1), (763349, 1), (3728548661, 1)] []),
  (173683, RCert.primeFac [(3677, 1), (23502389968776101701, 1)] []),
  (173687, RCert.primeFac [(107, 1), (2713, 1), (6473, 1), (45992443483927, 1)] []),
  (173707, RCert.primeFac [(449, 1), (685459, 1), (280865146859491, 1)] []),
  (173729, RCert.primeFac [(86464069933154994235723, 1)] []),
  (173743, RCert.primeFac [(71, 1), (79609, 1), (15299778724364683, 1)] []),
  (173749, RCert.comp 293),
  (173773, RCert.primeFac [(3469387, 1), (74728487, 1), (333669643, 1)] []),
  (173777, RCert.primeFac [(11, 1), (139, 1), (211633417, 1), (267352282907, 1)] []),
  (173779, RCert.primeFac [(1201, 1), (72034843253269132673, 1)] []),
  (173807, RCert.primeFac [(59, 1), (51133, 1), (28686150812334923, 1)] []),
  (173809, RCert.comp 179),
  (173819, RCert.primeFac [(256107944249, 1), (337957804337, 1)] []),
  (173837, RCert.comp 131),
  (173843, RCert.comp 263),
  (173897, RCert.primeFac [(2111, 1), (95327, 1), (430497920153443, 1)] []),
  (173917, RCert.primeFac [(86651305078113653652191, 1)] []),
  (173933, RCert.primeFac [(86667249334758127357327, 1)] []),
  (173939, RCert.comp 281),
  (173969, RCert.primeFac [(41, 1), (7716809, 1), (274039498726027, 1)] []),
  (173977, RCert.primeFac [(269, 1), (86989787, 1), (3705562700717, 1)] []),
  (173989, RCert.comp 257),
  (174017, RCert.primeFac [(1459, 1), (59459205446483038249, 1)] []),
  (174019, RCert.primeFac [(11, 1), (7886634076745728533283, 1)] []),
  (174023, RCert.comp 101),
  (174043, RCert.comp 269),
  (174047, RCert.primeFac [(2297, 1), (6491, 1), (355007, 1), (16395120089, 1)] [])
]
lemma chunk7Range_ok : checkRangeAuto chunk7Known 173558 500 chunk7Certs = true := by decide +kernel
lemma reduced_chunk7 : ReducedDivisorRange 173558 174057 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk7Known chunk7Known_prime 500 173558 chunk7Certs chunk7Range_ok
    r hlo (by omega)

/-! ### Chunk 8: `r ∈ [174058, 174557]` (500 ints, 36 sparse certs, 175 Pratt steps) -/
def chunk8Bank : List PrimeStep :=
[
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 313 10 [(2, 3), (3, 1), (13, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 373 2 [(2, 2), (3, 1), (31, 1)],
  PrimeStep.lucas 557 2 [(2, 2), (139, 1)],
  PrimeStep.lucas 919 7 [(2, 1), (3, 3), (17, 1)],
  PrimeStep.lucas 1249 7 [(2, 5), (3, 1), (13, 1)],
  PrimeStep.lucas 761 6 [(2, 3), (5, 1), (19, 1)],
  PrimeStep.lucas 1523 2 [(2, 1), (761, 1)],
  PrimeStep.lucas 1933 5 [(2, 2), (3, 1), (7, 1), (23, 1)],
  PrimeStep.lucas 3631 15 [(2, 1), (3, 1), (5, 1), (11, 2)],
  PrimeStep.lucas 4951 6 [(2, 1), (3, 2), (5, 2), (11, 1)],
  PrimeStep.lucas 443 2 [(2, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 6203 2 [(2, 1), (7, 1), (443, 1)],
  PrimeStep.lucas 7993 5 [(2, 3), (3, 3), (37, 1)],
  PrimeStep.lucas 1567 3 [(2, 1), (3, 3), (29, 1)],
  PrimeStep.lucas 15671 13 [(2, 1), (5, 1), (1567, 1)],
  PrimeStep.lucas 50021 2 [(2, 2), (5, 1), (41, 1), (61, 1)],
  PrimeStep.lucas 124121 3 [(2, 3), (5, 1), (29, 1), (107, 1)],
  PrimeStep.lucas 11933 2 [(2, 2), (19, 1), (157, 1)],
  PrimeStep.lucas 143197 2 [(2, 2), (3, 1), (11933, 1)],
  PrimeStep.lucas 653 2 [(2, 2), (163, 1)],
  PrimeStep.lucas 126683 2 [(2, 1), (97, 1), (653, 1)],
  PrimeStep.lucas 253367 5 [(2, 1), (126683, 1)],
  PrimeStep.lucas 545497 11 [(2, 3), (3, 1), (7, 1), (17, 1), (191, 1)],
  PrimeStep.lucas 2281 7 [(2, 3), (3, 1), (5, 1), (19, 1)],
  PrimeStep.lucas 164233 5 [(2, 3), (3, 2), (2281, 1)],
  PrimeStep.lucas 985399 15 [(2, 1), (3, 1), (164233, 1)],
  PrimeStep.lucas 389 2 [(2, 2), (97, 1)],
  PrimeStep.lucas 4852387 11 [(2, 1), (3, 4), (7, 1), (11, 1), (389, 1)],
  PrimeStep.lucas 449 3 [(2, 6), (7, 1)],
  PrimeStep.lucas 7704841 38 [(2, 3), (3, 1), (5, 1), (11, 1), (13, 1), (449, 1)],
  PrimeStep.lucas 122323 3 [(2, 1), (3, 1), (19, 1), (29, 1), (37, 1)],
  PrimeStep.lucas 2935753 10 [(2, 3), (3, 1), (122323, 1)],
  PrimeStep.lucas 11743013 2 [(2, 2), (2935753, 1)],
  PrimeStep.lucas 1151 17 [(2, 1), (5, 2), (23, 1)],
  PrimeStep.lucas 6907 2 [(2, 1), (3, 1), (1151, 1)],
  PrimeStep.lucas 11092643 2 [(2, 1), (11, 1), (73, 1), (6907, 1)],
  PrimeStep.lucas 22185287 5 [(2, 1), (11092643, 1)],
  PrimeStep.lucas 1657 11 [(2, 3), (3, 2), (23, 1)],
  PrimeStep.lucas 577 5 [(2, 6), (3, 2)],
  PrimeStep.lucas 3463 3 [(2, 1), (3, 1), (577, 1)],
  PrimeStep.lucas 57381911 11 [(2, 1), (5, 1), (1657, 1), (3463, 1)],
  PrimeStep.lucas 3329 3 [(2, 8), (13, 1)],
  PrimeStep.lucas 6659 2 [(2, 1), (3329, 1)],
  PrimeStep.lucas 113922173 2 [(2, 2), (7, 1), (13, 1), (47, 1), (6659, 1)],
  PrimeStep.lucas 2609 3 [(2, 4), (163, 1)],
  PrimeStep.lucas 36527 5 [(2, 1), (7, 1), (2609, 1)],
  PrimeStep.lucas 223399133 2 [(2, 2), (11, 1), (139, 1), (36527, 1)],
  PrimeStep.lucas 1361 3 [(2, 4), (5, 1), (17, 1)],
  PrimeStep.lucas 10889 3 [(2, 3), (1361, 1)],
  PrimeStep.lucas 2775910993 5 [(2, 4), (3, 1), (47, 1), (113, 1), (10889, 1)],
  PrimeStep.lucas 293 2 [(2, 2), (73, 1)],
  PrimeStep.lucas 323473 5 [(2, 4), (3, 1), (23, 1), (293, 1)],
  PrimeStep.lucas 1264779431 11 [(2, 1), (5, 1), (17, 1), (23, 1), (323473, 1)],
  PrimeStep.lucas 1406434727273 3 [(2, 3), (139, 1), (1264779431, 1)],
  PrimeStep.lucas 1087 3 [(2, 1), (3, 1), (181, 1)],
  PrimeStep.lucas 4111 12 [(2, 1), (3, 1), (5, 1), (137, 1)],
  PrimeStep.lucas 320659 2 [(2, 1), (3, 1), (13, 1), (4111, 1)],
  PrimeStep.lucas 29278731973 11 [(2, 2), (3, 1), (7, 1), (1087, 1), (320659, 1)],
  PrimeStep.lucas 33202082057383 6 [(2, 1), (3, 4), (7, 1), (29278731973, 1)],
  PrimeStep.lucas 23801 3 [(2, 3), (5, 2), (7, 1), (17, 1)],
  PrimeStep.lucas 190409 3 [(2, 3), (23801, 1)],
  PrimeStep.lucas 3427363 2 [(2, 1), (3, 2), (190409, 1)],
  PrimeStep.lucas 41128357 2 [(2, 2), (3, 1), (3427363, 1)],
  PrimeStep.lucas 54289431241 14 [(2, 3), (3, 1), (5, 1), (11, 1), (41128357, 1)],
  PrimeStep.lucas 674600472600667 3 [(2, 1), (3, 1), (19, 1), (109, 1), (54289431241, 1)],
  PrimeStep.lucas 463 3 [(2, 1), (3, 1), (7, 1), (11, 1)],
  PrimeStep.lucas 2273 3 [(2, 5), (71, 1)],
  PrimeStep.lucas 769 11 [(2, 8), (3, 1)],
  PrimeStep.lucas 192251 2 [(2, 1), (5, 3), (769, 1)],
  PrimeStep.lucas 43698652301 7 [(2, 2), (5, 2), (2273, 1), (192251, 1)],
  PrimeStep.lucas 404649520307261 2 [(2, 2), (5, 1), (463, 1), (43698652301, 1)],
  PrimeStep.lucas 809299040614523 2 [(2, 1), (404649520307261, 1)],
  PrimeStep.lucas 211889 3 [(2, 4), (17, 1), (19, 1), (41, 1)],
  PrimeStep.lucas 311 17 [(2, 1), (5, 1), (31, 1)],
  PrimeStep.lucas 1907053 2 [(2, 2), (3, 1), (7, 1), (73, 1), (311, 1)],
  PrimeStep.lucas 1146789123746047 3 [(2, 1), (3, 1), (11, 1), (43, 1), (211889, 1), (1907053, 1)],
  PrimeStep.lucas 359 7 [(2, 1), (179, 1)],
  PrimeStep.lucas 1181 7 [(2, 2), (5, 1), (59, 1)],
  PrimeStep.lucas 383 5 [(2, 1), (191, 1)],
  PrimeStep.lucas 7430201 3 [(2, 3), (5, 2), (97, 1), (383, 1)],
  PrimeStep.lucas 2841524769180659 2 [(2, 1), (11, 1), (41, 1), (359, 1), (1181, 1), (7430201, 1)],
  PrimeStep.lucas 673 5 [(2, 5), (3, 1), (7, 1)],
  PrimeStep.lucas 26921 13 [(2, 3), (5, 1), (673, 1)],
  PrimeStep.lucas 43451 2 [(2, 1), (5, 2), (11, 1), (79, 1)],
  PrimeStep.lucas 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 321733 5 [(2, 2), (3, 5), (331, 1)],
  PrimeStep.lucas 11290360971448291 2 [(2, 1), (3, 1), (5, 1), (26921, 1), (43451, 1), (321733, 1)],
  PrimeStep.lucas 809 3 [(2, 3), (101, 1)],
  PrimeStep.lucas 17611931 7 [(2, 1), (5, 1), (7, 1), (311, 1), (809, 1)],
  PrimeStep.lucas 303691 3 [(2, 1), (3, 1), (5, 1), (53, 1), (191, 1)],
  PrimeStep.lucas 337097011 2 [(2, 1), (3, 1), (5, 1), (37, 1), (303691, 1)],
  PrimeStep.lucas 11873858596076483 2 [(2, 1), (17611931, 1), (337097011, 1)],
  PrimeStep.lucas 431 7 [(2, 1), (5, 1), (43, 1)],
  PrimeStep.lucas 1178033 3 [(2, 4), (17, 1), (61, 1), (71, 1)],
  PrimeStep.lucas 232310873091369151 3 [(2, 1), (3, 3), (5, 2), (13, 1), (29, 2), (31, 1), (431, 1), (1178033, 1)],
  PrimeStep.lucas 2381 3 [(2, 2), (5, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 10711 3 [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 2417 3 [(2, 4), (151, 1)],
  PrimeStep.lucas 10169 3 [(2, 3), (31, 1), (41, 1)],
  PrimeStep.lucas 294941677 2 [(2, 2), (3, 1), (2417, 1), (10169, 1)],
  PrimeStep.lucas 421224464633739593 3 [(2, 3), (7, 1), (2381, 1), (10711, 1), (294941677, 1)],
  PrimeStep.lucas 4153 5 [(2, 3), (3, 1), (173, 1)],
  PrimeStep.lucas 5279 7 [(2, 1), (7, 1), (13, 1), (29, 1)],
  PrimeStep.lucas 409 21 [(2, 3), (3, 1), (17, 1)],
  PrimeStep.lucas 457 13 [(2, 3), (3, 1), (19, 1)],
  PrimeStep.lucas 2990609 3 [(2, 4), (409, 1), (457, 1)],
  PrimeStep.lucas 37226747940139 2 [(2, 1), (3, 2), (131, 1), (5279, 1), (2990609, 1)],
  PrimeStep.lucas 12059009367240986827 2 [(2, 1), (3, 1), (13, 1), (4153, 1), (37226747940139, 1)],
  PrimeStep.lucas 3313 10 [(2, 4), (3, 2), (23, 1)],
  PrimeStep.lucas 271 6 [(2, 1), (3, 3), (5, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 603947 2 [(2, 1), (7, 1), (179, 1), (241, 1)],
  PrimeStep.lucas 1644879851851 2 [(2, 1), (3, 1), (5, 2), (67, 1), (271, 1), (603947, 1)],
  PrimeStep.lucas 12610112800407987983 5 [(2, 1), (13, 1), (89, 1), (3313, 1), (1644879851851, 1)],
  PrimeStep.lucas 3593 3 [(2, 3), (449, 1)],
  PrimeStep.lucas 1877 2 [(2, 2), (7, 1), (67, 1)],
  PrimeStep.lucas 157669 10 [(2, 2), (3, 1), (7, 1), (1877, 1)],
  PrimeStep.lucas 630677 2 [(2, 2), (157669, 1)],
  PrimeStep.lucas 1669 2 [(2, 2), (3, 1), (139, 1)],
  PrimeStep.lucas 2673739 2 [(2, 1), (3, 2), (89, 1), (1669, 1)],
  PrimeStep.lucas 809407531825441 7 [(2, 5), (3, 1), (5, 1), (630677, 1), (2673739, 1)],
  PrimeStep.lucas 69796830284371428313 5 [(2, 3), (3, 1), (3593, 1), (809407531825441, 1)],
  PrimeStep.lucas 509 2 [(2, 2), (127, 1)],
  PrimeStep.lucas 62099 2 [(2, 1), (61, 1), (509, 1)],
  PrimeStep.lucas 521 3 [(2, 3), (5, 1), (13, 1)],
  PrimeStep.lucas 1697 3 [(2, 5), (53, 1)],
  PrimeStep.lucas 17539 3 [(2, 1), (3, 1), (37, 1), (79, 1)],
  PrimeStep.lucas 70157 2 [(2, 2), (17539, 1)],
  PrimeStep.lucas 164251201899833 3 [(2, 3), (331, 1), (521, 1), (1697, 1), (70157, 1)],
  PrimeStep.lucas 101998353867777294671 14 [(2, 1), (5, 1), (62099, 1), (164251201899833, 1)],
  PrimeStep.lucas 1223980246413327536053 2 [(2, 2), (3, 1), (101998353867777294671, 1)],
  PrimeStep.lucas 601 7 [(2, 3), (3, 1), (5, 2)],
  PrimeStep.lucas 3607 5 [(2, 1), (3, 1), (601, 1)],
  PrimeStep.lucas 706973 2 [(2, 2), (7, 2), (3607, 1)],
  PrimeStep.lucas 599 7 [(2, 1), (13, 1), (23, 1)],
  PrimeStep.lucas 523 2 [(2, 1), (3, 2), (29, 1)],
  PrimeStep.lucas 5231 7 [(2, 1), (5, 1), (523, 1)],
  PrimeStep.lucas 225602569 7 [(2, 3), (3, 2), (599, 1), (5231, 1)],
  PrimeStep.lucas 293734544839 13 [(2, 1), (3, 1), (7, 1), (31, 1), (225602569, 1)],
  PrimeStep.lucas 17858965743687761843 2 [(2, 1), (43, 1), (706973, 1), (293734544839, 1)],
  PrimeStep.lucas 1643024848419274089557 3 [(2, 2), (23, 1), (17858965743687761843, 1)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 105503 10 [(2, 1), (17, 1), (29, 1), (107, 1)],
  PrimeStep.lucas 8527 5 [(2, 1), (3, 1), (7, 2), (29, 1)],
  PrimeStep.lucas 677 2 [(2, 2), (13, 2)],
  PrimeStep.lucas 2735081 7 [(2, 3), (5, 1), (101, 1), (677, 1)],
  PrimeStep.lucas 5470163 2 [(2, 1), (2735081, 1)],
  PrimeStep.lucas 279864479407 5 [(2, 1), (3, 1), (8527, 1), (5470163, 1)],
  PrimeStep.lucas 3948938803017394419983 5 [(2, 1), (7, 1), (41, 1), (233, 1), (105503, 1), (279864479407, 1)],
  PrimeStep.lucas 7897877606034788839967 5 [(2, 1), (3948938803017394419983, 1)],
  PrimeStep.lucas 953 3 [(2, 3), (7, 1), (17, 1)],
  PrimeStep.lucas 1907 2 [(2, 1), (953, 1)],
  PrimeStep.lucas 379 2 [(2, 1), (3, 3), (7, 1)],
  PrimeStep.lucas 53819 2 [(2, 1), (71, 1), (379, 1)],
  PrimeStep.lucas 1213 2 [(2, 2), (3, 1), (101, 1)],
  PrimeStep.lucas 1096553 3 [(2, 3), (113, 1), (1213, 1)],
  PrimeStep.lucas 7033339 10 [(2, 1), (3, 3), (13, 1), (43, 1), (233, 1)],
  PrimeStep.lucas 87070327913429286031211 2 [(2, 1), (5, 1), (11, 1), (1907, 1), (53819, 1), (1096553, 1), (7033339, 1)],
  PrimeStep.lucas 7411 2 [(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)],
  PrimeStep.lucas 661 2 [(2, 2), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 58169 6 [(2, 3), (11, 1), (661, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 26227 3 [(2, 1), (3, 2), (31, 1), (47, 1)],
  PrimeStep.lucas 14110127 5 [(2, 1), (269, 1), (26227, 1)],
  PrimeStep.lucas 87200230290528815394241 7 [(2, 6), (3, 1), (5, 1), (109, 1), (137, 1), (7411, 1), (58169, 1), (14110127, 1)],
  PrimeStep.lucas 1291 2 [(2, 1), (3, 1), (5, 1), (43, 1)],
  PrimeStep.lucas 9337 5 [(2, 3), (3, 1), (389, 1)],
  PrimeStep.lucas 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)],
  PrimeStep.lucas 17669 2 [(2, 2), (7, 1), (631, 1)],
  PrimeStep.lucas 1307507 2 [(2, 1), (37, 1), (17669, 1)],
  PrimeStep.lucas 947 2 [(2, 1), (11, 1), (43, 1)],
  PrimeStep.lucas 2636449 11 [(2, 5), (3, 1), (29, 1), (947, 1)],
  PrimeStep.lucas 87260217892467352070101 2 [(2, 2), (3, 1), (5, 2), (7, 1), (1291, 1), (9337, 1), (1307507, 1), (2636449, 1)]
]
lemma chunk8Bank_ok : checkBank chunk8Bank smallBaseKnown = true := by decide +kernel
def chunk8Known : List ℕ := bankPrimes chunk8Bank smallBaseKnown
lemma chunk8Known_prime : ∀ q ∈ chunk8Known, q.Prime :=
  checkBank_sound chunk8Bank smallBaseKnown smallBaseKnown_prime chunk8Bank_ok
def chunk8Certs : List (ℕ × RCert) :=
[
  (174067, RCert.primeFac [(15671, 1), (253367, 1), (985399, 1), (22185287, 1)] []),
  (174073, RCert.comp 109),
  (174079, RCert.primeFac [(23, 1), (313, 1), (12059009367240986827, 1)] []),
  (174089, RCert.comp 107),
  (174103, RCert.comp 151),
  (174113, RCert.comp 157),
  (174137, RCert.primeFac [(23, 2), (143197, 1), (1146789123746047, 1)] []),
  (174143, RCert.primeFac [(11, 1), (7897877606034788839967, 1)] []),
  (174149, RCert.primeFac [(103, 1), (3631, 1), (232310873091369151, 1)] []),
  (174157, RCert.primeFac [(545497, 1), (57381911, 1), (2775910993, 1)] []),
  (174169, RCert.primeFac [(71, 1), (1223980246413327536053, 1)] []),
  (174247, RCert.comp 163),
  (174253, RCert.comp 271),
  (174257, RCert.primeFac [(7704841, 1), (11290360971448291, 1)] []),
  (174263, RCert.primeFac [(23, 1), (113922173, 1), (33202082057383, 1)] []),
  (174269, RCert.comp 229),
  (174283, RCert.comp 397),
  (174289, RCert.primeFac [(67, 1), (103, 1), (12610112800407987983, 1)] []),
  (174299, RCert.primeFac [(277, 1), (223399133, 1), (1406434727273, 1)] []),
  (174337, RCert.primeFac [(87070327913429286031211, 1)] []),
  (174347, RCert.primeFac [(53, 1), (1643024848419274089557, 1)] []),
  (174359, RCert.comp 113),
  (174367, RCert.primeFac [(23, 1), (337, 1), (373, 1), (50021, 1), (124121, 1), (4852387, 1)] []),
  (174379, RCert.comp 103),
  (174389, RCert.primeFac [(107, 1), (1933, 1), (421224464633739593, 1)] []),
  (174407, RCert.primeFac [(11, 1), (11743013, 1), (674600472600667, 1)] []),
  (174443, RCert.primeFac [(1249, 1), (69796830284371428313, 1)] []),
  (174457, RCert.primeFac [(127, 1), (557, 1), (1523, 1), (809299040614523, 1)] []),
  (174467, RCert.primeFac [(87200230290528815394241, 1)] []),
  (174479, RCert.comp 149),
  (174487, RCert.primeFac [(919, 1), (7993, 1), (11873858596076483, 1)] []),
  (174509, RCert.comp 109),
  (174523, RCert.comp 199),
  (174527, RCert.primeFac [(87260217892467352070101, 1)] []),
  (174533, RCert.primeFac [(4951, 1), (6203, 1), (2841524769180659, 1)] []),
  (174557, RCert.comp 173)
]
lemma chunk8Range_ok : checkRangeAuto chunk8Known 174058 500 chunk8Certs = true := by decide +kernel
lemma reduced_chunk8 : ReducedDivisorRange 174058 174557 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk8Known chunk8Known_prime 500 174058 chunk8Certs chunk8Range_ok
    r hlo (by omega)

/-! ### Chunk 9: `r ∈ [174558, 175057]` (500 ints, 38 sparse certs, 205 Pratt steps) -/
def chunk9Bank : List PrimeStep :=
[
  PrimeStep.lucas 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 263 5 [(2, 1), (131, 1)],
  PrimeStep.lucas 313 10 [(2, 3), (3, 1), (13, 1)],
  PrimeStep.lucas 409 21 [(2, 3), (3, 1), (17, 1)],
  PrimeStep.lucas 443 2 [(2, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 293 2 [(2, 2), (73, 1)],
  PrimeStep.lucas 587 2 [(2, 1), (293, 1)],
  PrimeStep.lucas 601 7 [(2, 3), (3, 1), (5, 2)],
  PrimeStep.lucas 733 6 [(2, 2), (3, 1), (61, 1)],
  PrimeStep.lucas 883 2 [(2, 1), (3, 2), (7, 2)],
  PrimeStep.lucas 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)],
  PrimeStep.lucas 359 7 [(2, 1), (179, 1)],
  PrimeStep.lucas 719 11 [(2, 1), (359, 1)],
  PrimeStep.lucas 1439 7 [(2, 1), (719, 1)],
  PrimeStep.lucas 2861 2 [(2, 2), (5, 1), (11, 1), (13, 1)],
  PrimeStep.lucas 3067 2 [(2, 1), (3, 1), (7, 1), (73, 1)],
  PrimeStep.lucas 3433 5 [(2, 3), (3, 1), (11, 1), (13, 1)],
  PrimeStep.lucas 439 15 [(2, 1), (3, 1), (73, 1)],
  PrimeStep.lucas 4391 14 [(2, 1), (5, 1), (439, 1)],
  PrimeStep.lucas 4831 3 [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)],
  PrimeStep.lucas 8081 3 [(2, 4), (5, 1), (101, 1)],
  PrimeStep.lucas 761 6 [(2, 3), (5, 1), (19, 1)],
  PrimeStep.lucas 9133 6 [(2, 2), (3, 1), (761, 1)],
  PrimeStep.lucas 641 3 [(2, 7), (5, 1)],
  PrimeStep.lucas 12821 2 [(2, 2), (5, 1), (641, 1)],
  PrimeStep.lucas 14821 2 [(2, 2), (3, 1), (5, 1), (13, 1), (19, 1)],
  PrimeStep.lucas 17183 5 [(2, 1), (11, 2), (71, 1)],
  PrimeStep.lucas 8849 3 [(2, 4), (7, 1), (79, 1)],
  PrimeStep.lucas 70793 3 [(2, 3), (8849, 1)],
  PrimeStep.lucas 1061 2 [(2, 2), (5, 1), (53, 1)],
  PrimeStep.lucas 82759 3 [(2, 1), (3, 1), (13, 1), (1061, 1)],
  PrimeStep.lucas 3061 6 [(2, 2), (3, 2), (5, 1), (17, 1)],
  PrimeStep.lucas 177539 2 [(2, 1), (29, 1), (3061, 1)],
  PrimeStep.lucas 251 6 [(2, 1), (5, 3)],
  PrimeStep.lucas 503 5 [(2, 1), (251, 1)],
  PrimeStep.lucas 37223 5 [(2, 1), (37, 1), (503, 1)],
  PrimeStep.lucas 223339 2 [(2, 1), (3, 1), (37223, 1)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 433847 5 [(2, 1), (7, 2), (19, 1), (233, 1)],
  PrimeStep.lucas 2659 2 [(2, 1), (3, 1), (443, 1)],
  PrimeStep.lucas 159541 2 [(2, 2), (3, 1), (5, 1), (2659, 1)],
  PrimeStep.lucas 957247 5 [(2, 1), (3, 1), (159541, 1)],
  PrimeStep.lucas 283 3 [(2, 1), (3, 1), (47, 1)],
  PrimeStep.lucas 929 3 [(2, 5), (29, 1)],
  PrimeStep.lucas 7433 3 [(2, 3), (929, 1)],
  PrimeStep.lucas 4207079 7 [(2, 1), (283, 1), (7433, 1)],
  PrimeStep.lucas 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 2399 11 [(2, 1), (11, 1), (109, 1)],
  PrimeStep.lucas 4799 7 [(2, 1), (2399, 1)],
  PrimeStep.lucas 5250107 2 [(2, 1), (547, 1), (4799, 1)],
  PrimeStep.lucas 811 3 [(2, 1), (3, 4), (5, 1)],
  PrimeStep.lucas 8111 11 [(2, 1), (5, 1), (811, 1)],
  PrimeStep.lucas 16223 5 [(2, 1), (8111, 1)],
  PrimeStep.lucas 14211349 17 [(2, 2), (3, 1), (73, 1), (16223, 1)],
  PrimeStep.lucas 433 5 [(2, 4), (3, 3)],
  PrimeStep.lucas 183593 3 [(2, 3), (53, 1), (433, 1)],
  PrimeStep.lucas 15788999 7 [(2, 1), (43, 1), (183593, 1)],
  PrimeStep.lucas 677 2 [(2, 2), (13, 2)],
  PrimeStep.lucas 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 19238987 5 [(2, 1), (13, 1), (677, 1), (1093, 1)],
  PrimeStep.lucas 5197 7 [(2, 2), (3, 1), (433, 1)],
  PrimeStep.lucas 111215801 3 [(2, 3), (5, 2), (107, 1), (5197, 1)],
  PrimeStep.lucas 1409 3 [(2, 7), (11, 1)],
  PrimeStep.lucas 4607431 3 [(2, 1), (3, 1), (5, 1), (109, 1), (1409, 1)],
  PrimeStep.lucas 359379619 2 [(2, 1), (3, 1), (13, 1), (4607431, 1)],
  PrimeStep.lucas 12853 5 [(2, 2), (3, 3), (7, 1), (17, 1)],
  PrimeStep.lucas 525379229 2 [(2, 2), (11, 1), (929, 1), (12853, 1)],
  PrimeStep.lucas 383 5 [(2, 1), (191, 1)],
  PrimeStep.lucas 101879 7 [(2, 1), (7, 1), (19, 1), (383, 1)],
  PrimeStep.lucas 815033 3 [(2, 3), (101879, 1)],
  PrimeStep.lucas 11410463 5 [(2, 1), (7, 1), (815033, 1)],
  PrimeStep.lucas 136925557 2 [(2, 2), (3, 1), (11410463, 1)],
  PrimeStep.lucas 547702229 2 [(2, 2), (136925557, 1)],
  PrimeStep.lucas 18049 13 [(2, 7), (3, 1), (47, 1)],
  PrimeStep.lucas 18265589 2 [(2, 2), (11, 1), (23, 1), (18049, 1)],
  PrimeStep.lucas 547967671 37 [(2, 1), (3, 1), (5, 1), (18265589, 1)],
  PrimeStep.lucas 5479676711 13 [(2, 1), (5, 1), (547967671, 1)],
  PrimeStep.lucas 103141 6 [(2, 2), (3, 3), (5, 1), (191, 1)],
  PrimeStep.lucas 5481737869 6 [(2, 2), (3, 1), (43, 1), (103, 1), (103141, 1)],
  PrimeStep.lucas 87049 19 [(2, 3), (3, 3), (13, 1), (31, 1)],
  PrimeStep.lucas 10779974063 5 [(2, 1), (11, 1), (13, 1), (433, 1), (87049, 1)],
  PrimeStep.lucas 1193 3 [(2, 3), (149, 1)],
  PrimeStep.lucas 1276511 11 [(2, 1), (5, 1), (107, 1), (1193, 1)],
  PrimeStep.lucas 50909811703 3 [(2, 1), (3, 1), (17, 2), (23, 1), (1276511, 1)],
  PrimeStep.lucas 389 2 [(2, 2), (97, 1)],
  PrimeStep.lucas 1283 2 [(2, 1), (641, 1)],
  PrimeStep.lucas 64151 17 [(2, 1), (5, 2), (1283, 1)],
  PrimeStep.lucas 179025297587 2 [(2, 1), (17, 1), (211, 1), (389, 1), (64151, 1)],
  PrimeStep.lucas 757 2 [(2, 2), (3, 3), (7, 1)],
  PrimeStep.lucas 268733 2 [(2, 2), (23, 2), (127, 1)],
  PrimeStep.lucas 5374661 2 [(2, 2), (5, 1), (268733, 1)],
  PrimeStep.lucas 488234205241 7 [(2, 3), (3, 1), (5, 1), (757, 1), (5374661, 1)],
  PrimeStep.lucas 9203 2 [(2, 1), (43, 1), (107, 1)],
  PrimeStep.lucas 11399 11 [(2, 1), (41, 1), (139, 1)],
  PrimeStep.lucas 91193 3 [(2, 3), (11399, 1)],
  PrimeStep.lucas 154421848937 3 [(2, 3), (23, 1), (9203, 1), (91193, 1)],
  PrimeStep.lucas 12971435310709 2 [(2, 2), (3, 1), (7, 1), (154421848937, 1)],
  PrimeStep.lucas 401 3 [(2, 4), (5, 2)],
  PrimeStep.lucas 1559 19 [(2, 1), (19, 1), (41, 1)],
  PrimeStep.lucas 3119 7 [(2, 1), (1559, 1)],
  PrimeStep.lucas 99809 3 [(2, 5), (3119, 1)],
  PrimeStep.lucas 582684943 3 [(2, 1), (3, 1), (7, 1), (139, 1), (99809, 1)],
  PrimeStep.lucas 99537738072919 6 [(2, 1), (3, 1), (71, 1), (401, 1), (582684943, 1)],
  PrimeStep.lucas 17551 3 [(2, 1), (3, 3), (5, 2), (13, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 113233 5 [(2, 4), (3, 1), (7, 1), (337, 1)],
  PrimeStep.lucas 71544685789 2 [(2, 2), (3, 2), (17551, 1), (113233, 1)],
  PrimeStep.lucas 186302361794557 2 [(2, 2), (3, 1), (7, 1), (31, 1), (71544685789, 1)],
  PrimeStep.lucas 461 2 [(2, 2), (5, 1), (23, 1)],
  PrimeStep.lucas 13831 6 [(2, 1), (3, 1), (5, 1), (461, 1)],
  PrimeStep.lucas 138311 23 [(2, 1), (5, 1), (13831, 1)],
  PrimeStep.lucas 218531381 2 [(2, 2), (5, 1), (79, 1), (138311, 1)],
  PrimeStep.lucas 1311188287 6 [(2, 1), (3, 1), (218531381, 1)],
  PrimeStep.lucas 335336404400251 7 [(2, 1), (3, 1), (5, 3), (11, 1), (31, 1), (1311188287, 1)],
  PrimeStep.lucas 577 5 [(2, 6), (3, 2)],
  PrimeStep.lucas 3463 3 [(2, 1), (3, 1), (577, 1)],
  PrimeStep.lucas 647 5 [(2, 1), (17, 1), (19, 1)],
  PrimeStep.lucas 12941 2 [(2, 2), (5, 1), (647, 1)],
  PrimeStep.lucas 13709 2 [(2, 2), (23, 1), (149, 1)],
  PrimeStep.lucas 109673 3 [(2, 3), (13709, 1)],
  PrimeStep.lucas 344047251006131 2 [(2, 1), (5, 1), (7, 1), (3463, 1), (12941, 1), (109673, 1)],
  PrimeStep.lucas 5233 10 [(2, 4), (3, 1), (109, 1)],
  PrimeStep.lucas 2917 5 [(2, 2), (3, 6)],
  PrimeStep.lucas 4252987 3 [(2, 1), (3, 6), (2917, 1)],
  PrimeStep.lucas 558978706467637 2 [(2, 2), (3, 1), (7, 1), (13, 1), (23, 1), (5233, 1), (4252987, 1)],
  PrimeStep.lucas 1171 2 [(2, 1), (3, 2), (5, 1), (13, 1)],
  PrimeStep.lucas 7027 2 [(2, 1), (3, 1), (1171, 1)],
  PrimeStep.lucas 12071 11 [(2, 1), (5, 1), (17, 1), (71, 1)],
  PrimeStep.lucas 1797716545397921 3 [(2, 5), (5, 1), (7, 1), (127, 1), (149, 1), (7027, 1), (12071, 1)],
  PrimeStep.lucas 22817 3 [(2, 5), (23, 1), (31, 1)],
  PrimeStep.lucas 319439 7 [(2, 1), (7, 1), (22817, 1)],
  PrimeStep.lucas 1873 10 [(2, 4), (3, 2), (13, 1)],
  PrimeStep.lucas 2593 7 [(2, 5), (3, 4)],
  PrimeStep.lucas 116560537 5 [(2, 3), (3, 1), (1873, 1), (2593, 1)],
  PrimeStep.lucas 2755314622026983 5 [(2, 1), (37, 1), (319439, 1), (116560537, 1)],
  PrimeStep.lucas 229 6 [(2, 2), (3, 1), (19, 1)],
  PrimeStep.lucas 177217 5 [(2, 6), (3, 1), (13, 1), (71, 1)],
  PrimeStep.lucas 467 2 [(2, 1), (233, 1)],
  PrimeStep.lucas 2803 2 [(2, 1), (3, 1), (467, 1)],
  PrimeStep.lucas 61667 2 [(2, 1), (11, 1), (2803, 1)],
  PrimeStep.lucas 8633381 3 [(2, 2), (5, 1), (7, 1), (61667, 1)],
  PrimeStep.lucas 57459999510705413 2 [(2, 2), (41, 1), (229, 1), (177217, 1), (8633381, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 2411 6 [(2, 1), (5, 1), (241, 1)],
  PrimeStep.lucas 2753 3 [(2, 6), (43, 1)],
  PrimeStep.lucas 148663 3 [(2, 1), (3, 3), (2753, 1)],
  PrimeStep.lucas 69276959 11 [(2, 1), (233, 1), (148663, 1)],
  PrimeStep.lucas 67777784131382711 7 [(2, 1), (5, 1), (7, 1), (11, 1), (17, 1), (31, 1), (2411, 1), (69276959, 1)],
  PrimeStep.lucas 135555568262765423 5 [(2, 1), (67777784131382711, 1)],
  PrimeStep.lucas 332273 5 [(2, 4), (19, 1), (1093, 1)],
  PrimeStep.lucas 36061 2 [(2, 2), (3, 1), (5, 1), (601, 1)],
  PrimeStep.lucas 576977 3 [(2, 4), (36061, 1)],
  PrimeStep.lucas 4615817 3 [(2, 3), (576977, 1)],
  PrimeStep.lucas 101224949894707 2 [(2, 1), (3, 1), (11, 1), (332273, 1), (4615817, 1)],
  PrimeStep.lucas 392347905791884333 2 [(2, 2), (3, 1), (17, 1), (19, 1), (101224949894707, 1)],
  PrimeStep.lucas 1787 2 [(2, 1), (19, 1), (47, 1)],
  PrimeStep.lucas 1669 2 [(2, 2), (3, 1), (139, 1)],
  PrimeStep.lucas 1471 6 [(2, 1), (3, 1), (5, 1), (7, 2)],
  PrimeStep.lucas 1032643 2 [(2, 1), (3, 3), (13, 1), (1471, 1)],
  PrimeStep.lucas 4130573 2 [(2, 2), (1032643, 1)],
  PrimeStep.lucas 24914649781919 7 [(2, 1), (13, 1), (139, 1), (1669, 1), (4130573, 1)],
  PrimeStep.lucas 445224791602892531 2 [(2, 1), (5, 1), (1787, 1), (24914649781919, 1)],
  PrimeStep.lucas 1597 11 [(2, 2), (3, 1), (7, 1), (19, 1)],
  PrimeStep.lucas 5659 2 [(2, 1), (3, 1), (23, 1), (41, 1)],
  PrimeStep.lucas 2473 5 [(2, 3), (3, 1), (103, 1)],
  PrimeStep.lucas 3412741 7 [(2, 2), (3, 1), (5, 1), (23, 1), (2473, 1)],
  PrimeStep.lucas 925271520193291 2 [(2, 1), (3, 1), (5, 1), (1597, 1), (5659, 1), (3412741, 1)],
  PrimeStep.lucas 986339440526048207 7 [(2, 1), (13, 1), (41, 1), (925271520193291, 1)],
  PrimeStep.lucas 46337 3 [(2, 8), (181, 1)],
  PrimeStep.lucas 617 3 [(2, 3), (7, 1), (11, 1)],
  PrimeStep.lucas 3613 2 [(2, 2), (3, 1), (7, 1), (43, 1)],
  PrimeStep.lucas 124836377 3 [(2, 3), (7, 1), (617, 1), (3613, 1)],
  PrimeStep.lucas 15979056257 3 [(2, 7), (124836377, 1)],
  PrimeStep.lucas 1883632371761869297 5 [(2, 4), (3, 1), (53, 1), (46337, 1), (15979056257, 1)],
  PrimeStep.lucas 2557 2 [(2, 2), (3, 2), (71, 1)],
  PrimeStep.lucas 4217 3 [(2, 3), (17, 1), (31, 1)],
  PrimeStep.lucas 997 7 [(2, 2), (3, 1), (83, 1)],
  PrimeStep.lucas 484543 3 [(2, 1), (3, 5), (997, 1)],
  PrimeStep.lucas 1046178729473 3 [(2, 9), (4217, 1), (484543, 1)],
  PrimeStep.lucas 389178487363957 2 [(2, 2), (3, 1), (31, 1), (1046178729473, 1)],
  PrimeStep.lucas 9951293921896380491 2 [(2, 1), (5, 1), (2557, 1), (389178487363957, 1)],
  PrimeStep.lucas 19902587843792760983 5 [(2, 1), (9951293921896380491, 1)],
  PrimeStep.lucas 431 7 [(2, 1), (5, 1), (43, 1)],
  PrimeStep.lucas 1223 5 [(2, 1), (13, 1), (47, 1)],
  PrimeStep.lucas 259277 2 [(2, 2), (53, 1), (1223, 1)],
  PrimeStep.lucas 571446509 2 [(2, 2), (19, 1), (29, 1), (259277, 1)],
  PrimeStep.lucas 236578854727 3 [(2, 1), (3, 2), (23, 1), (571446509, 1)],
  PrimeStep.lucas 111997870592987087431 12 [(2, 1), (3, 1), (5, 1), (19, 1), (41, 1), (47, 1), (431, 1), (236578854727, 1)],
  PrimeStep.lucas 25763 5 [(2, 1), (11, 1), (1171, 1)],
  PrimeStep.lucas 1117 2 [(2, 2), (3, 2), (31, 1)],
  PrimeStep.lucas 11171 2 [(2, 1), (5, 1), (1117, 1)],
  PrimeStep.lucas 22343 5 [(2, 1), (11171, 1)],
  PrimeStep.lucas 69317 3 [(2, 2), (13, 1), (31, 1), (43, 1)],
  PrimeStep.lucas 22042807 5 [(2, 1), (3, 1), (53, 1), (69317, 1)],
  PrimeStep.lucas 132256843 5 [(2, 1), (3, 1), (22042807, 1)],
  PrimeStep.lucas 23640117145193 3 [(2, 3), (22343, 1), (132256843, 1)],
  PrimeStep.lucas 2140167747772787908127 5 [(2, 1), (7, 1), (251, 1), (25763, 1), (23640117145193, 1)],
  PrimeStep.lucas 257 3 [(2, 8)],
  PrimeStep.lucas 19031 11 [(2, 1), (5, 1), (11, 1), (173, 1)],
  PrimeStep.lucas 6263 5 [(2, 1), (31, 1), (101, 1)],
  PrimeStep.lucas 37579 2 [(2, 1), (3, 1), (6263, 1)],
  PrimeStep.lucas 727 5 [(2, 1), (3, 1), (11, 2)],
  PrimeStep.lucas 111959 7 [(2, 1), (7, 1), (11, 1), (727, 1)],
  PrimeStep.lucas 1152058111 14 [(2, 1), (3, 1), (5, 1), (7, 3), (111959, 1)],
  PrimeStep.lucas 87662666886623079944923 2 [(2, 1), (3, 2), (23, 1), (257, 1), (19031, 1), (37579, 1), (1152058111, 1)]
]
lemma chunk9Bank_ok : checkBank chunk9Bank smallBaseKnown = true := by decide +kernel
def chunk9Known : List ℕ := bankPrimes chunk9Bank smallBaseKnown
lemma chunk9Known_prime : ∀ q ∈ chunk9Known, q.Prime :=
  checkBank_sound chunk9Bank smallBaseKnown smallBaseKnown_prime chunk9Bank_ok
def chunk9Certs : List (ℕ × RCert) :=
[
  (174563, RCert.comp 227),
  (174569, RCert.primeFac [(11, 2), (733, 1), (2861, 1), (344047251006131, 1)] []),
  (174583, RCert.primeFac [(11, 1), (4207079, 1), (5250107, 1), (359379619, 1)] []),
  (174599, RCert.primeFac [(587, 1), (82759, 1), (1797716545397921, 1)] []),
  (174613, RCert.primeFac [(11, 1), (957247, 1), (15788999, 1), (525379229, 1)] []),
  (174617, RCert.primeFac [(313, 1), (5481737869, 1), (50909811703, 1)] []),
  (174649, RCert.primeFac [(11, 1), (14211349, 1), (558978706467637, 1)] []),
  (174653, RCert.primeFac [(443, 1), (3433, 1), (57459999510705413, 1)] []),
  (174659, RCert.primeFac [(4391, 1), (19902587843792760983, 1)] []),
  (174673, RCert.primeFac [(179025297587, 1), (488234205241, 1)] []),
  (174683, RCert.comp 307),
  (174703, RCert.primeFac [(601, 1), (433847, 1), (335336404400251, 1)] []),
  (174719, RCert.comp 379),
  (174737, RCert.primeFac [(11, 1), (71, 1), (111997870592987087431, 1)] []),
  (174739, RCert.comp 197),
  (174767, RCert.primeFac [(11, 1), (41, 1), (103, 1), (1883632371761869297, 1)] []),
  (174773, RCert.primeFac [(14821, 1), (547702229, 1), (10779974063, 1)] []),
  (174787, RCert.comp 277),
  (174799, RCert.primeFac [(43, 1), (9133, 1), (17183, 1), (12971435310709, 1)] []),
  (174829, RCert.primeFac [(179, 1), (177539, 1), (2755314622026983, 1)] []),
  (174859, RCert.primeFac [(101, 1), (409, 1), (991, 1), (19238987, 1), (111215801, 1)] []),
  (174877, RCert.primeFac [(11, 1), (53, 1), (263, 1), (3067, 1), (186302361794557, 1)] []),
  (174883, RCert.comp 179),
  (174893, RCert.primeFac [(223339, 1), (392347905791884333, 1)] []),
  (174907, RCert.primeFac [(23, 1), (103, 1), (109, 1), (4831, 1), (12821, 1), (5479676711, 1)] []),
  (174919, RCert.comp 211),
  (174929, RCert.primeFac [(87662666886623079944923, 1)] []),
  (174943, RCert.primeFac [(11, 1), (8081, 1), (986339440526048207, 1)] []),
  (174949, RCert.comp 137),
  (174983, RCert.comp 233),
  (174989, RCert.primeFac [(59, 1), (211, 1), (70793, 1), (99537738072919, 1)] []),
  (174997, RCert.comp 103),
  (175003, RCert.primeFac [(733, 1), (883, 1), (135555568262765423, 1)] []),
  (175013, RCert.primeFac [(41, 1), (2140167747772787908127, 1)] []),
  (175027, RCert.comp 181),
  (175033, RCert.comp 101),
  (175037, RCert.comp 113),
  (175039, RCert.primeFac [(137, 1), (1439, 1), (445224791602892531, 1)] [])
]
lemma chunk9Range_ok : checkRangeAuto chunk9Known 174558 500 chunk9Certs = true := by decide +kernel
lemma reduced_chunk9 : ReducedDivisorRange 174558 175057 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk9Known chunk9Known_prime 500 174558 chunk9Certs chunk9Range_ok
    r hlo (by omega)

/-! ### Chunk 10: `r ∈ [175058, 175557]` (500 ints, 33 sparse certs, 145 Pratt steps) -/
def chunk10Bank : List PrimeStep :=
[
  PrimeStep.lucas 263 5 [(2, 1), (131, 1)],
  PrimeStep.lucas 431 7 [(2, 1), (5, 1), (43, 1)],
  PrimeStep.lucas 443 2 [(2, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 757 2 [(2, 2), (3, 3), (7, 1)],
  PrimeStep.lucas 373 2 [(2, 2), (3, 1), (31, 1)],
  PrimeStep.lucas 2239 3 [(2, 1), (3, 1), (373, 1)],
  PrimeStep.lucas 2269 2 [(2, 2), (3, 4), (7, 1)],
  PrimeStep.lucas 2351 13 [(2, 1), (5, 2), (47, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 2411 6 [(2, 1), (5, 1), (241, 1)],
  PrimeStep.lucas 3329 3 [(2, 8), (13, 1)],
  PrimeStep.lucas 4297 5 [(2, 3), (3, 1), (179, 1)],
  PrimeStep.lucas 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 15889 21 [(2, 4), (3, 1), (331, 1)],
  PrimeStep.lucas 2087 5 [(2, 1), (7, 1), (149, 1)],
  PrimeStep.lucas 37567 3 [(2, 1), (3, 2), (2087, 1)],
  PrimeStep.lucas 51563 2 [(2, 1), (7, 1), (29, 1), (127, 1)],
  PrimeStep.lucas 401 3 [(2, 4), (5, 2)],
  PrimeStep.lucas 10427 2 [(2, 1), (13, 1), (401, 1)],
  PrimeStep.lucas 83417 3 [(2, 3), (10427, 1)],
  PrimeStep.lucas 857 3 [(2, 3), (107, 1)],
  PrimeStep.lucas 83987 2 [(2, 1), (7, 2), (857, 1)],
  PrimeStep.lucas 123121 17 [(2, 4), (3, 4), (5, 1), (19, 1)],
  PrimeStep.lucas 6449 3 [(2, 4), (13, 1), (31, 1)],
  PrimeStep.lucas 206369 3 [(2, 5), (6449, 1)],
  PrimeStep.lucas 412739 2 [(2, 1), (206369, 1)],
  PrimeStep.lucas 1609 7 [(2, 3), (3, 1), (67, 1)],
  PrimeStep.lucas 16091 6 [(2, 1), (5, 1), (1609, 1)],
  PrimeStep.lucas 32183 5 [(2, 1), (16091, 1)],
  PrimeStep.lucas 965491 10 [(2, 1), (3, 1), (5, 1), (32183, 1)],
  PrimeStep.lucas 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)],
  PrimeStep.lucas 1125143 5 [(2, 1), (19, 1), (29, 1), (1021, 1)],
  PrimeStep.lucas 15373 2 [(2, 2), (3, 2), (7, 1), (61, 1)],
  PrimeStep.lucas 8178437 2 [(2, 2), (7, 1), (19, 1), (15373, 1)],
  PrimeStep.lucas 919 7 [(2, 1), (3, 3), (17, 1)],
  PrimeStep.lucas 3677 2 [(2, 2), (919, 1)],
  PrimeStep.lucas 31107421 2 [(2, 2), (3, 2), (5, 1), (47, 1), (3677, 1)],
  PrimeStep.lucas 659 2 [(2, 1), (7, 1), (47, 1)],
  PrimeStep.lucas 953 3 [(2, 3), (7, 1), (17, 1)],
  PrimeStep.lucas 30497 3 [(2, 5), (953, 1)],
  PrimeStep.lucas 16721139137 3 [(2, 6), (13, 1), (659, 1), (30497, 1)],
  PrimeStep.lucas 1091 2 [(2, 1), (5, 1), (109, 1)],
  PrimeStep.lucas 1871 14 [(2, 1), (5, 1), (11, 1), (17, 1)],
  PrimeStep.lucas 85732963 2 [(2, 1), (3, 1), (7, 1), (1091, 1), (1871, 1)],
  PrimeStep.lucas 24176695567 3 [(2, 1), (3, 1), (47, 1), (85732963, 1)],
  PrimeStep.lucas 641 3 [(2, 7), (5, 1)],
  PrimeStep.lucas 6261289 13 [(2, 3), (3, 1), (11, 1), (37, 1), (641, 1)],
  PrimeStep.lucas 52356898619 2 [(2, 1), (37, 1), (113, 1), (6261289, 1)],
  PrimeStep.lucas 1291 2 [(2, 1), (3, 1), (5, 1), (43, 1)],
  PrimeStep.lucas 1889 3 [(2, 5), (59, 1)],
  PrimeStep.lucas 228393916147 2 [(2, 1), (3, 2), (11, 2), (43, 1), (1291, 1), (1889, 1)],
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.lucas 677 2 [(2, 2), (13, 2)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 1399 13 [(2, 1), (3, 1), (233, 1)],
  PrimeStep.lucas 239510358487 3 [(2, 1), (3, 4), (7, 1), (223, 1), (677, 1), (1399, 1)],
  PrimeStep.lucas 383 5 [(2, 1), (191, 1)],
  PrimeStep.lucas 4597 5 [(2, 2), (3, 1), (383, 1)],
  PrimeStep.lucas 50585389 14 [(2, 2), (3, 1), (7, 1), (131, 1), (4597, 1)],
  PrimeStep.lucas 366845241029 2 [(2, 2), (7, 2), (37, 1), (50585389, 1)],
  PrimeStep.lucas 1217 3 [(2, 6), (19, 1)],
  PrimeStep.lucas 29851 2 [(2, 1), (3, 1), (5, 2), (199, 1)],
  PrimeStep.lucas 179107 2 [(2, 1), (3, 1), (29851, 1)],
  PrimeStep.lucas 1148718864131 2 [(2, 1), (5, 1), (17, 1), (31, 1), (1217, 1), (179107, 1)],
  PrimeStep.lucas 947 2 [(2, 1), (11, 1), (43, 1)],
  PrimeStep.lucas 49957 5 [(2, 2), (3, 1), (23, 1), (181, 1)],
  PrimeStep.lucas 299743 3 [(2, 1), (3, 1), (49957, 1)],
  PrimeStep.lucas 17031397261 6 [(2, 2), (3, 1), (5, 1), (947, 1), (299743, 1)],
  PrimeStep.lucas 1737202520623 3 [(2, 1), (3, 1), (17, 1), (17031397261, 1)],
  PrimeStep.lucas 1803421 2 [(2, 2), (3, 2), (5, 1), (43, 1), (233, 1)],
  PrimeStep.lucas 3647671451441 3 [(2, 4), (5, 1), (131, 1), (193, 1), (1803421, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 12101 3 [(2, 2), (5, 2), (11, 2)],
  PrimeStep.lucas 798667 2 [(2, 1), (3, 1), (11, 1), (12101, 1)],
  PrimeStep.lucas 148123976489 3 [(2, 3), (97, 1), (239, 1), (798667, 1)],
  PrimeStep.lucas 6517454965517 2 [(2, 2), (11, 1), (148123976489, 1)],
  PrimeStep.lucas 4481 3 [(2, 7), (5, 1), (7, 1)],
  PrimeStep.lucas 2177767 5 [(2, 1), (3, 5), (4481, 1)],
  PrimeStep.lucas 39632018705423 10 [(2, 1), (11, 1), (13, 1), (17, 1), (19, 1), (197, 1), (2177767, 1)],
  PrimeStep.lucas 97171 10 [(2, 1), (3, 1), (5, 1), (41, 1), (79, 1)],
  PrimeStep.lucas 37119323 2 [(2, 1), (191, 1), (97171, 1)],
  PrimeStep.lucas 430754227537987 2 [(2, 1), (3, 2), (11, 1), (29, 1), (43, 1), (47, 1), (37119323, 1)],
  PrimeStep.lucas 1723016910151949 2 [(2, 2), (430754227537987, 1)],
  PrimeStep.lucas 283 3 [(2, 1), (3, 1), (47, 1)],
  PrimeStep.lucas 1699 3 [(2, 1), (3, 1), (283, 1)],
  PrimeStep.lucas 14249 3 [(2, 3), (13, 1), (137, 1)],
  PrimeStep.lucas 28499 2 [(2, 1), (14249, 1)],
  PrimeStep.lucas 3391 3 [(2, 1), (3, 1), (5, 1), (113, 1)],
  PrimeStep.lucas 40693 2 [(2, 2), (3, 1), (3391, 1)],
  PrimeStep.lucas 3097385424410197 2 [(2, 2), (3, 1), (131, 1), (1699, 1), (28499, 1), (40693, 1)],
  PrimeStep.lucas 4153 5 [(2, 3), (3, 1), (173, 1)],
  PrimeStep.lucas 24919 3 [(2, 1), (3, 1), (4153, 1)],
  PrimeStep.lucas 773 2 [(2, 2), (193, 1)],
  PrimeStep.lucas 793099 2 [(2, 1), (3, 3), (19, 1), (773, 1)],
  PrimeStep.lucas 10764638284771081 11 [(2, 3), (3, 2), (5, 1), (17, 1), (89, 1), (24919, 1), (793099, 1)],
  PrimeStep.lucas 3359 11 [(2, 1), (23, 1), (73, 1)],
  PrimeStep.lucas 433 5 [(2, 4), (3, 3)],
  PrimeStep.lucas 31267 2 [(2, 1), (3, 4), (193, 1)],
  PrimeStep.lucas 29649558091 2 [(2, 1), (3, 1), (5, 1), (73, 1), (433, 1), (31267, 1)],
  PrimeStep.lucas 19918573125533801 3 [(2, 3), (5, 2), (3359, 1), (29649558091, 1)],
  PrimeStep.lucas 1481 3 [(2, 3), (5, 1), (37, 1)],
  PrimeStep.lucas 7907 2 [(2, 1), (59, 1), (67, 1)],
  PrimeStep.lucas 10789 2 [(2, 2), (3, 1), (29, 1), (31, 1)],
  PrimeStep.lucas 1667 2 [(2, 1), (7, 2), (17, 1)],
  PrimeStep.lucas 40009 11 [(2, 3), (3, 1), (1667, 1)],
  PrimeStep.lucas 90986758292807407 3 [(2, 1), (3, 2), (1481, 1), (7907, 1), (10789, 1), (40009, 1)],
  PrimeStep.lucas 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 863 5 [(2, 1), (431, 1)],
  PrimeStep.lucas 72493 2 [(2, 2), (3, 1), (7, 1), (863, 1)],
  PrimeStep.lucas 909091 7 [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1), (37, 1)],
  PrimeStep.lucas 138999146543549629 6 [(2, 2), (3, 1), (7, 2), (17, 1), (211, 1), (72493, 1), (909091, 1)],
  PrimeStep.lucas 3793 5 [(2, 4), (3, 1), (79, 1)],
  PrimeStep.lucas 15173 2 [(2, 2), (3793, 1)],
  PrimeStep.lucas 2339 2 [(2, 1), (7, 1), (167, 1)],
  PrimeStep.lucas 18713 3 [(2, 3), (2339, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 53089 31 [(2, 5), (3, 1), (7, 1), (79, 1)],
  PrimeStep.lucas 599799523 5 [(2, 1), (3, 1), (7, 1), (269, 1), (53089, 1)],
  PrimeStep.lucas 1703024874944695271 7 [(2, 1), (5, 1), (15173, 1), (18713, 1), (599799523, 1)],
  PrimeStep.lucas 4447 3 [(2, 1), (3, 2), (13, 1), (19, 1)],
  PrimeStep.lucas 1567 3 [(2, 1), (3, 3), (29, 1)],
  PrimeStep.lucas 6269 2 [(2, 2), (1567, 1)],
  PrimeStep.lucas 5203271 13 [(2, 1), (5, 1), (83, 1), (6269, 1)],
  PrimeStep.lucas 4912120597531457 3 [(2, 6), (31, 1), (107, 1), (4447, 1), (5203271, 1)],
  PrimeStep.lucas 1866605827061953661 2 [(2, 2), (5, 1), (19, 1), (4912120597531457, 1)],
  PrimeStep.lucas 138461 2 [(2, 2), (5, 1), (7, 1), (23, 1), (43, 1)],
  PrimeStep.lucas 193845401 3 [(2, 3), (5, 2), (7, 1), (138461, 1)],
  PrimeStep.lucas 7229 2 [(2, 2), (13, 1), (139, 1)],
  PrimeStep.lucas 881939 2 [(2, 1), (61, 1), (7229, 1)],
  PrimeStep.lucas 68193287359 12 [(2, 1), (3, 1), (7, 2), (263, 1), (881939, 1)],
  PrimeStep.lucas 26437910267227171919 13 [(2, 1), (193845401, 1), (68193287359, 1)],
  PrimeStep.lucas 461 2 [(2, 2), (5, 1), (23, 1)],
  PrimeStep.lucas 8093 2 [(2, 2), (7, 1), (17, 2)],
  PrimeStep.lucas 4111 12 [(2, 1), (3, 1), (5, 1), (137, 1)],
  PrimeStep.lucas 49333 2 [(2, 2), (3, 1), (4111, 1)],
  PrimeStep.lucas 1039 3 [(2, 1), (3, 1), (173, 1)],
  PrimeStep.lucas 3790273 10 [(2, 6), (3, 1), (19, 1), (1039, 1)],
  PrimeStep.lucas 37902731 2 [(2, 1), (5, 1), (3790273, 1)],
  PrimeStep.lucas 88234890731092447872793 11 [(2, 3), (3, 1), (17, 1), (31, 1), (461, 1), (8093, 1), (49333, 1), (37902731, 1)],
  PrimeStep.lucas 521 3 [(2, 3), (5, 1), (13, 1)],
  PrimeStep.lucas 12611 2 [(2, 1), (5, 1), (13, 1), (97, 1)],
  PrimeStep.lucas 11321 3 [(2, 3), (5, 1), (283, 1)],
  PrimeStep.lucas 249650693 2 [(2, 2), (37, 1), (149, 1), (11321, 1)],
  PrimeStep.lucas 297084324671 7 [(2, 1), (5, 1), (7, 1), (17, 1), (249650693, 1)],
  PrimeStep.lucas 88259025207165110742817 10 [(2, 5), (3, 2), (157, 1), (521, 1), (12611, 1), (297084324671, 1)]
]
lemma chunk10Bank_ok : checkBank chunk10Bank smallBaseKnown = true := by decide +kernel
def chunk10Known : List ℕ := bankPrimes chunk10Bank smallBaseKnown
lemma chunk10Known_prime : ∀ q ∈ chunk10Known, q.Prime :=
  checkBank_sound chunk10Bank smallBaseKnown smallBaseKnown_prime chunk10Bank_ok
def chunk10Certs : List (ℕ × RCert) :=
[
  (175067, RCert.primeFac [(11, 1), (179, 1), (1125143, 1), (39632018705423, 1)] []),
  (175069, RCert.primeFac [(431, 1), (2239, 1), (90986758292807407, 1)] []),
  (175079, RCert.primeFac [(51563, 1), (1703024874944695271, 1)] []),
  (175093, RCert.comp 311),
  (175103, RCert.primeFac [(23, 1), (16721139137, 1), (228393916147, 1)] []),
  (175129, RCert.primeFac [(239510358487, 1), (366845241029, 1)] []),
  (175163, RCert.comp 109),
  (175177, RCert.comp 283),
  (175187, RCert.comp 239),
  (175207, RCert.comp 241),
  (175223, RCert.comp 137),
  (175229, RCert.primeFac [(11, 1), (23, 1), (43, 1), (443, 1), (15889, 1), (1148718864131, 1)] []),
  (175249, RCert.comp 173),
  (175277, RCert.primeFac [(3329, 1), (26437910267227171919, 1)] []),
  (175297, RCert.comp 307),
  (175303, RCert.primeFac [(8178437, 1), (10764638284771081, 1)] []),
  (175319, RCert.comp 199),
  (175327, RCert.primeFac [(53, 1), (83417, 1), (19918573125533801, 1)] []),
  (175333, RCert.primeFac [(23, 1), (2351, 1), (31107421, 1), (52356898619, 1)] []),
  (175349, RCert.primeFac [(757, 1), (37567, 1), (3097385424410197, 1)] []),
  (175369, RCert.comp 157),
  (175387, RCert.comp 127),
  (175403, RCert.primeFac [(263, 1), (2411, 1), (138999146543549629, 1)] []),
  (175433, RCert.primeFac [(53, 1), (965491, 1), (1723016910151949, 1)] []),
  (175447, RCert.primeFac [(71, 1), (2269, 1), (83987, 1), (6517454965517, 1)] []),
  (175453, RCert.primeFac [(24176695567, 1), (3647671451441, 1)] []),
  (175489, RCert.comp 113),
  (175493, RCert.primeFac [(11, 1), (4297, 1), (1866605827061953661, 1)] []),
  (175499, RCert.primeFac [(88234890731092447872793, 1)] []),
  (175507, RCert.comp 293),
  (175517, RCert.comp 167),
  (175523, RCert.primeFac [(88259025207165110742817, 1)] []),
  (175543, RCert.primeFac [(123121, 1), (412739, 1), (1737202520623, 1)] [])
]
lemma chunk10Range_ok : checkRangeAuto chunk10Known 175058 500 chunk10Certs = true := by decide +kernel
lemma reduced_chunk10 : ReducedDivisorRange 175058 175557 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk10Known chunk10Known_prime 500 175058 chunk10Certs chunk10Range_ok
    r hlo (by omega)

/-! ### Chunk 11: `r ∈ [175558, 176057]` (500 ints, 37 sparse certs, 194 Pratt steps) -/
def chunk11Bank : List PrimeStep :=
[
  PrimeStep.lucas 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.lucas 373 2 [(2, 2), (3, 1), (31, 1)],
  PrimeStep.lucas 953 3 [(2, 3), (7, 1), (17, 1)],
  PrimeStep.lucas 1039 3 [(2, 1), (3, 1), (173, 1)],
  PrimeStep.lucas 307 5 [(2, 1), (3, 2), (17, 1)],
  PrimeStep.lucas 1229 2 [(2, 2), (307, 1)],
  PrimeStep.lucas 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)],
  PrimeStep.lucas 5711 19 [(2, 1), (5, 1), (571, 1)],
  PrimeStep.lucas 1693 2 [(2, 2), (3, 2), (47, 1)],
  PrimeStep.lucas 10159 3 [(2, 1), (3, 1), (1693, 1)],
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 1109 2 [(2, 2), (277, 1)],
  PrimeStep.lucas 19963 2 [(2, 1), (3, 2), (1109, 1)],
  PrimeStep.lucas 30941 2 [(2, 2), (5, 1), (7, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 2753 3 [(2, 6), (43, 1)],
  PrimeStep.lucas 33037 2 [(2, 2), (3, 1), (2753, 1)],
  PrimeStep.lucas 82237 5 [(2, 2), (3, 1), (7, 1), (11, 1), (89, 1)],
  PrimeStep.lucas 17491 3 [(2, 1), (3, 1), (5, 1), (11, 1), (53, 1)],
  PrimeStep.lucas 524731 3 [(2, 1), (3, 1), (5, 1), (17491, 1)],
  PrimeStep.lucas 2683 2 [(2, 1), (3, 2), (149, 1)],
  PrimeStep.lucas 525869 2 [(2, 2), (7, 2), (2683, 1)],
  PrimeStep.lucas 1423 3 [(2, 1), (3, 2), (79, 1)],
  PrimeStep.lucas 1721831 13 [(2, 1), (5, 1), (11, 2), (1423, 1)],
  PrimeStep.lucas 227 2 [(2, 1), (113, 1)],
  PrimeStep.lucas 317 2 [(2, 2), (79, 1)],
  PrimeStep.lucas 3885787 2 [(2, 1), (3, 3), (227, 1), (317, 1)],
  PrimeStep.lucas 6199201 13 [(2, 5), (3, 3), (5, 2), (7, 1), (41, 1)],
  PrimeStep.lucas 397 5 [(2, 2), (3, 2), (11, 1)],
  PrimeStep.lucas 2376443 2 [(2, 1), (41, 1), (73, 1), (397, 1)],
  PrimeStep.lucas 14258659 2 [(2, 1), (3, 1), (2376443, 1)],
  PrimeStep.lucas 1373 2 [(2, 2), (7, 3)],
  PrimeStep.lucas 2119913 3 [(2, 3), (193, 1), (1373, 1)],
  PrimeStep.lucas 76316869 2 [(2, 2), (3, 2), (2119913, 1)],
  PrimeStep.lucas 57751 6 [(2, 1), (3, 1), (5, 3), (7, 1), (11, 1)],
  PrimeStep.lucas 85933489 13 [(2, 4), (3, 1), (31, 1), (57751, 1)],
  PrimeStep.lucas 7211 2 [(2, 1), (5, 1), (7, 1), (103, 1)],
  PrimeStep.lucas 106405517 2 [(2, 2), (7, 1), (17, 1), (31, 1), (7211, 1)],
  PrimeStep.lucas 487 3 [(2, 1), (3, 5)],
  PrimeStep.lucas 37987 5 [(2, 1), (3, 1), (13, 1), (487, 1)],
  PrimeStep.lucas 140172031 3 [(2, 1), (3, 2), (5, 1), (41, 1), (37987, 1)],
  PrimeStep.lucas 2053 2 [(2, 2), (3, 3), (19, 1)],
  PrimeStep.lucas 322349743 7 [(2, 1), (3, 2), (11, 1), (13, 1), (61, 1), (2053, 1)],
  PrimeStep.lucas 9929 3 [(2, 3), (17, 1), (73, 1)],
  PrimeStep.lucas 673682651 2 [(2, 1), (5, 2), (23, 1), (59, 1), (9929, 1)],
  PrimeStep.lucas 1563101 3 [(2, 2), (5, 2), (7, 2), (11, 1), (29, 1)],
  PrimeStep.lucas 675259633 5 [(2, 4), (3, 3), (1563101, 1)],
  PrimeStep.lucas 419 2 [(2, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 75641 3 [(2, 3), (5, 1), (31, 1), (61, 1)],
  PrimeStep.lucas 7226136013 2 [(2, 2), (3, 1), (19, 1), (419, 1), (75641, 1)],
  PrimeStep.lucas 1013 3 [(2, 2), (11, 1), (23, 1)],
  PrimeStep.lucas 12157 2 [(2, 2), (3, 1), (1013, 1)],
  PrimeStep.lucas 1134004961 3 [(2, 5), (5, 1), (11, 1), (53, 1), (12157, 1)],
  PrimeStep.lucas 13608059533 5 [(2, 2), (3, 1), (1134004961, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 3229 6 [(2, 2), (3, 1), (269, 1)],
  PrimeStep.lucas 251 6 [(2, 1), (5, 3)],
  PrimeStep.lucas 4519 3 [(2, 1), (3, 2), (251, 1)],
  PrimeStep.lucas 233469617 3 [(2, 4), (3229, 1), (4519, 1)],
  PrimeStep.lucas 25214718637 6 [(2, 2), (3, 3), (233469617, 1)],
  PrimeStep.lucas 313 10 [(2, 3), (3, 1), (13, 1)],
  PrimeStep.lucas 2467 2 [(2, 1), (3, 2), (137, 1)],
  PrimeStep.lucas 222385249 13 [(2, 5), (3, 2), (313, 1), (2467, 1)],
  PrimeStep.lucas 184134986173 5 [(2, 2), (3, 2), (23, 1), (222385249, 1)],
  PrimeStep.lucas 2237 2 [(2, 2), (13, 1), (43, 1)],
  PrimeStep.lucas 347 2 [(2, 1), (173, 1)],
  PrimeStep.lucas 1511533 5 [(2, 2), (3, 2), (11, 2), (347, 1)],
  PrimeStep.lucas 676259864201 3 [(2, 3), (5, 2), (2237, 1), (1511533, 1)],
  PrimeStep.lucas 29017 5 [(2, 3), (3, 2), (13, 1), (31, 1)],
  PrimeStep.lucas 1534138075441 7 [(2, 4), (3, 4), (5, 1), (41, 1), (199, 1), (29017, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 479 13 [(2, 1), (239, 1)],
  PrimeStep.lucas 5749 2 [(2, 2), (3, 1), (479, 1)],
  PrimeStep.lucas 661 2 [(2, 2), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 5580163 2 [(2, 1), (3, 2), (7, 1), (67, 1), (661, 1)],
  PrimeStep.lucas 2245624996091 6 [(2, 1), (5, 1), (7, 1), (5749, 1), (5580163, 1)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 467 2 [(2, 1), (233, 1)],
  PrimeStep.lucas 55033241401 13 [(2, 3), (3, 3), (5, 2), (139, 1), (157, 1), (467, 1)],
  PrimeStep.lucas 6493922485319 11 [(2, 1), (59, 1), (55033241401, 1)],
  PrimeStep.lucas 1249 7 [(2, 5), (3, 1), (13, 1)],
  PrimeStep.lucas 42467 5 [(2, 1), (17, 1), (1249, 1)],
  PrimeStep.lucas 966039317 2 [(2, 2), (11, 2), (47, 1), (42467, 1)],
  PrimeStep.lucas 8207470037233 5 [(2, 4), (3, 2), (59, 1), (966039317, 1)],
  PrimeStep.lucas 771569 3 [(2, 4), (7, 1), (83, 2)],
  PrimeStep.lucas 281 3 [(2, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 1632611 2 [(2, 1), (5, 1), (7, 1), (83, 1), (281, 1)],
  PrimeStep.lucas 15116064439909 6 [(2, 2), (3, 1), (771569, 1), (1632611, 1)],
  PrimeStep.lucas 1499 2 [(2, 1), (7, 1), (107, 1)],
  PrimeStep.lucas 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 6737 3 [(2, 4), (421, 1)],
  PrimeStep.lucas 229 6 [(2, 2), (3, 1), (19, 1)],
  PrimeStep.lucas 189613 2 [(2, 2), (3, 2), (23, 1), (229, 1)],
  PrimeStep.lucas 57445702461571 7 [(2, 1), (3, 1), (5, 1), (1499, 1), (6737, 1), (189613, 1)],
  PrimeStep.lucas 733 6 [(2, 2), (3, 1), (61, 1)],
  PrimeStep.lucas 15731 2 [(2, 1), (5, 1), (11, 2), (13, 1)],
  PrimeStep.lucas 90999018136339 2 [(2, 1), (3, 1), (13, 1), (23, 1), (53, 1), (83, 1), (733, 1), (15731, 1)],
  PrimeStep.lucas 457 13 [(2, 3), (3, 1), (19, 1)],
  PrimeStep.lucas 98713 5 [(2, 3), (3, 3), (457, 1)],
  PrimeStep.lucas 2243 2 [(2, 1), (19, 1), (59, 1)],
  PrimeStep.lucas 1350287 5 [(2, 1), (7, 1), (43, 1), (2243, 1)],
  PrimeStep.lucas 35107463 5 [(2, 1), (13, 1), (1350287, 1)],
  PrimeStep.lucas 131691393814523 2 [(2, 1), (19, 1), (98713, 1), (35107463, 1)],
  PrimeStep.lucas 4561 11 [(2, 4), (3, 1), (5, 1), (19, 1)],
  PrimeStep.lucas 237173 2 [(2, 2), (13, 1), (4561, 1)],
  PrimeStep.lucas 244762537 7 [(2, 3), (3, 1), (43, 1), (237173, 1)],
  PrimeStep.lucas 384277183091 2 [(2, 1), (5, 1), (157, 1), (244762537, 1)],
  PrimeStep.lucas 1916774589257909 2 [(2, 2), (29, 1), (43, 1), (384277183091, 1)],
  PrimeStep.lucas 19739 2 [(2, 1), (71, 1), (139, 1)],
  PrimeStep.lucas 1559 19 [(2, 1), (19, 1), (41, 1)],
  PrimeStep.lucas 299329 11 [(2, 6), (3, 1), (1559, 1)],
  PrimeStep.lucas 96383939 2 [(2, 1), (7, 1), (23, 1), (299329, 1)],
  PrimeStep.lucas 7517947243 3 [(2, 1), (3, 1), (13, 1), (96383939, 1)],
  PrimeStep.lucas 947261352619 2 [(2, 1), (3, 2), (7, 1), (7517947243, 1)],
  PrimeStep.lucas 37395983678692883 2 [(2, 1), (19739, 1), (947261352619, 1)],
  PrimeStep.lucas 74791967357385767 5 [(2, 1), (37395983678692883, 1)],
  PrimeStep.lucas 443 2 [(2, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 809 3 [(2, 3), (101, 1)],
  PrimeStep.lucas 1619 2 [(2, 1), (809, 1)],
  PrimeStep.lucas 106057453 2 [(2, 2), (3, 1), (53, 1), (103, 1), (1619, 1)],
  PrimeStep.lucas 152722732321 35 [(2, 5), (3, 2), (5, 1), (106057453, 1)],
  PrimeStep.lucas 396194533968996769 7 [(2, 5), (3, 1), (61, 1), (443, 1), (152722732321, 1)],
  PrimeStep.lucas 3821 3 [(2, 2), (5, 1), (191, 1)],
  PrimeStep.lucas 827 2 [(2, 1), (7, 1), (59, 1)],
  PrimeStep.lucas 2383 5 [(2, 1), (3, 1), (397, 1)],
  PrimeStep.lucas 11824447 3 [(2, 1), (3, 1), (827, 1), (2383, 1)],
  PrimeStep.lucas 189191153 3 [(2, 4), (11824447, 1)],
  PrimeStep.lucas 82108960403 5 [(2, 1), (7, 1), (31, 1), (189191153, 1)],
  PrimeStep.lucas 764266590636866269 2 [(2, 2), (3, 1), (7, 1), (29, 1), (3821, 1), (82108960403, 1)],
  PrimeStep.lucas 6553 10 [(2, 3), (3, 2), (7, 1), (13, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 503 5 [(2, 1), (251, 1)],
  PrimeStep.lucas 5091367 3 [(2, 1), (3, 1), (7, 1), (241, 1), (503, 1)],
  PrimeStep.lucas 15213859945657 5 [(2, 3), (3, 1), (19, 1), (6553, 1), (5091367, 1)],
  PrimeStep.lucas 2868573292753627351 7 [(2, 1), (3, 2), (5, 2), (419, 1), (15213859945657, 1)],
  PrimeStep.lucas 34019 2 [(2, 1), (73, 1), (233, 1)],
  PrimeStep.lucas 3037 2 [(2, 2), (3, 1), (11, 1), (23, 1)],
  PrimeStep.lucas 72889 7 [(2, 3), (3, 1), (3037, 1)],
  PrimeStep.lucas 728891 6 [(2, 1), (5, 1), (72889, 1)],
  PrimeStep.lucas 1457783 5 [(2, 1), (728891, 1)],
  PrimeStep.lucas 892661757787 2 [(2, 1), (3, 2), (34019, 1), (1457783, 1)],
  PrimeStep.lucas 26779852733611 14 [(2, 1), (3, 1), (5, 1), (892661757787, 1)],
  PrimeStep.lucas 4341871083405818653 2 [(2, 2), (3, 1), (59, 1), (229, 1), (26779852733611, 1)],
  PrimeStep.lucas 857 3 [(2, 3), (107, 1)],
  PrimeStep.lucas 1847 5 [(2, 1), (13, 1), (71, 1)],
  PrimeStep.lucas 1259 2 [(2, 1), (17, 1), (37, 1)],
  PrimeStep.lucas 17627 2 [(2, 1), (7, 1), (1259, 1)],
  PrimeStep.lucas 787 2 [(2, 1), (3, 1), (131, 1)],
  PrimeStep.lucas 83423 5 [(2, 1), (53, 1), (787, 1)],
  PrimeStep.lucas 166847 5 [(2, 1), (83423, 1)],
  PrimeStep.lucas 85358961827369312737 10 [(2, 5), (3, 1), (191, 1), (857, 1), (1847, 1), (17627, 1), (166847, 1)],
  PrimeStep.lucas 2659 2 [(2, 1), (3, 1), (443, 1)],
  PrimeStep.lucas 389 2 [(2, 2), (97, 1)],
  PrimeStep.lucas 499 7 [(2, 1), (3, 1), (83, 1)],
  PrimeStep.lucas 6211553 3 [(2, 5), (389, 1), (499, 1)],
  PrimeStep.lucas 11329 7 [(2, 6), (3, 1), (59, 1)],
  PrimeStep.lucas 46861 6 [(2, 2), (3, 1), (5, 1), (11, 1), (71, 1)],
  PrimeStep.lucas 1874441 3 [(2, 3), (5, 1), (46861, 1)],
  PrimeStep.lucas 297297589247 7 [(2, 1), (7, 1), (11329, 1), (1874441, 1)],
  PrimeStep.lucas 88385785351170152426443 2 [(2, 1), (3, 2), (2659, 1), (6211553, 1), (297297589247, 1)],
  PrimeStep.lucas 257 3 [(2, 8)],
  PrimeStep.lucas 557 2 [(2, 2), (139, 1)],
  PrimeStep.lucas 509 2 [(2, 2), (127, 1)],
  PrimeStep.lucas 7127 5 [(2, 1), (7, 1), (509, 1)],
  PrimeStep.lucas 27329 3 [(2, 6), (7, 1), (61, 1)],
  PrimeStep.lucas 1831 3 [(2, 1), (3, 1), (5, 1), (61, 1)],
  PrimeStep.lucas 468737 3 [(2, 8), (1831, 1)],
  PrimeStep.lucas 88399875426613156040357 3 [(2, 2), (19, 1), (89, 1), (257, 1), (557, 1), (7127, 1), (27329, 1), (468737, 1)],
  PrimeStep.lucas 10453 5 [(2, 2), (3, 1), (13, 1), (67, 1)],
  PrimeStep.lucas 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)],
  PrimeStep.lucas 347051 2 [(2, 1), (5, 2), (11, 1), (631, 1)],
  PrimeStep.lucas 80677 2 [(2, 2), (3, 5), (83, 1)],
  PrimeStep.lucas 322709 2 [(2, 2), (80677, 1)],
  PrimeStep.lucas 645419 2 [(2, 1), (322709, 1)],
  PrimeStep.lucas 5949472343 5 [(2, 1), (11, 1), (419, 1), (645419, 1)],
  PrimeStep.lucas 297473617151 7 [(2, 1), (5, 2), (5949472343, 1)],
  PrimeStep.lucas 88490481297512705025347 2 [(2, 1), (41, 1), (10453, 1), (347051, 1), (297473617151, 1)],
  PrimeStep.lucas 13001 3 [(2, 3), (5, 3), (13, 1)],
  PrimeStep.lucas 29989 2 [(2, 2), (3, 2), (7, 2), (17, 1)],
  PrimeStep.lucas 80911 3 [(2, 1), (3, 2), (5, 1), (29, 1), (31, 1)],
  PrimeStep.lucas 919169 3 [(2, 7), (43, 1), (167, 1)],
  PrimeStep.lucas 88496523339027869216453 2 [(2, 2), (7, 1), (109, 1), (13001, 1), (29989, 1), (80911, 1), (919169, 1)],
  PrimeStep.lucas 11939 2 [(2, 1), (47, 1), (127, 1)],
  PrimeStep.lucas 26863 5 [(2, 1), (3, 1), (11, 2), (37, 1)],
  PrimeStep.lucas 6380251 12 [(2, 1), (3, 1), (5, 3), (47, 1), (181, 1)],
  PrimeStep.lucas 867714137 3 [(2, 3), (17, 1), (6380251, 1)],
  PrimeStep.lucas 88581133578089592538337 3 [(2, 5), (7, 3), (29, 1), (11939, 1), (26863, 1), (867714137, 1)],
  PrimeStep.lucas 349 2 [(2, 2), (3, 1), (29, 1)],
  PrimeStep.lucas 4532813 2 [(2, 2), (17, 1), (191, 1), (349, 1)],
  PrimeStep.lucas 2610900289 11 [(2, 6), (3, 2), (4532813, 1)],
  PrimeStep.lucas 409 21 [(2, 3), (3, 1), (17, 1)],
  PrimeStep.lucas 591653 2 [(2, 2), (23, 1), (59, 1), (109, 1)],
  PrimeStep.lucas 7259582311 3 [(2, 1), (3, 1), (5, 1), (409, 1), (591653, 1)],
  PrimeStep.lucas 88591208918504144146447 3 [(2, 1), (3, 1), (19, 1), (41, 1), (2610900289, 1), (7259582311, 1)]
]
lemma chunk11Bank_ok : checkBank chunk11Bank smallBaseKnown = true := by decide +kernel
def chunk11Known : List ℕ := bankPrimes chunk11Bank smallBaseKnown
lemma chunk11Known_prime : ∀ q ∈ chunk11Known, q.Prime :=
  checkBank_sound chunk11Bank smallBaseKnown smallBaseKnown_prime chunk11Bank_ok
def chunk11Certs : List (ℕ × RCert) :=
[
  (175573, RCert.primeFac [(11, 1), (43, 2), (4341871083405818653, 1)] []),
  (175577, RCert.comp 337),
  (175613, RCert.comp 151),
  (175633, RCert.primeFac [(13608059533, 1), (6493922485319, 1)] []),
  (175649, RCert.primeFac [(88385785351170152426443, 1)] []),
  (175657, RCert.comp 269),
  (175663, RCert.primeFac [(88399875426613156040357, 1)] []),
  (175699, RCert.primeFac [(1229, 1), (106405517, 1), (676259864201, 1)] []),
  (175709, RCert.primeFac [(43, 1), (19963, 1), (14258659, 1), (7226136013, 1)] []),
  (175717, RCert.comp 199),
  (175723, RCert.primeFac [(67, 1), (127, 1), (139, 1), (74791967357385767, 1)] []),
  (175727, RCert.primeFac [(11, 1), (127, 1), (33037, 1), (1916774589257909, 1)] []),
  (175753, RCert.primeFac [(88490481297512705025347, 1)] []),
  (175759, RCert.primeFac [(88496523339027869216453, 1)] []),
  (175783, RCert.primeFac [(179, 1), (322349743, 1), (1534138075441, 1)] []),
  (175793, RCert.comp 367),
  (175817, RCert.comp 109),
  (175823, RCert.comp 193),
  (175829, RCert.primeFac [(157, 1), (6199201, 1), (90999018136339, 1)] []),
  (175837, RCert.primeFac [(11, 1), (140172031, 1), (57445702461571, 1)] []),
  (175843, RCert.primeFac [(88581133578089592538337, 1)] []),
  (175853, RCert.primeFac [(88591208918504144146447, 1)] []),
  (175859, RCert.primeFac [(11, 1), (223, 1), (373, 1), (525869, 1), (184134986173, 1)] []),
  (175873, RCert.primeFac [(23, 1), (71, 2), (764266590636866269, 1)] []),
  (175909, RCert.primeFac [(10159, 1), (3885787, 1), (2245624996091, 1)] []),
  (175919, RCert.primeFac [(23, 1), (5711, 1), (82237, 1), (8207470037233, 1)] []),
  (175937, RCert.primeFac [(41, 1), (53, 1), (103, 1), (396194533968996769, 1)] []),
  (175949, RCert.primeFac [(1039, 1), (85358961827369312737, 1)] []),
  (175957, RCert.comp 179),
  (175963, RCert.primeFac [(53, 1), (211, 1), (524731, 1), (15116064439909, 1)] []),
  (175969, RCert.comp 149),
  (175979, RCert.primeFac [(673682651, 1), (131691393814523, 1)] []),
  (175993, RCert.primeFac [(1721831, 1), (76316869, 1), (675259633, 1)] []),
  (176017, RCert.primeFac [(30941, 1), (2868573292753627351, 1)] []),
  (176027, RCert.comp 103),
  (176039, RCert.comp 401),
  (176053, RCert.primeFac [(43, 1), (953, 1), (85933489, 1), (25214718637, 1)] [])
]
lemma chunk11Range_ok : checkRangeAuto chunk11Known 175558 500 chunk11Certs = true := by decide +kernel
lemma reduced_chunk11 : ReducedDivisorRange 175558 176057 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk11Known chunk11Known_prime 500 175558 chunk11Certs chunk11Range_ok
    r hlo (by omega)

/-! ### Chunk 12: `r ∈ [176058, 176557]` (500 ints, 41 sparse certs, 282 Pratt steps) -/
def chunk12Bank : List PrimeStep :=
[
  PrimeStep.lucas 263 5 [(2, 1), (131, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 379 2 [(2, 1), (3, 3), (7, 1)],
  PrimeStep.lucas 491 2 [(2, 1), (5, 1), (7, 2)],
  PrimeStep.lucas 1009 11 [(2, 4), (3, 2), (7, 1)],
  PrimeStep.lucas 1181 7 [(2, 2), (5, 1), (59, 1)],
  PrimeStep.lucas 373 2 [(2, 2), (3, 1), (31, 1)],
  PrimeStep.lucas 1493 2 [(2, 2), (373, 1)],
  PrimeStep.lucas 2087 5 [(2, 1), (7, 1), (149, 1)],
  PrimeStep.lucas 2719 3 [(2, 1), (3, 2), (151, 1)],
  PrimeStep.lucas 601 7 [(2, 3), (3, 1), (5, 2)],
  PrimeStep.lucas 3607 5 [(2, 1), (3, 1), (601, 1)],
  PrimeStep.lucas 3673 5 [(2, 3), (3, 3), (17, 1)],
  PrimeStep.lucas 3943 3 [(2, 1), (3, 3), (73, 1)],
  PrimeStep.lucas 1753 7 [(2, 3), (3, 1), (73, 1)],
  PrimeStep.lucas 7013 2 [(2, 2), (1753, 1)],
  PrimeStep.lucas 313 10 [(2, 3), (3, 1), (13, 1)],
  PrimeStep.lucas 1879 6 [(2, 1), (3, 1), (313, 1)],
  PrimeStep.lucas 7517 2 [(2, 2), (1879, 1)],
  PrimeStep.lucas 8237 2 [(2, 2), (29, 1), (71, 1)],
  PrimeStep.lucas 8269 2 [(2, 2), (3, 1), (13, 1), (53, 1)],
  PrimeStep.lucas 9697 10 [(2, 5), (3, 1), (101, 1)],
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 1109 2 [(2, 2), (277, 1)],
  PrimeStep.lucas 19963 2 [(2, 1), (3, 2), (1109, 1)],
  PrimeStep.lucas 21757 5 [(2, 2), (3, 1), (7, 2), (37, 1)],
  PrimeStep.lucas 2953 13 [(2, 3), (3, 2), (41, 1)],
  PrimeStep.lucas 29531 2 [(2, 1), (5, 1), (2953, 1)],
  PrimeStep.lucas 59063 5 [(2, 1), (29531, 1)],
  PrimeStep.lucas 2029 2 [(2, 2), (3, 1), (13, 2)],
  PrimeStep.lucas 8117 2 [(2, 2), (2029, 1)],
  PrimeStep.lucas 64937 3 [(2, 3), (8117, 1)],
  PrimeStep.lucas 86743 3 [(2, 1), (3, 2), (61, 1), (79, 1)],
  PrimeStep.lucas 95419 3 [(2, 1), (3, 4), (19, 1), (31, 1)],
  PrimeStep.lucas 101081 6 [(2, 3), (5, 1), (7, 1), (19, 2)],
  PrimeStep.lucas 111301 6 [(2, 2), (3, 1), (5, 2), (7, 1), (53, 1)],
  PrimeStep.lucas 509 2 [(2, 2), (127, 1)],
  PrimeStep.lucas 117071 11 [(2, 1), (5, 1), (23, 1), (509, 1)],
  PrimeStep.lucas 227 2 [(2, 1), (113, 1)],
  PrimeStep.lucas 202031 7 [(2, 1), (5, 1), (89, 1), (227, 1)],
  PrimeStep.lucas 271 6 [(2, 1), (3, 3), (5, 1)],
  PrimeStep.lucas 381569 3 [(2, 7), (11, 1), (271, 1)],
  PrimeStep.lucas 504323 2 [(2, 1), (7, 1), (13, 1), (17, 1), (163, 1)],
  PrimeStep.lucas 443 2 [(2, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)],
  PrimeStep.lucas 505907 2 [(2, 1), (443, 1), (571, 1)],
  PrimeStep.lucas 1663 3 [(2, 1), (3, 1), (277, 1)],
  PrimeStep.lucas 655223 5 [(2, 1), (197, 1), (1663, 1)],
  PrimeStep.lucas 1321 13 [(2, 3), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 760897 10 [(2, 6), (3, 2), (1321, 1)],
  PrimeStep.lucas 691 3 [(2, 1), (3, 1), (5, 1), (23, 1)],
  PrimeStep.lucas 160313 3 [(2, 3), (29, 1), (691, 1)],
  PrimeStep.lucas 961879 3 [(2, 1), (3, 1), (160313, 1)],
  PrimeStep.lucas 33331 3 [(2, 1), (3, 1), (5, 1), (11, 1), (101, 1)],
  PrimeStep.lucas 999931 3 [(2, 1), (3, 1), (5, 1), (33331, 1)],
  PrimeStep.lucas 16921 17 [(2, 3), (3, 2), (5, 1), (47, 1)],
  PrimeStep.lucas 1184471 7 [(2, 1), (5, 1), (7, 1), (16921, 1)],
  PrimeStep.lucas 16763 2 [(2, 1), (17, 2), (29, 1)],
  PrimeStep.lucas 1508671 6 [(2, 1), (3, 2), (5, 1), (16763, 1)],
  PrimeStep.lucas 4049 3 [(2, 4), (11, 1), (23, 1)],
  PrimeStep.lucas 1514327 5 [(2, 1), (11, 1), (17, 1), (4049, 1)],
  PrimeStep.lucas 16901 2 [(2, 2), (5, 2), (13, 2)],
  PrimeStep.lucas 1723903 3 [(2, 1), (3, 1), (17, 1), (16901, 1)],
  PrimeStep.lucas 971 6 [(2, 1), (5, 1), (97, 1)],
  PrimeStep.lucas 2297387 2 [(2, 1), (7, 1), (13, 2), (971, 1)],
  PrimeStep.lucas 521 3 [(2, 3), (5, 1), (13, 1)],
  PrimeStep.lucas 41681 3 [(2, 4), (5, 1), (521, 1)],
  PrimeStep.lucas 5085083 2 [(2, 1), (61, 1), (41681, 1)],
  PrimeStep.lucas 643 11 [(2, 1), (3, 1), (107, 1)],
  PrimeStep.lucas 253343 5 [(2, 1), (197, 1), (643, 1)],
  PrimeStep.lucas 6586919 11 [(2, 1), (13, 1), (253343, 1)],
  PrimeStep.lucas 659 2 [(2, 1), (7, 1), (47, 1)],
  PrimeStep.lucas 67219 11 [(2, 1), (3, 1), (17, 1), (659, 1)],
  PrimeStep.lucas 11964983 5 [(2, 1), (89, 1), (67219, 1)],
  PrimeStep.lucas 84011 6 [(2, 1), (5, 1), (31, 1), (271, 1)],
  PrimeStep.lucas 168023 5 [(2, 1), (84011, 1)],
  PrimeStep.lucas 24531359 13 [(2, 1), (73, 1), (168023, 1)],
  PrimeStep.lucas 3499 2 [(2, 1), (3, 1), (11, 1), (53, 1)],
  PrimeStep.lucas 96124529 3 [(2, 4), (17, 1), (101, 1), (3499, 1)],
  PrimeStep.lucas 431 7 [(2, 1), (5, 1), (43, 1)],
  PrimeStep.lucas 3449 3 [(2, 3), (431, 1)],
  PrimeStep.lucas 1924543 3 [(2, 1), (3, 2), (31, 1), (3449, 1)],
  PrimeStep.lucas 123170753 3 [(2, 6), (1924543, 1)],
  PrimeStep.lucas 1069 6 [(2, 2), (3, 1), (89, 1)],
  PrimeStep.lucas 210263749 6 [(2, 2), (3, 1), (37, 1), (443, 1), (1069, 1)],
  PrimeStep.lucas 761 6 [(2, 3), (5, 1), (19, 1)],
  PrimeStep.lucas 1817269 6 [(2, 2), (3, 1), (199, 1), (761, 1)],
  PrimeStep.lucas 443413637 2 [(2, 2), (61, 1), (1817269, 1)],
  PrimeStep.lucas 4073 3 [(2, 3), (509, 1)],
  PrimeStep.lucas 513589009 11 [(2, 4), (3, 1), (37, 1), (71, 1), (4073, 1)],
  PrimeStep.lucas 7541 2 [(2, 2), (5, 1), (13, 1), (29, 1)],
  PrimeStep.lucas 15083 2 [(2, 1), (7541, 1)],
  PrimeStep.lucas 16048313 5 [(2, 3), (7, 1), (19, 1), (15083, 1)],
  PrimeStep.lucas 866608903 5 [(2, 1), (3, 3), (16048313, 1)],
  PrimeStep.lucas 1337527 3 [(2, 1), (3, 3), (17, 1), (31, 1), (47, 1)],
  PrimeStep.lucas 1409753459 2 [(2, 1), (17, 1), (31, 1), (1337527, 1)],
  PrimeStep.lucas 1609 7 [(2, 3), (3, 1), (67, 1)],
  PrimeStep.lucas 16091 6 [(2, 1), (5, 1), (1609, 1)],
  PrimeStep.lucas 32183 5 [(2, 1), (16091, 1)],
  PrimeStep.lucas 187498159 3 [(2, 1), (3, 1), (971, 1), (32183, 1)],
  PrimeStep.lucas 8999911633 5 [(2, 4), (3, 1), (187498159, 1)],
  PrimeStep.lucas 1979 2 [(2, 1), (23, 1), (43, 1)],
  PrimeStep.lucas 1451 2 [(2, 1), (5, 2), (29, 1)],
  PrimeStep.lucas 2903 5 [(2, 1), (1451, 1)],
  PrimeStep.lucas 28024290487 5 [(2, 1), (3, 2), (271, 1), (1979, 1), (2903, 1)],
  PrimeStep.lucas 673 5 [(2, 5), (3, 1), (7, 1)],
  PrimeStep.lucas 257 3 [(2, 8)],
  PrimeStep.lucas 1543 5 [(2, 1), (3, 1), (257, 1)],
  PrimeStep.lucas 108011 7 [(2, 1), (5, 1), (7, 1), (1543, 1)],
  PrimeStep.lucas 216023 5 [(2, 1), (108011, 1)],
  PrimeStep.lucas 54082654189 2 [(2, 2), (3, 1), (31, 1), (673, 1), (216023, 1)],
  PrimeStep.lucas 743 5 [(2, 1), (7, 1), (53, 1)],
  PrimeStep.lucas 311 17 [(2, 1), (5, 1), (31, 1)],
  PrimeStep.lucas 21149 3 [(2, 2), (17, 1), (311, 1)],
  PrimeStep.lucas 42299 2 [(2, 1), (21149, 1)],
  PrimeStep.lucas 9390379 2 [(2, 1), (3, 1), (37, 1), (42299, 1)],
  PrimeStep.lucas 55816412777 3 [(2, 3), (743, 1), (9390379, 1)],
  PrimeStep.lucas 5857 7 [(2, 5), (3, 1), (61, 1)],
  PrimeStep.lucas 2108521 19 [(2, 3), (3, 2), (5, 1), (5857, 1)],
  PrimeStep.lucas 33736337 3 [(2, 4), (2108521, 1)],
  PrimeStep.lucas 64976185063 3 [(2, 1), (3, 2), (107, 1), (33736337, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 13757 2 [(2, 2), (19, 1), (181, 1)],
  PrimeStep.lucas 69385465537 5 [(2, 6), (3, 1), (109, 1), (241, 1), (13757, 1)],
  PrimeStep.lucas 158858173 2 [(2, 2), (3, 4), (11, 1), (29, 2), (53, 1)],
  PrimeStep.lucas 105481826873 5 [(2, 3), (83, 1), (158858173, 1)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 2797 2 [(2, 2), (3, 1), (233, 1)],
  PrimeStep.lucas 83911 3 [(2, 1), (3, 1), (5, 1), (2797, 1)],
  PrimeStep.lucas 700673 3 [(2, 8), (7, 1), (17, 1), (23, 1)],
  PrimeStep.lucas 117588344207 5 [(2, 1), (83911, 1), (700673, 1)],
  PrimeStep.lucas 653 2 [(2, 2), (163, 1)],
  PrimeStep.lucas 117541 10 [(2, 2), (3, 2), (5, 1), (653, 1)],
  PrimeStep.lucas 132586249 14 [(2, 3), (3, 1), (47, 1), (117541, 1)],
  PrimeStep.lucas 1325862491 2 [(2, 1), (5, 1), (132586249, 1)],
  PrimeStep.lucas 2651724983 5 [(2, 1), (1325862491, 1)],
  PrimeStep.lucas 800820944867 2 [(2, 1), (151, 1), (2651724983, 1)],
  PrimeStep.lucas 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 7507 2 [(2, 1), (3, 3), (139, 1)],
  PrimeStep.lucas 10381415287 3 [(2, 1), (3, 1), (11, 1), (23, 1), (911, 1), (7507, 1)],
  PrimeStep.lucas 2740693635769 7 [(2, 3), (3, 1), (11, 1), (10381415287, 1)],
  PrimeStep.lucas 947 2 [(2, 1), (11, 1), (43, 1)],
  PrimeStep.lucas 4679652348251 6 [(2, 1), (5, 3), (11, 1), (521, 1), (947, 1), (3449, 1)],
  PrimeStep.lucas 31649 3 [(2, 5), (23, 1), (43, 1)],
  PrimeStep.lucas 317 2 [(2, 2), (79, 1)],
  PrimeStep.lucas 9511 3 [(2, 1), (3, 1), (5, 1), (317, 1)],
  PrimeStep.lucas 3309829 2 [(2, 2), (3, 1), (29, 1), (9511, 1)],
  PrimeStep.lucas 13198850030647 3 [(2, 1), (3, 2), (7, 1), (31649, 1), (3309829, 1)],
  PrimeStep.lucas 5581 6 [(2, 2), (3, 2), (5, 1), (31, 1)],
  PrimeStep.lucas 5407 3 [(2, 1), (3, 1), (17, 1), (53, 1)],
  PrimeStep.lucas 32443 2 [(2, 1), (3, 1), (5407, 1)],
  PrimeStep.lucas 38420775686303 5 [(2, 1), (17, 1), (79, 2), (5581, 1), (32443, 1)],
  PrimeStep.lucas 229 6 [(2, 2), (3, 1), (19, 1)],
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.lucas 2677 2 [(2, 2), (3, 1), (223, 1)],
  PrimeStep.lucas 48187 2 [(2, 1), (3, 2), (2677, 1)],
  PrimeStep.lucas 192749 2 [(2, 2), (48187, 1)],
  PrimeStep.lucas 2654153731 3 [(2, 1), (3, 4), (5, 1), (17, 1), (192749, 1)],
  PrimeStep.lucas 43761686716729 19 [(2, 3), (3, 2), (229, 1), (2654153731, 1)],
  PrimeStep.lucas 8707 5 [(2, 1), (3, 1), (1451, 1)],
  PrimeStep.lucas 156727 3 [(2, 1), (3, 2), (8707, 1)],
  PrimeStep.lucas 1291 2 [(2, 1), (3, 1), (5, 1), (43, 1)],
  PrimeStep.lucas 46477 2 [(2, 2), (3, 2), (1291, 1)],
  PrimeStep.lucas 277188829 2 [(2, 2), (3, 1), (7, 1), (71, 1), (46477, 1)],
  PrimeStep.lucas 173771894410733 2 [(2, 2), (156727, 1), (277188829, 1)],
  PrimeStep.lucas 215497 5 [(2, 3), (3, 2), (41, 1), (73, 1)],
  PrimeStep.lucas 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)],
  PrimeStep.lucas 1941851 7 [(2, 1), (5, 2), (71, 1), (547, 1)],
  PrimeStep.lucas 2279786777831257 5 [(2, 3), (3, 1), (227, 1), (215497, 1), (1941851, 1)],
  PrimeStep.lucas 401 3 [(2, 4), (5, 2)],
  PrimeStep.lucas 4813 2 [(2, 2), (3, 1), (401, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 219881 3 [(2, 3), (5, 1), (23, 1), (239, 1)],
  PrimeStep.lucas 439763 2 [(2, 1), (219881, 1)],
  PrimeStep.lucas 270922152833 3 [(2, 7), (4813, 1), (439763, 1)],
  PrimeStep.lucas 2711930749858331 7 [(2, 1), (5, 1), (7, 1), (11, 1), (13, 1), (270922152833, 1)],
  PrimeStep.lucas 499 7 [(2, 1), (3, 1), (83, 1)],
  PrimeStep.lucas 541 2 [(2, 2), (3, 3), (5, 1)],
  PrimeStep.lucas 11338279 6 [(2, 1), (3, 1), (7, 1), (499, 1), (541, 1)],
  PrimeStep.lucas 453531161 6 [(2, 3), (5, 1), (11338279, 1)],
  PrimeStep.lucas 61868906858977 5 [(2, 5), (3, 1), (7, 2), (29, 1), (453531161, 1)],
  PrimeStep.lucas 4083347852692483 2 [(2, 1), (3, 1), (11, 1), (61868906858977, 1)],
  PrimeStep.lucas 821 2 [(2, 2), (5, 1), (41, 1)],
  PrimeStep.lucas 49261 2 [(2, 2), (3, 1), (5, 1), (821, 1)],
  PrimeStep.lucas 4926101 2 [(2, 2), (5, 2), (49261, 1)],
  PrimeStep.lucas 59113213 7 [(2, 2), (3, 1), (4926101, 1)],
  PrimeStep.lucas 371230977641 3 [(2, 3), (5, 1), (157, 1), (59113213, 1)],
  PrimeStep.lucas 7424619552821 2 [(2, 2), (5, 1), (371230977641, 1)],
  PrimeStep.lucas 58817836097447963 2 [(2, 1), (17, 1), (233, 1), (7424619552821, 1)],
  PrimeStep.lucas 12119 7 [(2, 1), (73, 1), (83, 1)],
  PrimeStep.lucas 24239 13 [(2, 1), (12119, 1)],
  PrimeStep.lucas 827 2 [(2, 1), (7, 1), (59, 1)],
  PrimeStep.lucas 14887 3 [(2, 1), (3, 2), (827, 1)],
  PrimeStep.lucas 7867 3 [(2, 1), (3, 2), (19, 1), (23, 1)],
  PrimeStep.lucas 377617 5 [(2, 4), (3, 1), (7867, 1)],
  PrimeStep.lucas 1405396069751 7 [(2, 1), (5, 3), (14887, 1), (377617, 1)],
  PrimeStep.lucas 136261581338777957 2 [(2, 2), (24239, 1), (1405396069751, 1)],
  PrimeStep.lucas 1193 3 [(2, 3), (149, 1)],
  PrimeStep.lucas 5325553 10 [(2, 4), (3, 2), (31, 1), (1193, 1)],
  PrimeStep.lucas 46663 5 [(2, 1), (3, 1), (7, 1), (11, 1), (101, 1)],
  PrimeStep.lucas 1026587 2 [(2, 1), (11, 1), (46663, 1)],
  PrimeStep.lucas 5490187277 2 [(2, 2), (7, 1), (191, 1), (1026587, 1)],
  PrimeStep.lucas 233906266588713449 3 [(2, 3), (5325553, 1), (5490187277, 1)],
  PrimeStep.lucas 611101 2 [(2, 2), (3, 2), (5, 2), (7, 1), (97, 1)],
  PrimeStep.lucas 1459 3 [(2, 1), (3, 6)],
  PrimeStep.lucas 136851283 3 [(2, 1), (3, 5), (193, 1), (1459, 1)],
  PrimeStep.lucas 25454338639 3 [(2, 1), (3, 1), (31, 1), (136851283, 1)],
  PrimeStep.lucas 466655153898946171 2 [(2, 1), (3, 1), (5, 1), (611101, 1), (25454338639, 1)],
  PrimeStep.lucas 12547 2 [(2, 1), (3, 2), (17, 1), (41, 1)],
  PrimeStep.lucas 553849 11 [(2, 3), (3, 1), (47, 1), (491, 1)],
  PrimeStep.lucas 1033 5 [(2, 3), (3, 1), (43, 1)],
  PrimeStep.lucas 4133 2 [(2, 2), (1033, 1)],
  PrimeStep.lucas 3645307 2 [(2, 1), (3, 2), (7, 2), (4133, 1)],
  PrimeStep.lucas 759952832728791631 3 [(2, 1), (3, 1), (5, 1), (12547, 1), (553849, 1), (3645307, 1)],
  PrimeStep.lucas 1559 19 [(2, 1), (19, 1), (41, 1)],
  PrimeStep.lucas 3119 7 [(2, 1), (1559, 1)],
  PrimeStep.lucas 251 6 [(2, 1), (5, 3)],
  PrimeStep.lucas 27109 7 [(2, 2), (3, 3), (251, 1)],
  PrimeStep.lucas 374137 5 [(2, 3), (3, 1), (7, 1), (17, 1), (131, 1)],
  PrimeStep.lucas 3894712294273 7 [(2, 7), (3, 1), (27109, 1), (374137, 1)],
  PrimeStep.lucas 22521664575382700899 2 [(2, 1), (3, 2), (103, 1), (3119, 1), (3894712294273, 1)],
  PrimeStep.lucas 233921 3 [(2, 6), (5, 1), (17, 1), (43, 1)],
  PrimeStep.lucas 419 2 [(2, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 839 11 [(2, 1), (419, 1)],
  PrimeStep.lucas 10069 2 [(2, 2), (3, 1), (839, 1)],
  PrimeStep.lucas 2396423 7 [(2, 1), (7, 1), (17, 1), (10069, 1)],
  PrimeStep.lucas 30270977887483 2 [(2, 1), (3, 3), (233921, 1), (2396423, 1)],
  PrimeStep.lucas 5630401887071839 6 [(2, 1), (3, 1), (31, 1), (30270977887483, 1)],
  PrimeStep.lucas 59580912768994200299 2 [(2, 1), (11, 1), (13, 1), (37, 1), (5630401887071839, 1)],
  PrimeStep.lucas 397 5 [(2, 2), (3, 2), (11, 1)],
  PrimeStep.lucas 20533 2 [(2, 2), (3, 1), (29, 1), (59, 1)],
  PrimeStep.lucas 862387 2 [(2, 1), (3, 1), (7, 1), (20533, 1)],
  PrimeStep.lucas 5501 2 [(2, 2), (5, 3), (11, 1)],
  PrimeStep.lucas 11003 2 [(2, 1), (5501, 1)],
  PrimeStep.lucas 13225607 5 [(2, 1), (601, 1), (11003, 1)],
  PrimeStep.lucas 21870335841360946591 7 [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (397, 1), (862387, 1), (13225607, 1)],
  PrimeStep.lucas 918554105337159756823 3 [(2, 1), (3, 1), (7, 1), (21870335841360946591, 1)],
  PrimeStep.lucas 1831 3 [(2, 1), (3, 1), (5, 1), (61, 1)],
  PrimeStep.lucas 10987 2 [(2, 1), (3, 1), (1831, 1)],
  PrimeStep.lucas 26203 3 [(2, 1), (3, 1), (11, 1), (397, 1)],
  PrimeStep.lucas 157219 2 [(2, 1), (3, 1), (26203, 1)],
  PrimeStep.lucas 1572191 11 [(2, 1), (5, 1), (157219, 1)],
  PrimeStep.lucas 12739 2 [(2, 1), (3, 1), (11, 1), (193, 1)],
  PrimeStep.lucas 5503249 7 [(2, 4), (3, 3), (12739, 1)],
  PrimeStep.lucas 1257090181227186501193 7 [(2, 3), (3, 1), (19, 1), (29, 1), (10987, 1), (1572191, 1), (5503249, 1)],
  PrimeStep.lucas 293 2 [(2, 2), (73, 1)],
  PrimeStep.lucas 587 2 [(2, 1), (293, 1)],
  PrimeStep.lucas 4759 3 [(2, 1), (3, 1), (13, 1), (61, 1)],
  PrimeStep.lucas 5849 3 [(2, 3), (17, 1), (43, 1)],
  PrimeStep.lucas 141428821 2 [(2, 2), (3, 1), (5, 1), (13, 1), (31, 1), (5849, 1)],
  PrimeStep.lucas 14142882101 2 [(2, 2), (5, 2), (141428821, 1)],
  PrimeStep.lucas 3846863931473 5 [(2, 4), (17, 1), (14142882101, 1)],
  PrimeStep.lucas 1010156085873479026247 5 [(2, 1), (47, 1), (587, 1), (4759, 1), (3846863931473, 1)],
  PrimeStep.lucas 8081248686987832209977 3 [(2, 3), (1010156085873479026247, 1)],
  PrimeStep.lucas 24481 11 [(2, 5), (3, 2), (5, 1), (17, 1)],
  PrimeStep.lucas 12703 3 [(2, 1), (3, 1), (29, 1), (73, 1)],
  PrimeStep.lucas 685963 2 [(2, 1), (3, 3), (12703, 1)],
  PrimeStep.lucas 283 3 [(2, 1), (3, 1), (47, 1)],
  PrimeStep.lucas 1861 2 [(2, 2), (3, 1), (5, 1), (31, 1)],
  PrimeStep.lucas 2106653 2 [(2, 2), (283, 1), (1861, 1)],
  PrimeStep.lucas 8097405259311744988393 5 [(2, 3), (3, 2), (11, 1), (17, 2), (24481, 1), (685963, 1), (2106653, 1)],
  PrimeStep.lucas 2379857 3 [(2, 4), (23, 1), (29, 1), (223, 1)],
  PrimeStep.lucas 7459 2 [(2, 1), (3, 1), (11, 1), (113, 1)],
  PrimeStep.lucas 209063 5 [(2, 1), (7, 1), (109, 1), (137, 1)],
  PrimeStep.lucas 9356405503 5 [(2, 1), (3, 1), (7459, 1), (209063, 1)],
  PrimeStep.lucas 56138433019 2 [(2, 1), (3, 1), (9356405503, 1)],
  PrimeStep.lucas 561384330191 11 [(2, 1), (5, 1), (56138433019, 1)],
  PrimeStep.lucas 8117623663892223686213 2 [(2, 2), (7, 2), (31, 1), (2379857, 1), (561384330191, 1)],
  PrimeStep.lucas 359 7 [(2, 1), (179, 1)],
  PrimeStep.lucas 719 11 [(2, 1), (359, 1)],
  PrimeStep.lucas 1439 7 [(2, 1), (719, 1)],
  PrimeStep.lucas 7428119 17 [(2, 1), (29, 1), (89, 1), (1439, 1)],
  PrimeStep.lucas 389 2 [(2, 2), (97, 1)],
  PrimeStep.lucas 46681 11 [(2, 3), (3, 1), (5, 1), (389, 1)],
  PrimeStep.lucas 1867241 6 [(2, 3), (5, 1), (46681, 1)],
  PrimeStep.lucas 227803403 2 [(2, 1), (61, 1), (1867241, 1)],
  PrimeStep.lucas 88919978814192412558673 5 [(2, 4), (7, 1), (11, 1), (13, 1), (17, 1), (193, 1), (7428119, 1), (227803403, 1)],
  PrimeStep.lucas 1721 3 [(2, 3), (5, 1), (43, 1)],
  PrimeStep.lucas 11941 10 [(2, 2), (3, 1), (5, 1), (199, 1)],
  PrimeStep.lucas 48757 2 [(2, 2), (3, 1), (17, 1), (239, 1)],
  PrimeStep.lucas 89111874035066890699963 2 [(2, 1), (3, 3), (23, 1), (31, 2), (269, 1), (277, 1), (1721, 1), (11941, 1), (48757, 1)]
]
lemma chunk12Bank_ok : checkBank chunk12Bank smallBaseKnown = true := by decide +kernel
def chunk12Known : List ℕ := bankPrimes chunk12Bank smallBaseKnown
lemma chunk12Known_prime : ∀ q ∈ chunk12Known, q.Prime :=
  checkBank_sound chunk12Bank smallBaseKnown smallBaseKnown_prime chunk12Bank_ok
def chunk12Certs : List (ℕ × RCert) :=
[
  (176063, RCert.primeFac [(3943, 1), (22521664575382700899, 1)] []),
  (176087, RCert.primeFac [(11, 1), (1009, 1), (123170753, 1), (64976185063, 1)] []),
  (176089, RCert.primeFac [(43, 1), (505907, 1), (4083347852692483, 1)] []),
  (176123, RCert.primeFac [(11, 1), (210263749, 1), (38420775686303, 1)] []),
  (176129, RCert.primeFac [(263, 1), (269, 1), (491, 1), (21757, 1), (117588344207, 1)] []),
  (176147, RCert.comp 353),
  (176153, RCert.primeFac [(11, 1), (8081248686987832209977, 1)] []),
  (176159, RCert.primeFac [(8269, 1), (2297387, 1), (4679652348251, 1)] []),
  (176167, RCert.comp 113),
  (176179, RCert.primeFac [(88919978814192412558673, 1)] []),
  (176207, RCert.primeFac [(23, 1), (2087, 1), (95419, 1), (202031, 1), (96124529, 1)] []),
  (176213, RCert.primeFac [(1493, 1), (59580912768994200299, 1)] []),
  (176227, RCert.primeFac [(117071, 1), (759952832728791631, 1)] []),
  (176237, RCert.primeFac [(7013, 1), (1409753459, 1), (8999911633, 1)] []),
  (176243, RCert.primeFac [(41, 1), (8237, 1), (19963, 1), (13198850030647, 1)] []),
  (176279, RCert.comp 409),
  (176287, RCert.comp 173),
  (176299, RCert.primeFac [(11, 1), (23, 1), (67, 1), (71, 1), (64937, 1), (961879, 1), (1184471, 1)] []),
  (176327, RCert.primeFac [(1514327, 1), (58817836097447963, 1)] []),
  (176329, RCert.primeFac [(11, 1), (8097405259311744988393, 1)] []),
  (176333, RCert.primeFac [(23, 1), (55816412777, 1), (69385465537, 1)] []),
  (176347, RCert.primeFac [(41, 1), (43, 1), (1508671, 1), (5085083, 1), (6586919, 1)] []),
  (176353, RCert.primeFac [(1181, 1), (1723903, 1), (43761686716729, 1)] []),
  (176357, RCert.primeFac [(97, 1), (918554105337159756823, 1)] []),
  (176369, RCert.primeFac [(89111874035066890699963, 1)] []),
  (176383, RCert.primeFac [(111301, 1), (999931, 1), (800820944867, 1)] []),
  (176389, RCert.primeFac [(337, 1), (9697, 1), (504323, 1), (54082654189, 1)] []),
  (176399, RCert.comp 419),
  (176413, RCert.primeFac [(379, 1), (86743, 1), (2711930749858331, 1)] []),
  (176419, RCert.primeFac [(2719, 1), (11964983, 1), (2740693635769, 1)] []),
  (176447, RCert.comp 101),
  (176459, RCert.primeFac [(3673, 1), (866608903, 1), (28024290487, 1)] []),
  (176467, RCert.primeFac [(53, 1), (3607, 1), (466655153898946171, 1)] []),
  (176489, RCert.primeFac [(41, 1), (127, 1), (7517, 1), (2279786777831257, 1)] []),
  (176497, RCert.primeFac [(11, 1), (101081, 1), (760897, 1), (105481826873, 1)] []),
  (176503, RCert.primeFac [(513589009, 1), (173771894410733, 1)] []),
  (176507, RCert.primeFac [(381569, 1), (233906266588713449, 1)] []),
  (176509, RCert.primeFac [(71, 1), (1257090181227186501193, 1)] []),
  (176537, RCert.primeFac [(655223, 1), (136261581338777957, 1)] []),
  (176549, RCert.primeFac [(11, 1), (8117623663892223686213, 1)] []),
  (176557, RCert.primeFac [(139, 1), (59063, 1), (24531359, 1), (443413637, 1)] [])
]
lemma chunk12Range_ok : checkRangeAuto chunk12Known 176058 500 chunk12Certs = true := by decide +kernel
lemma reduced_chunk12 : ReducedDivisorRange 176058 176557 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk12Known chunk12Known_prime 500 176058 chunk12Certs chunk12Range_ok
    r hlo (by omega)

/-! ### Chunk 13: `r ∈ [176558, 177057]` (500 ints, 38 sparse certs, 200 Pratt steps) -/
def chunk13Bank : List PrimeStep :=
[
  PrimeStep.lucas 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 401 3 [(2, 4), (5, 2)],
  PrimeStep.lucas 449 3 [(2, 6), (7, 1)],
  PrimeStep.lucas 461 2 [(2, 2), (5, 1), (23, 1)],
  PrimeStep.lucas 541 2 [(2, 2), (3, 3), (5, 1)],
  PrimeStep.lucas 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)],
  PrimeStep.lucas 613 2 [(2, 2), (3, 2), (17, 1)],
  PrimeStep.lucas 739 3 [(2, 1), (3, 2), (41, 1)],
  PrimeStep.lucas 757 2 [(2, 2), (3, 3), (7, 1)],
  PrimeStep.lucas 821 2 [(2, 2), (5, 1), (41, 1)],
  PrimeStep.lucas 1193 3 [(2, 3), (149, 1)],
  PrimeStep.lucas 1409 3 [(2, 7), (11, 1)],
  PrimeStep.lucas 1451 2 [(2, 1), (5, 2), (29, 1)],
  PrimeStep.lucas 2069 2 [(2, 2), (11, 1), (47, 1)],
  PrimeStep.lucas 5419 3 [(2, 1), (3, 2), (7, 1), (43, 1)],
  PrimeStep.lucas 11593 5 [(2, 3), (3, 2), (7, 1), (23, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 1447 3 [(2, 1), (3, 1), (241, 1)],
  PrimeStep.lucas 43411 3 [(2, 1), (3, 1), (5, 1), (1447, 1)],
  PrimeStep.lucas 4051 10 [(2, 1), (3, 4), (5, 2)],
  PrimeStep.lucas 64817 3 [(2, 4), (4051, 1)],
  PrimeStep.lucas 89123 5 [(2, 1), (11, 1), (4051, 1)],
  PrimeStep.lucas 2633 3 [(2, 3), (7, 1), (47, 1)],
  PrimeStep.lucas 173779 7 [(2, 1), (3, 1), (11, 1), (2633, 1)],
  PrimeStep.lucas 1489 14 [(2, 4), (3, 1), (31, 1)],
  PrimeStep.lucas 670051 2 [(2, 1), (3, 2), (5, 2), (1489, 1)],
  PrimeStep.lucas 1208681 3 [(2, 3), (5, 1), (11, 1), (41, 1), (67, 1)],
  PrimeStep.lucas 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)],
  PrimeStep.lucas 15227 2 [(2, 1), (23, 1), (331, 1)],
  PrimeStep.lucas 2679953 3 [(2, 4), (11, 1), (15227, 1)],
  PrimeStep.lucas 9929 3 [(2, 3), (17, 1), (73, 1)],
  PrimeStep.lucas 2919127 3 [(2, 1), (3, 1), (7, 2), (9929, 1)],
  PrimeStep.lucas 359 7 [(2, 1), (179, 1)],
  PrimeStep.lucas 719 11 [(2, 1), (359, 1)],
  PrimeStep.lucas 1439 7 [(2, 1), (719, 1)],
  PrimeStep.lucas 3033413 2 [(2, 2), (17, 1), (31, 1), (1439, 1)],
  PrimeStep.lucas 3271 3 [(2, 1), (3, 1), (5, 1), (109, 1)],
  PrimeStep.lucas 4729867 2 [(2, 1), (3, 1), (241, 1), (3271, 1)],
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 1109 2 [(2, 2), (277, 1)],
  PrimeStep.lucas 6048487 3 [(2, 1), (3, 3), (101, 1), (1109, 1)],
  PrimeStep.lucas 17921 3 [(2, 9), (5, 1), (7, 1)],
  PrimeStep.lucas 573473 3 [(2, 5), (17921, 1)],
  PrimeStep.lucas 1146947 2 [(2, 1), (573473, 1)],
  PrimeStep.lucas 6881683 2 [(2, 1), (3, 1), (1146947, 1)],
  PrimeStep.lucas 2543 5 [(2, 1), (31, 1), (41, 1)],
  PrimeStep.lucas 10024507 3 [(2, 1), (3, 3), (73, 1), (2543, 1)],
  PrimeStep.lucas 1123 2 [(2, 1), (3, 1), (11, 1), (17, 1)],
  PrimeStep.lucas 1644073 5 [(2, 3), (3, 1), (61, 1), (1123, 1)],
  PrimeStep.lucas 16440731 2 [(2, 1), (5, 1), (1644073, 1)],
  PrimeStep.lucas 16480001 3 [(2, 8), (5, 4), (103, 1)],
  PrimeStep.lucas 1013 3 [(2, 2), (11, 1), (23, 1)],
  PrimeStep.lucas 40596989 2 [(2, 2), (43, 1), (233, 1), (1013, 1)],
  PrimeStep.lucas 2969 3 [(2, 3), (7, 1), (53, 1)],
  PrimeStep.lucas 157903297 10 [(2, 6), (3, 1), (277, 1), (2969, 1)],
  PrimeStep.lucas 3709 2 [(2, 2), (3, 2), (103, 1)],
  PrimeStep.lucas 749219 2 [(2, 1), (101, 1), (3709, 1)],
  PrimeStep.lucas 1498439 13 [(2, 1), (749219, 1)],
  PrimeStep.lucas 164828291 2 [(2, 1), (5, 1), (11, 1), (1498439, 1)],
  PrimeStep.lucas 60737 3 [(2, 6), (13, 1), (73, 1)],
  PrimeStep.lucas 200189153 3 [(2, 5), (103, 1), (60737, 1)],
  PrimeStep.lucas 1499 2 [(2, 1), (7, 1), (107, 1)],
  PrimeStep.lucas 223566857 3 [(2, 3), (103, 1), (181, 1), (1499, 1)],
  PrimeStep.lucas 3301 6 [(2, 2), (3, 1), (5, 2), (11, 1)],
  PrimeStep.lucas 52817 3 [(2, 4), (3301, 1)],
  PrimeStep.lucas 422537 3 [(2, 3), (52817, 1)],
  PrimeStep.lucas 1206765673 15 [(2, 3), (3, 1), (7, 1), (17, 1), (422537, 1)],
  PrimeStep.lucas 683 5 [(2, 1), (11, 1), (31, 1)],
  PrimeStep.lucas 1185689 3 [(2, 3), (7, 1), (31, 1), (683, 1)],
  PrimeStep.lucas 1233116561 3 [(2, 4), (5, 1), (13, 1), (1185689, 1)],
  PrimeStep.lucas 153277 2 [(2, 2), (3, 1), (53, 1), (241, 1)],
  PrimeStep.lucas 1578139993 5 [(2, 3), (3, 2), (11, 1), (13, 1), (153277, 1)],
  PrimeStep.lucas 16481 6 [(2, 5), (5, 1), (103, 1)],
  PrimeStep.lucas 112337 3 [(2, 4), (7, 1), (17, 1), (59, 1)],
  PrimeStep.lucas 7405704389 2 [(2, 2), (16481, 1), (112337, 1)],
  PrimeStep.lucas 3701 2 [(2, 2), (5, 2), (37, 1)],
  PrimeStep.lucas 883 2 [(2, 1), (3, 2), (7, 2)],
  PrimeStep.lucas 3489617 3 [(2, 4), (13, 1), (19, 1), (883, 1)],
  PrimeStep.lucas 51660290069 2 [(2, 2), (3701, 1), (3489617, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 479 13 [(2, 1), (239, 1)],
  PrimeStep.lucas 3833 3 [(2, 3), (479, 1)],
  PrimeStep.lucas 9857 5 [(2, 7), (7, 1), (11, 1)],
  PrimeStep.lucas 788561 3 [(2, 4), (5, 1), (9857, 1)],
  PrimeStep.lucas 4731367 3 [(2, 1), (3, 1), (788561, 1)],
  PrimeStep.lucas 108811978267 2 [(2, 1), (3, 1), (3833, 1), (4731367, 1)],
  PrimeStep.lucas 977 3 [(2, 4), (61, 1)],
  PrimeStep.lucas 7817 3 [(2, 3), (977, 1)],
  PrimeStep.lucas 1181 7 [(2, 2), (5, 1), (59, 1)],
  PrimeStep.lucas 214943 5 [(2, 1), (7, 1), (13, 1), (1181, 1)],
  PrimeStep.lucas 429887 5 [(2, 1), (214943, 1)],
  PrimeStep.lucas 13441706717 2 [(2, 2), (7817, 1), (429887, 1)],
  PrimeStep.lucas 887152643323 2 [(2, 1), (3, 1), (11, 1), (13441706717, 1)],
  PrimeStep.lucas 293 2 [(2, 2), (73, 1)],
  PrimeStep.lucas 587 2 [(2, 1), (293, 1)],
  PrimeStep.lucas 953 3 [(2, 3), (7, 1), (17, 1)],
  PrimeStep.lucas 10930890941 7 [(2, 2), (5, 1), (587, 1), (953, 1), (977, 1)],
  PrimeStep.lucas 6755290601539 2 [(2, 1), (3, 1), (103, 1), (10930890941, 1)],
  PrimeStep.lucas 1657 11 [(2, 3), (3, 2), (23, 1)],
  PrimeStep.lucas 1567 3 [(2, 1), (3, 3), (29, 1)],
  PrimeStep.lucas 90887 5 [(2, 1), (29, 1), (1567, 1)],
  PrimeStep.lucas 61621387 3 [(2, 1), (3, 1), (113, 1), (90887, 1)],
  PrimeStep.lucas 7147464678131 2 [(2, 1), (5, 1), (7, 1), (1657, 1), (61621387, 1)],
  PrimeStep.lucas 659 2 [(2, 1), (7, 1), (47, 1)],
  PrimeStep.lucas 17579 2 [(2, 1), (11, 1), (17, 1), (47, 1)],
  PrimeStep.lucas 463382441 3 [(2, 3), (5, 1), (659, 1), (17579, 1)],
  PrimeStep.lucas 8132361839551 3 [(2, 1), (3, 3), (5, 2), (13, 1), (463382441, 1)],
  PrimeStep.lucas 433 5 [(2, 4), (3, 3)],
  PrimeStep.lucas 1733 2 [(2, 2), (433, 1)],
  PrimeStep.lucas 523 2 [(2, 1), (3, 2), (29, 1)],
  PrimeStep.lucas 17783 5 [(2, 1), (17, 1), (523, 1)],
  PrimeStep.lucas 17193266532223 5 [(2, 1), (3, 1), (11, 1), (79, 1), (107, 1), (1733, 1), (17783, 1)],
  PrimeStep.lucas 443 2 [(2, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 9109 10 [(2, 2), (3, 2), (11, 1), (23, 1)],
  PrimeStep.lucas 819811 10 [(2, 1), (3, 2), (5, 1), (9109, 1)],
  PrimeStep.lucas 726352547 2 [(2, 1), (443, 1), (819811, 1)],
  PrimeStep.lucas 5810820377 3 [(2, 3), (726352547, 1)],
  PrimeStep.lucas 46486563017 3 [(2, 3), (5810820377, 1)],
  PrimeStep.lucas 1115677512409 13 [(2, 3), (3, 1), (46486563017, 1)],
  PrimeStep.lucas 401643904467241 22 [(2, 3), (3, 2), (5, 1), (1115677512409, 1)],
  PrimeStep.lucas 643 11 [(2, 1), (3, 1), (107, 1)],
  PrimeStep.lucas 7417 5 [(2, 3), (3, 2), (103, 1)],
  PrimeStep.lucas 85844359 3 [(2, 1), (3, 2), (643, 1), (7417, 1)],
  PrimeStep.lucas 17855626673 3 [(2, 4), (13, 1), (85844359, 1)],
  PrimeStep.lucas 544060944726311 11 [(2, 1), (5, 1), (11, 1), (277, 1), (17855626673, 1)],
  PrimeStep.lucas 2851 2 [(2, 1), (3, 1), (5, 2), (19, 1)],
  PrimeStep.lucas 727 5 [(2, 1), (3, 1), (11, 2)],
  PrimeStep.lucas 4363 2 [(2, 1), (3, 1), (727, 1)],
  PrimeStep.lucas 724259 2 [(2, 1), (83, 1), (4363, 1)],
  PrimeStep.lucas 3778698208471 3 [(2, 1), (3, 1), (5, 1), (61, 1), (2851, 1), (724259, 1)],
  PrimeStep.lucas 566804731270651 2 [(2, 1), (3, 1), (5, 2), (3778698208471, 1)],
  PrimeStep.lucas 14779 3 [(2, 1), (3, 2), (821, 1)],
  PrimeStep.lucas 347 2 [(2, 1), (173, 1)],
  PrimeStep.lucas 8772161 3 [(2, 6), (5, 1), (79, 1), (347, 1)],
  PrimeStep.lucas 2438660759 13 [(2, 1), (139, 1), (8772161, 1)],
  PrimeStep.lucas 720819347145221 2 [(2, 2), (5, 1), (14779, 1), (2438660759, 1)],
  PrimeStep.lucas 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)],
  PrimeStep.lucas 257 3 [(2, 8)],
  PrimeStep.lucas 1543 5 [(2, 1), (3, 1), (257, 1)],
  PrimeStep.lucas 2081 3 [(2, 5), (5, 1), (13, 1)],
  PrimeStep.lucas 41621 3 [(2, 2), (5, 1), (2081, 1)],
  PrimeStep.lucas 1858573431521353 5 [(2, 3), (3, 2), (7, 2), (13, 1), (631, 1), (1543, 1), (41621, 1)],
  PrimeStep.lucas 1741 2 [(2, 2), (3, 1), (5, 1), (29, 1)],
  PrimeStep.lucas 13914073 5 [(2, 3), (3, 3), (37, 1), (1741, 1)],
  PrimeStep.lucas 43328423323 3 [(2, 1), (3, 2), (173, 1), (13914073, 1)],
  PrimeStep.lucas 2205503403987347 2 [(2, 1), (31, 1), (821, 1), (43328423323, 1)],
  PrimeStep.lucas 263 5 [(2, 1), (131, 1)],
  PrimeStep.lucas 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)],
  PrimeStep.lucas 49823 5 [(2, 1), (29, 1), (859, 1)],
  PrimeStep.lucas 82003 2 [(2, 1), (3, 1), (79, 1), (173, 1)],
  PrimeStep.lucas 7380271 3 [(2, 1), (3, 2), (5, 1), (82003, 1)],
  PrimeStep.lucas 74270979574793473 7 [(2, 8), (3, 1), (263, 1), (49823, 1), (7380271, 1)],
  PrimeStep.lucas 1289 6 [(2, 3), (7, 1), (23, 1)],
  PrimeStep.lucas 20749 2 [(2, 2), (3, 1), (7, 1), (13, 1), (19, 1)],
  PrimeStep.lucas 82997 2 [(2, 2), (20749, 1)],
  PrimeStep.lucas 38377 5 [(2, 3), (3, 2), (13, 1), (41, 1)],
  PrimeStep.lucas 153509 2 [(2, 2), (38377, 1)],
  PrimeStep.lucas 147608789388108637 2 [(2, 2), (3, 1), (7, 1), (107, 1), (1289, 1), (82997, 1), (153509, 1)],
  PrimeStep.lucas 1663 3 [(2, 1), (3, 1), (277, 1)],
  PrimeStep.lucas 1481 3 [(2, 3), (5, 1), (37, 1)],
  PrimeStep.lucas 8887 3 [(2, 1), (3, 1), (1481, 1)],
  PrimeStep.lucas 7151 7 [(2, 1), (5, 2), (11, 1), (13, 1)],
  PrimeStep.lucas 300343 3 [(2, 1), (3, 1), (7, 1), (7151, 1)],
  PrimeStep.lucas 2067066246207997007 5 [(2, 1), (7, 1), (29, 1), (31, 1), (37, 1), (1663, 1), (8887, 1), (300343, 1)],
  PrimeStep.lucas 29717 2 [(2, 2), (17, 1), (19, 1), (23, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 6067 2 [(2, 1), (3, 2), (337, 1)],
  PrimeStep.lucas 10529 3 [(2, 5), (7, 1), (47, 1)],
  PrimeStep.lucas 383276659 2 [(2, 1), (3, 1), (6067, 1), (10529, 1)],
  PrimeStep.lucas 8432086499 2 [(2, 1), (11, 1), (383276659, 1)],
  PrimeStep.lucas 17540342014354811 6 [(2, 1), (5, 1), (7, 1), (29717, 1), (8432086499, 1)],
  PrimeStep.lucas 5191941236249024057 3 [(2, 3), (37, 1), (17540342014354811, 1)],
  PrimeStep.lucas 3383381 2 [(2, 2), (5, 1), (7, 1), (11, 1), (13, 3)],
  PrimeStep.lucas 372171911 11 [(2, 1), (5, 1), (11, 1), (3383381, 1)],
  PrimeStep.lucas 7603 2 [(2, 1), (3, 1), (7, 1), (181, 1)],
  PrimeStep.lucas 13715813 2 [(2, 2), (11, 1), (41, 1), (7603, 1)],
  PrimeStep.lucas 4882829429 2 [(2, 2), (89, 1), (13715813, 1)],
  PrimeStep.lucas 61786566629050939847 5 [(2, 1), (17, 1), (372171911, 1), (4882829429, 1)],
  PrimeStep.lucas 467 2 [(2, 1), (233, 1)],
  PrimeStep.lucas 11551 7 [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)],
  PrimeStep.lucas 1049 3 [(2, 3), (131, 1)],
  PrimeStep.lucas 266447 5 [(2, 1), (127, 1), (1049, 1)],
  PrimeStep.lucas 7351 6 [(2, 1), (3, 1), (5, 2), (7, 2)],
  PrimeStep.lucas 117617 3 [(2, 4), (7351, 1)],
  PrimeStep.lucas 8703659 2 [(2, 1), (37, 1), (117617, 1)],
  PrimeStep.lucas 75058592639704419847 5 [(2, 1), (3, 1), (467, 1), (11551, 1), (266447, 1), (8703659, 1)],
  PrimeStep.lucas 409 21 [(2, 3), (3, 1), (17, 1)],
  PrimeStep.lucas 31699 2 [(2, 1), (3, 3), (587, 1)],
  PrimeStep.lucas 5325433 5 [(2, 3), (3, 1), (7, 1), (31699, 1)],
  PrimeStep.lucas 15582216959 7 [(2, 1), (7, 1), (11, 1), (19, 1), (5325433, 1)],
  PrimeStep.lucas 352750227517843 3 [(2, 1), (3, 1), (7, 3), (11, 1), (15582216959, 1)],
  PrimeStep.lucas 8124982061473992172693 14 [(2, 2), (3, 1), (13, 1), (19, 2), (409, 1), (352750227517843, 1)],
  PrimeStep.lucas 103769 3 [(2, 3), (7, 1), (17, 1), (109, 1)],
  PrimeStep.lucas 571767191 7 [(2, 1), (5, 1), (19, 1), (29, 1), (103769, 1)],
  PrimeStep.lucas 1143534383 5 [(2, 1), (571767191, 1)],
  PrimeStep.lucas 22615207 3 [(2, 1), (3, 1), (19, 2), (53, 1), (197, 1)],
  PrimeStep.lucas 542764969 7 [(2, 3), (3, 1), (22615207, 1)],
  PrimeStep.lucas 13026359257 5 [(2, 3), (3, 1), (542764969, 1)],
  PrimeStep.lucas 89763836506226936255207 5 [(2, 1), (23, 1), (131, 1), (1143534383, 1), (13026359257, 1)]
]
lemma chunk13Bank_ok : checkBank chunk13Bank smallBaseKnown = true := by decide +kernel
def chunk13Known : List ℕ := bankPrimes chunk13Bank smallBaseKnown
lemma chunk13Known_prime : ∀ q ∈ chunk13Known, q.Prime :=
  checkBank_sound chunk13Bank smallBaseKnown smallBaseKnown_prime chunk13Bank_ok
def chunk13Certs : List (ℕ × RCert) :=
[
  (176563, RCert.comp 383),
  (176573, RCert.primeFac [(53, 1), (89123, 1), (173779, 1), (108811978267, 1)] []),
  (176593, RCert.comp 137),
  (176599, RCert.primeFac [(53, 1), (64817, 1), (16480001, 1), (1578139993, 1)] []),
  (176609, RCert.primeFac [(23, 1), (541, 1), (571, 1), (5419, 1), (11593, 1), (200189153, 1)] []),
  (176623, RCert.comp 347),
  (176629, RCert.primeFac [(11, 1), (8124982061473992172693, 1)] []),
  (176633, RCert.comp 173),
  (176677, RCert.primeFac [(101, 1), (211, 1), (4729867, 1), (887152643323, 1)] []),
  (176689, RCert.comp 109),
  (176699, RCert.primeFac [(2069, 1), (6048487, 1), (7147464678131, 1)] []),
  (176747, RCert.primeFac [(11, 2), (23, 1), (670051, 1), (2919127, 1), (16440731, 1)] []),
  (176753, RCert.primeFac [(157903297, 1), (566804731270651, 1)] []),
  (176777, RCert.primeFac [(43, 1), (401, 1), (5191941236249024057, 1)] []),
  (176789, RCert.primeFac [(40596989, 1), (2205503403987347, 1)] []),
  (176797, RCert.primeFac [(1193, 1), (75058592639704419847, 1)] []),
  (176809, RCert.primeFac [(739, 1), (821, 1), (147608789388108637, 1)] []),
  (176819, RCert.primeFac [(757, 1), (6881683, 1), (17193266532223, 1)] []),
  (176837, RCert.comp 181),
  (176857, RCert.primeFac [(11, 1), (179, 1), (613, 1), (10024507, 1), (7405704389, 1)] []),
  (176867, RCert.comp 137),
  (176887, RCert.primeFac [(233, 1), (449, 1), (461, 1), (1858573431521353, 1)] []),
  (176899, RCert.primeFac [(41, 1), (3033413, 1), (720819347145221, 1)] []),
  (176903, RCert.primeFac [(1451, 1), (61786566629050939847, 1)] []),
  (176923, RCert.primeFac [(11, 1), (1206765673, 1), (6755290601539, 1)] []),
  (176927, RCert.primeFac [(164828291, 1), (544060944726311, 1)] []),
  (176959, RCert.comp 311),
  (176963, RCert.comp 271),
  (176977, RCert.primeFac [(23, 1), (179, 1), (2679953, 1), (8132361839551, 1)] []),
  (176983, RCert.primeFac [(43411, 1), (2067066246207997007, 1)] []),
  (176993, RCert.comp 379),
  (176999, RCert.comp 263),
  (177007, RCert.primeFac [(1409, 1), (1233116561, 1), (51660290069, 1)] []),
  (177013, RCert.primeFac [(89763836506226936255207, 1)] []),
  (177019, RCert.primeFac [(1208681, 1), (74270979574793473, 1)] []),
  (177029, RCert.comp 211),
  (177043, RCert.primeFac [(223566857, 1), (401643904467241, 1)] []),
  (177053, RCert.comp 101)
]
lemma chunk13Range_ok : checkRangeAuto chunk13Known 176558 500 chunk13Certs = true := by decide +kernel
lemma reduced_chunk13 : ReducedDivisorRange 176558 177057 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk13Known chunk13Known_prime 500 176558 chunk13Certs chunk13Range_ok
    r hlo (by omega)

/-! ### Chunk 14: `r ∈ [177058, 177557]` (500 ints, 38 sparse certs, 184 Pratt steps) -/
def chunk14Bank : List PrimeStep :=
[
  PrimeStep.lucas 313 10 [(2, 3), (3, 1), (13, 1)],
  PrimeStep.lucas 641 3 [(2, 7), (5, 1)],
  PrimeStep.lucas 677 2 [(2, 2), (13, 2)],
  PrimeStep.lucas 1063 3 [(2, 1), (3, 2), (59, 1)],
  PrimeStep.lucas 683 5 [(2, 1), (11, 1), (31, 1)],
  PrimeStep.lucas 1367 5 [(2, 1), (683, 1)],
  PrimeStep.lucas 1871 14 [(2, 1), (5, 1), (11, 1), (17, 1)],
  PrimeStep.lucas 2551 6 [(2, 1), (3, 1), (5, 2), (17, 1)],
  PrimeStep.lucas 2789 2 [(2, 2), (17, 1), (41, 1)],
  PrimeStep.lucas 4409 3 [(2, 3), (19, 1), (29, 1)],
  PrimeStep.lucas 4733 5 [(2, 2), (7, 1), (13, 2)],
  PrimeStep.lucas 743 5 [(2, 1), (7, 1), (53, 1)],
  PrimeStep.lucas 1487 5 [(2, 1), (743, 1)],
  PrimeStep.lucas 8923 2 [(2, 1), (3, 1), (1487, 1)],
  PrimeStep.lucas 17659 3 [(2, 1), (3, 4), (109, 1)],
  PrimeStep.lucas 439 15 [(2, 1), (3, 1), (73, 1)],
  PrimeStep.lucas 4391 14 [(2, 1), (5, 1), (439, 1)],
  PrimeStep.lucas 26347 3 [(2, 1), (3, 1), (4391, 1)],
  PrimeStep.lucas 3793 5 [(2, 4), (3, 1), (79, 1)],
  PrimeStep.lucas 15173 2 [(2, 2), (3793, 1)],
  PrimeStep.lucas 30347 2 [(2, 1), (15173, 1)],
  PrimeStep.lucas 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)],
  PrimeStep.lucas 5711 19 [(2, 1), (5, 1), (571, 1)],
  PrimeStep.lucas 34267 2 [(2, 1), (3, 1), (5711, 1)],
  PrimeStep.lucas 1433 3 [(2, 3), (179, 1)],
  PrimeStep.lucas 20063 5 [(2, 1), (7, 1), (1433, 1)],
  PrimeStep.lucas 40127 5 [(2, 1), (20063, 1)],
  PrimeStep.lucas 653 2 [(2, 2), (163, 1)],
  PrimeStep.lucas 1307 2 [(2, 1), (653, 1)],
  PrimeStep.lucas 10457 3 [(2, 3), (1307, 1)],
  PrimeStep.lucas 62743 7 [(2, 1), (3, 1), (10457, 1)],
  PrimeStep.lucas 69193 10 [(2, 3), (3, 2), (31, 2)],
  PrimeStep.lucas 1741 2 [(2, 2), (3, 1), (5, 1), (29, 1)],
  PrimeStep.lucas 90533 2 [(2, 2), (13, 1), (1741, 1)],
  PrimeStep.lucas 797 2 [(2, 2), (199, 1)],
  PrimeStep.lucas 138679 3 [(2, 1), (3, 1), (29, 1), (797, 1)],
  PrimeStep.lucas 8009 3 [(2, 3), (7, 1), (11, 1), (13, 1)],
  PrimeStep.lucas 240271 6 [(2, 1), (3, 1), (5, 1), (8009, 1)],
  PrimeStep.lucas 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)],
  PrimeStep.lucas 273283 2 [(2, 1), (3, 1), (37, 1), (1231, 1)],
  PrimeStep.lucas 442619 6 [(2, 1), (11, 2), (31, 1), (59, 1)],
  PrimeStep.lucas 271 6 [(2, 1), (3, 3), (5, 1)],
  PrimeStep.lucas 1125193 5 [(2, 3), (3, 1), (173, 1), (271, 1)],
  PrimeStep.lucas 1009 11 [(2, 4), (3, 2), (7, 1)],
  PrimeStep.lucas 1719337 10 [(2, 3), (3, 1), (71, 1), (1009, 1)],
  PrimeStep.lucas 487 3 [(2, 1), (3, 5)],
  PrimeStep.lucas 4871 11 [(2, 1), (5, 1), (487, 1)],
  PrimeStep.lucas 2951827 2 [(2, 1), (3, 1), (101, 1), (4871, 1)],
  PrimeStep.lucas 1625759 7 [(2, 1), (71, 1), (107, 2)],
  PrimeStep.lucas 3251519 13 [(2, 1), (1625759, 1)],
  PrimeStep.lucas 16064621 2 [(2, 2), (5, 1), (11, 1), (13, 1), (41, 1), (137, 1)],
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.lucas 229 6 [(2, 2), (3, 1), (19, 1)],
  PrimeStep.lucas 43202683 2 [(2, 1), (3, 2), (47, 1), (223, 1), (229, 1)],
  PrimeStep.lucas 1627 3 [(2, 1), (3, 1), (271, 1)],
  PrimeStep.lucas 283099 2 [(2, 1), (3, 1), (29, 1), (1627, 1)],
  PrimeStep.lucas 65678969 3 [(2, 3), (29, 1), (283099, 1)],
  PrimeStep.lucas 3547 2 [(2, 1), (3, 2), (197, 1)],
  PrimeStep.lucas 9091 3 [(2, 1), (3, 2), (5, 1), (101, 1)],
  PrimeStep.lucas 322457771 2 [(2, 1), (5, 1), (3547, 1), (9091, 1)],
  PrimeStep.lucas 17389 2 [(2, 2), (3, 3), (7, 1), (23, 1)],
  PrimeStep.lucas 929476829 2 [(2, 2), (7, 1), (23, 1), (83, 1), (17389, 1)],
  PrimeStep.lucas 593 3 [(2, 4), (37, 1)],
  PrimeStep.lucas 1483 2 [(2, 1), (3, 1), (13, 1), (19, 1)],
  PrimeStep.lucas 290669 2 [(2, 2), (7, 2), (1483, 1)],
  PrimeStep.lucas 1034200303 3 [(2, 1), (3, 1), (593, 1), (290669, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 5303 5 [(2, 1), (11, 1), (241, 1)],
  PrimeStep.lucas 2895439 12 [(2, 1), (3, 1), (7, 1), (13, 1), (5303, 1)],
  PrimeStep.lucas 671741849 3 [(2, 3), (29, 1), (2895439, 1)],
  PrimeStep.lucas 1343483699 2 [(2, 1), (671741849, 1)],
  PrimeStep.lucas 32423 5 [(2, 1), (13, 1), (29, 1), (43, 1)],
  PrimeStep.lucas 1607532341 2 [(2, 2), (5, 1), (37, 1), (67, 1), (32423, 1)],
  PrimeStep.lucas 1426231 3 [(2, 1), (3, 2), (5, 1), (13, 1), (23, 1), (53, 1)],
  PrimeStep.lucas 1728591973 5 [(2, 2), (3, 1), (101, 1), (1426231, 1)],
  PrimeStep.lucas 659 2 [(2, 1), (7, 1), (47, 1)],
  PrimeStep.lucas 11863 3 [(2, 1), (3, 2), (659, 1)],
  PrimeStep.lucas 830411 2 [(2, 1), (5, 1), (7, 1), (11863, 1)],
  PrimeStep.lucas 14947399 3 [(2, 1), (3, 2), (830411, 1)],
  PrimeStep.lucas 5381063641 22 [(2, 3), (3, 2), (5, 1), (14947399, 1)],
  PrimeStep.lucas 4027 3 [(2, 1), (3, 1), (11, 1), (61, 1)],
  PrimeStep.lucas 1753 7 [(2, 3), (3, 1), (73, 1)],
  PrimeStep.lucas 385661 3 [(2, 2), (5, 1), (11, 1), (1753, 1)],
  PrimeStep.lucas 413113121303 5 [(2, 1), (7, 1), (19, 1), (4027, 1), (385661, 1)],
  PrimeStep.lucas 821 2 [(2, 2), (5, 1), (41, 1)],
  PrimeStep.lucas 211879 3 [(2, 1), (3, 2), (79, 1), (149, 1)],
  PrimeStep.lucas 816185876029 2 [(2, 2), (3, 1), (17, 1), (23, 1), (821, 1), (211879, 1)],
  PrimeStep.lucas 5419 3 [(2, 1), (3, 2), (7, 1), (43, 1)],
  PrimeStep.lucas 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 461 2 [(2, 2), (5, 1), (23, 1)],
  PrimeStep.lucas 194543 5 [(2, 1), (211, 1), (461, 1)],
  PrimeStep.lucas 1005734005219 3 [(2, 1), (3, 2), (53, 1), (5419, 1), (194543, 1)],
  PrimeStep.lucas 71341 6 [(2, 2), (3, 1), (5, 1), (29, 1), (41, 1)],
  PrimeStep.lucas 244733 2 [(2, 2), (17, 1), (59, 1), (61, 1)],
  PrimeStep.lucas 2444329573421 2 [(2, 2), (5, 1), (7, 1), (71341, 1), (244733, 1)],
  PrimeStep.lucas 367 6 [(2, 1), (3, 1), (61, 1)],
  PrimeStep.lucas 510354303061 6 [(2, 2), (3, 1), (5, 1), (7, 6), (197, 1), (367, 1)],
  PrimeStep.lucas 5103543030611 2 [(2, 1), (5, 1), (510354303061, 1)],
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 12743 5 [(2, 1), (23, 1), (277, 1)],
  PrimeStep.lucas 601 7 [(2, 3), (3, 1), (5, 2)],
  PrimeStep.lucas 42071 7 [(2, 1), (5, 1), (7, 1), (601, 1)],
  PrimeStep.lucas 52252183 5 [(2, 1), (3, 3), (23, 1), (42071, 1)],
  PrimeStep.lucas 3762157177 10 [(2, 3), (3, 2), (52252183, 1)],
  PrimeStep.lucas 95882337813023 5 [(2, 1), (12743, 1), (3762157177, 1)],
  PrimeStep.lucas 191764675626047 5 [(2, 1), (95882337813023, 1)],
  PrimeStep.lucas 9029 2 [(2, 2), (37, 1), (61, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 479 13 [(2, 1), (239, 1)],
  PrimeStep.lucas 787 2 [(2, 1), (3, 1), (131, 1)],
  PrimeStep.lucas 753947 2 [(2, 1), (479, 1), (787, 1)],
  PrimeStep.lucas 33173669 2 [(2, 2), (11, 1), (753947, 1)],
  PrimeStep.lucas 66347339 2 [(2, 1), (33173669, 1)],
  PrimeStep.lucas 208469443093189 10 [(2, 2), (3, 1), (29, 1), (9029, 1), (66347339, 1)],
  PrimeStep.lucas 433 5 [(2, 4), (3, 3)],
  PrimeStep.lucas 1733 2 [(2, 2), (433, 1)],
  PrimeStep.lucas 3467 2 [(2, 1), (1733, 1)],
  PrimeStep.lucas 1577353 10 [(2, 3), (3, 1), (7, 1), (41, 1), (229, 1)],
  PrimeStep.lucas 946411801 14 [(2, 3), (3, 1), (5, 2), (1577353, 1)],
  PrimeStep.lucas 9869878819913537 3 [(2, 6), (47, 1), (3467, 1), (946411801, 1)],
  PrimeStep.lucas 59219272919481223 3 [(2, 1), (3, 1), (9869878819913537, 1)],
  PrimeStep.lucas 409 21 [(2, 3), (3, 1), (17, 1)],
  PrimeStep.lucas 419 2 [(2, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 5867 5 [(2, 1), (7, 1), (419, 1)],
  PrimeStep.lucas 11257 10 [(2, 3), (3, 1), (7, 1), (67, 1)],
  PrimeStep.lucas 5283585521 3 [(2, 4), (5, 1), (5867, 1), (11257, 1)],
  PrimeStep.lucas 11444246238487 3 [(2, 1), (3, 1), (19, 2), (5283585521, 1)],
  PrimeStep.lucas 45776984953949 2 [(2, 2), (11444246238487, 1)],
  PrimeStep.lucas 374455736923302821 3 [(2, 2), (5, 1), (409, 1), (45776984953949, 1)],
  PrimeStep.lucas 311 17 [(2, 1), (5, 1), (31, 1)],
  PrimeStep.lucas 281 3 [(2, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 7307 2 [(2, 1), (13, 1), (281, 1)],
  PrimeStep.lucas 132137 3 [(2, 3), (83, 1), (199, 1)],
  PrimeStep.lucas 357244271831 13 [(2, 1), (5, 1), (37, 1), (7307, 1), (132137, 1)],
  PrimeStep.lucas 714488543663 5 [(2, 1), (357244271831, 1)],
  PrimeStep.lucas 1303460026906546139 2 [(2, 1), (7, 1), (311, 1), (419, 1), (714488543663, 1)],
  PrimeStep.lucas 21755611 2 [(2, 1), (3, 2), (5, 1), (163, 1), (1483, 1)],
  PrimeStep.lucas 391600999 3 [(2, 1), (3, 2), (21755611, 1)],
  PrimeStep.lucas 86935421779 2 [(2, 1), (3, 1), (37, 1), (391600999, 1)],
  PrimeStep.lucas 3990683601343217 3 [(2, 4), (19, 1), (151, 1), (86935421779, 1)],
  PrimeStep.lucas 79813672026864341 2 [(2, 2), (5, 1), (3990683601343217, 1)],
  PrimeStep.lucas 1436646096483558139 3 [(2, 1), (3, 2), (79813672026864341, 1)],
  PrimeStep.lucas 4513 7 [(2, 5), (3, 1), (47, 1)],
  PrimeStep.lucas 451301 3 [(2, 2), (5, 2), (4513, 1)],
  PrimeStep.lucas 359 7 [(2, 1), (179, 1)],
  PrimeStep.lucas 719 11 [(2, 1), (359, 1)],
  PrimeStep.lucas 25117 5 [(2, 2), (3, 1), (7, 1), (13, 1), (23, 1)],
  PrimeStep.lucas 100469 2 [(2, 2), (25117, 1)],
  PrimeStep.lucas 28605935557 6 [(2, 2), (3, 2), (11, 1), (719, 1), (100469, 1)],
  PrimeStep.lucas 5990187717783680849 3 [(2, 4), (29, 1), (451301, 1), (28605935557, 1)],
  PrimeStep.lucas 5477 2 [(2, 2), (37, 2)],
  PrimeStep.lucas 607 3 [(2, 1), (3, 1), (101, 1)],
  PrimeStep.lucas 3643 2 [(2, 1), (3, 1), (607, 1)],
  PrimeStep.lucas 900924442843 22 [(2, 1), (3, 1), (29, 1), (37, 1), (107, 1), (359, 1), (3643, 1)],
  PrimeStep.lucas 18188062657340795147 2 [(2, 1), (19, 1), (97, 1), (5477, 1), (900924442843, 1)],
  PrimeStep.lucas 1559 19 [(2, 1), (19, 1), (41, 1)],
  PrimeStep.lucas 517589 2 [(2, 2), (83, 1), (1559, 1)],
  PrimeStep.lucas 3307 2 [(2, 1), (3, 1), (19, 1), (29, 1)],
  PrimeStep.lucas 13313 3 [(2, 10), (13, 1)],
  PrimeStep.lucas 1320782731 10 [(2, 1), (3, 1), (5, 1), (3307, 1), (13313, 1)],
  PrimeStep.lucas 36981916469 2 [(2, 2), (7, 1), (1320782731, 1)],
  PrimeStep.lucas 76718864118399149929 11 [(2, 3), (3, 1), (167, 1), (517589, 1), (36981916469, 1)],
  PrimeStep.lucas 213553 5 [(2, 4), (3, 2), (1483, 1)],
  PrimeStep.lucas 854213 2 [(2, 2), (213553, 1)],
  PrimeStep.lucas 1342822837 2 [(2, 2), (3, 1), (131, 1), (854213, 1)],
  PrimeStep.lucas 5371291349 2 [(2, 2), (1342822837, 1)],
  PrimeStep.lucas 1061 2 [(2, 2), (5, 1), (53, 1)],
  PrimeStep.lucas 3025973 2 [(2, 2), (23, 1), (31, 1), (1061, 1)],
  PrimeStep.lucas 142160211541 6 [(2, 2), (3, 4), (5, 1), (29, 1), (3025973, 1)],
  PrimeStep.lucas 1527167828844366517619 2 [(2, 1), (5371291349, 1), (142160211541, 1)],
  PrimeStep.lucas 4877 2 [(2, 2), (23, 1), (53, 1)],
  PrimeStep.lucas 243851 2 [(2, 1), (5, 2), (4877, 1)],
  PrimeStep.lucas 1090501673 3 [(2, 3), (13, 1), (43, 1), (243851, 1)],
  PrimeStep.lucas 2677 2 [(2, 2), (3, 1), (223, 1)],
  PrimeStep.lucas 10709 2 [(2, 2), (2677, 1)],
  PrimeStep.lucas 11425988969 3 [(2, 3), (197, 1), (677, 1), (10709, 1)],
  PrimeStep.lucas 2093290094510839583017 5 [(2, 3), (3, 1), (7, 1), (1090501673, 1), (11425988969, 1)],
  PrimeStep.lucas 929 3 [(2, 5), (29, 1)],
  PrimeStep.lucas 18131 7 [(2, 1), (5, 1), (7, 2), (37, 1)],
  PrimeStep.lucas 36263 5 [(2, 1), (18131, 1)],
  PrimeStep.lucas 468271 3 [(2, 1), (3, 2), (5, 1), (11, 2), (43, 1)],
  PrimeStep.lucas 2809627 2 [(2, 1), (3, 1), (468271, 1)],
  PrimeStep.lucas 23607890108900711 19 [(2, 1), (5, 1), (17, 1), (29, 1), (47, 1), (36263, 1), (2809627, 1)],
  PrimeStep.lucas 2193172991116876051901 2 [(2, 2), (5, 2), (929, 1), (23607890108900711, 1)]
]
lemma chunk14Bank_ok : checkBank chunk14Bank smallBaseKnown = true := by decide +kernel
def chunk14Known : List ℕ := bankPrimes chunk14Bank smallBaseKnown
lemma chunk14Known_prime : ∀ q ∈ chunk14Known, q.Prime :=
  checkBank_sound chunk14Bank smallBaseKnown smallBaseKnown_prime chunk14Bank_ok
def chunk14Certs : List (ℕ × RCert) :=
[
  (177097, RCert.comp 409),
  (177109, RCert.primeFac [(2551, 1), (138679, 1), (273283, 1), (929476829, 1)] []),
  (177113, RCert.primeFac [(11, 1), (59, 1), (139, 1), (34267, 1), (442619, 1), (65678969, 1)] []),
  (177127, RCert.primeFac [(23, 1), (17659, 1), (90533, 1), (2444329573421, 1)] []),
  (177139, RCert.comp 307),
  (177167, RCert.primeFac [(41, 1), (2193172991116876051901, 1)] []),
  (177173, RCert.primeFac [(23, 1), (103, 1), (641, 1), (59219272919481223, 1)] []),
  (177187, RCert.comp 167),
  (177209, RCert.primeFac [(11, 1), (53, 1), (137, 1), (313, 1), (4409, 1), (816185876029, 1)] []),
  (177217, RCert.primeFac [(240271, 1), (374455736923302821, 1)] []),
  (177223, RCert.primeFac [(11, 1), (1063, 1), (40127, 1), (191764675626047, 1)] []),
  (177239, RCert.primeFac [(103, 1), (157, 1), (1034200303, 1), (5381063641, 1)] []),
  (177253, RCert.comp 157),
  (177257, RCert.primeFac [(43, 1), (2093290094510839583017, 1)] []),
  (177263, RCert.comp 103),
  (177299, RCert.comp 107),
  (177313, RCert.comp 233),
  (177319, RCert.primeFac [(11, 1), (1367, 1), (5990187717783680849, 1)] []),
  (177323, RCert.primeFac [(1871, 1), (2789, 1), (8923, 1), (1125193, 1), (1719337, 1)] []),
  (177329, RCert.comp 383),
  (177337, RCert.primeFac [(30347, 1), (2951827, 1), (1005734005219, 1)] []),
  (177343, RCert.comp 109),
  (177347, RCert.primeFac [(59, 1), (1527167828844366517619, 1)] []),
  (177383, RCert.primeFac [(62743, 1), (1436646096483558139, 1)] []),
  (177389, RCert.comp 179),
  (177427, RCert.primeFac [(677, 1), (322457771, 1), (413113121303, 1)] []),
  (177433, RCert.primeFac [(69193, 1), (1303460026906546139, 1)] []),
  (177439, RCert.comp 191),
  (177467, RCert.primeFac [(59, 1), (26347, 1), (43202683, 1), (1343483699, 1)] []),
  (177469, RCert.comp 103),
  (177473, RCert.primeFac [(11, 2), (41, 1), (18188062657340795147, 1)] []),
  (177487, RCert.primeFac [(11, 1), (1607532341, 1), (5103543030611, 1)] []),
  (177503, RCert.comp 139),
  (177523, RCert.comp 113),
  (177533, RCert.primeFac [(3251519, 1), (16064621, 1), (1728591973, 1)] []),
  (177539, RCert.primeFac [(11, 1), (107, 1), (76718864118399149929, 1)] []),
  (177553, RCert.primeFac [(11, 1), (53, 1), (157, 1), (4733, 1), (208469443093189, 1)] []),
  (177557, RCert.comp 277)
]
lemma chunk14Range_ok : checkRangeAuto chunk14Known 177058 500 chunk14Certs = true := by decide +kernel
lemma reduced_chunk14 : ReducedDivisorRange 177058 177557 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk14Known chunk14Known_prime 500 177058 chunk14Certs chunk14Range_ok
    r hlo (by omega)

/-! ### Chunk 15: `r ∈ [177558, 178057]` (500 ints, 32 sparse certs, 181 Pratt steps) -/
def chunk15Bank : List PrimeStep :=
[
  PrimeStep.lucas 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)],
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 277 5 [(2, 2), (3, 1), (23, 1)],
  PrimeStep.lucas 379 2 [(2, 1), (3, 3), (7, 1)],
  PrimeStep.lucas 431 7 [(2, 1), (5, 1), (43, 1)],
  PrimeStep.lucas 443 2 [(2, 1), (13, 1), (17, 1)],
  PrimeStep.lucas 463 3 [(2, 1), (3, 1), (7, 1), (11, 1)],
  PrimeStep.lucas 593 3 [(2, 4), (37, 1)],
  PrimeStep.lucas 613 2 [(2, 2), (3, 2), (17, 1)],
  PrimeStep.lucas 641 3 [(2, 7), (5, 1)],
  PrimeStep.lucas 673 5 [(2, 5), (3, 1), (7, 1)],
  PrimeStep.lucas 751 3 [(2, 1), (3, 1), (5, 3)],
  PrimeStep.lucas 359 7 [(2, 1), (179, 1)],
  PrimeStep.lucas 719 11 [(2, 1), (359, 1)],
  PrimeStep.lucas 1439 7 [(2, 1), (719, 1)],
  PrimeStep.lucas 347 2 [(2, 1), (173, 1)],
  PrimeStep.lucas 2777 3 [(2, 3), (347, 1)],
  PrimeStep.lucas 3583 3 [(2, 1), (3, 2), (199, 1)],
  PrimeStep.lucas 4643 5 [(2, 1), (11, 1), (211, 1)],
  PrimeStep.lucas 1571 2 [(2, 1), (5, 1), (157, 1)],
  PrimeStep.lucas 12569 3 [(2, 3), (1571, 1)],
  PrimeStep.lucas 3061 6 [(2, 2), (3, 2), (5, 1), (17, 1)],
  PrimeStep.lucas 18367 3 [(2, 1), (3, 1), (3061, 1)],
  PrimeStep.lucas 38039 7 [(2, 1), (7, 1), (11, 1), (13, 1), (19, 1)],
  PrimeStep.lucas 1061 2 [(2, 2), (5, 1), (53, 1)],
  PrimeStep.lucas 50929 11 [(2, 4), (3, 1), (1061, 1)],
  PrimeStep.lucas 267401 3 [(2, 3), (5, 2), (7, 1), (191, 1)],
  PrimeStep.lucas 32491 2 [(2, 1), (3, 2), (5, 1), (19, 2)],
  PrimeStep.lucas 1169677 2 [(2, 2), (3, 2), (32491, 1)],
  PrimeStep.lucas 419 2 [(2, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 839 11 [(2, 1), (419, 1)],
  PrimeStep.lucas 77105779 2 [(2, 1), (3, 1), (17, 2), (53, 1), (839, 1)],
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 467 2 [(2, 1), (233, 1)],
  PrimeStep.lucas 2803 2 [(2, 1), (3, 1), (467, 1)],
  PrimeStep.lucas 281679077 3 [(2, 2), (7, 1), (37, 1), (97, 1), (2803, 1)],
  PrimeStep.lucas 227 2 [(2, 1), (113, 1)],
  PrimeStep.lucas 251 6 [(2, 1), (5, 3)],
  PrimeStep.lucas 503 5 [(2, 1), (251, 1)],
  PrimeStep.lucas 127763 2 [(2, 1), (127, 1), (503, 1)],
  PrimeStep.lucas 1044079237 2 [(2, 2), (3, 2), (227, 1), (127763, 1)],
  PrimeStep.lucas 40933 2 [(2, 2), (3, 3), (379, 1)],
  PrimeStep.lucas 744653137 10 [(2, 4), (3, 1), (379, 1), (40933, 1)],
  PrimeStep.lucas 4467918823 3 [(2, 1), (3, 1), (744653137, 1)],
  PrimeStep.lucas 433 5 [(2, 4), (3, 3)],
  PrimeStep.lucas 166273 5 [(2, 7), (3, 1), (433, 1)],
  PrimeStep.lucas 5985829 2 [(2, 2), (3, 2), (166273, 1)],
  PrimeStep.lucas 231005112769 11 [(2, 6), (3, 2), (67, 1), (5985829, 1)],
  PrimeStep.lucas 727 5 [(2, 1), (3, 1), (11, 2)],
  PrimeStep.lucas 17449 14 [(2, 3), (3, 1), (727, 1)],
  PrimeStep.lucas 1012043 2 [(2, 1), (29, 1), (17449, 1)],
  PrimeStep.lucas 2301385783 3 [(2, 1), (3, 1), (379, 1), (1012043, 1)],
  PrimeStep.lucas 289974608659 2 [(2, 1), (3, 2), (7, 1), (2301385783, 1)],
  PrimeStep.lucas 43609 14 [(2, 3), (3, 1), (23, 1), (79, 1)],
  PrimeStep.lucas 809 3 [(2, 3), (101, 1)],
  PrimeStep.lucas 6473 3 [(2, 3), (809, 1)],
  PrimeStep.lucas 323651 10 [(2, 1), (5, 2), (6473, 1)],
  PrimeStep.lucas 338738315017 5 [(2, 3), (3, 1), (43609, 1), (323651, 1)],
  PrimeStep.lucas 967 5 [(2, 1), (3, 1), (7, 1), (23, 1)],
  PrimeStep.lucas 1613 3 [(2, 2), (13, 1), (31, 1)],
  PrimeStep.lucas 167519405401 11 [(2, 3), (3, 1), (5, 2), (179, 1), (967, 1), (1613, 1)],
  PrimeStep.lucas 7035815026843 2 [(2, 1), (3, 1), (7, 1), (167519405401, 1)],
  PrimeStep.lucas 883 2 [(2, 1), (3, 2), (7, 2)],
  PrimeStep.lucas 3533 2 [(2, 2), (883, 1)],
  PrimeStep.lucas 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)],
  PrimeStep.lucas 49823 5 [(2, 1), (29, 1), (859, 1)],
  PrimeStep.lucas 20221712825921 3 [(2, 6), (5, 1), (359, 1), (3533, 1), (49823, 1)],
  PrimeStep.lucas 1201 11 [(2, 4), (3, 1), (5, 2)],
  PrimeStep.lucas 4019 2 [(2, 1), (7, 2), (41, 1)],
  PrimeStep.lucas 267954769 14 [(2, 4), (3, 2), (463, 1), (4019, 1)],
  PrimeStep.lucas 86889692943631 3 [(2, 1), (3, 3), (5, 1), (1201, 1), (267954769, 1)],
  PrimeStep.lucas 937 5 [(2, 3), (3, 2), (13, 1)],
  PrimeStep.lucas 351919 7 [(2, 1), (3, 3), (7, 3), (19, 1)],
  PrimeStep.lucas 367009638639001 22 [(2, 3), (3, 1), (5, 3), (7, 1), (53, 1), (937, 1), (351919, 1)],
  PrimeStep.lucas 773 2 [(2, 2), (193, 1)],
  PrimeStep.lucas 2059273 5 [(2, 3), (3, 2), (37, 1), (773, 1)],
  PrimeStep.lucas 4077360541 2 [(2, 2), (3, 2), (5, 1), (11, 1), (2059273, 1)],
  PrimeStep.lucas 34029651075187 2 [(2, 1), (3, 1), (13, 1), (107, 1), (4077360541, 1)],
  PrimeStep.lucas 1157008136556359 31 [(2, 1), (17, 1), (34029651075187, 1)],
  PrimeStep.lucas 1009 11 [(2, 4), (3, 2), (7, 1)],
  PrimeStep.lucas 5741 2 [(2, 2), (5, 1), (7, 1), (41, 1)],
  PrimeStep.lucas 6131 2 [(2, 1), (5, 1), (613, 1)],
  PrimeStep.lucas 12263 5 [(2, 1), (6131, 1)],
  PrimeStep.lucas 2080629793447631 17 [(2, 1), (5, 1), (29, 1), (101, 1), (1009, 1), (5741, 1), (12263, 1)],
  PrimeStep.lucas 827 2 [(2, 1), (7, 1), (59, 1)],
  PrimeStep.lucas 11579 2 [(2, 1), (7, 1), (827, 1)],
  PrimeStep.lucas 2699 2 [(2, 1), (19, 1), (71, 1)],
  PrimeStep.lucas 5399 7 [(2, 1), (2699, 1)],
  PrimeStep.lucas 10799 19 [(2, 1), (5399, 1)],
  PrimeStep.lucas 21599 7 [(2, 1), (10799, 1)],
  PrimeStep.lucas 1284665323 3 [(2, 1), (3, 1), (23, 1), (431, 1), (21599, 1)],
  PrimeStep.lucas 8032575478509181 11 [(2, 2), (3, 3), (5, 1), (11579, 1), (1284665323, 1)],
  PrimeStep.lucas 10223 5 [(2, 1), (19, 1), (269, 1)],
  PrimeStep.lucas 367 6 [(2, 1), (3, 1), (61, 1)],
  PrimeStep.lucas 6607 3 [(2, 1), (3, 2), (367, 1)],
  PrimeStep.lucas 1423 3 [(2, 1), (3, 2), (79, 1)],
  PrimeStep.lucas 17077 2 [(2, 2), (3, 1), (1423, 1)],
  PrimeStep.lucas 7897941731 2 [(2, 1), (5, 1), (7, 1), (6607, 1), (17077, 1)],
  PrimeStep.lucas 141296152053022751 7 [(2, 1), (5, 3), (7, 1), (10223, 1), (7897941731, 1)],
  PrimeStep.lucas 282592304106045503 5 [(2, 1), (141296152053022751, 1)],
  PrimeStep.lucas 7103 5 [(2, 1), (53, 1), (67, 1)],
  PrimeStep.lucas 14207 5 [(2, 1), (7103, 1)],
  PrimeStep.lucas 2415191 11 [(2, 1), (5, 1), (17, 1), (14207, 1)],
  PrimeStep.lucas 19321529 3 [(2, 3), (2415191, 1)],
  PrimeStep.lucas 1901 2 [(2, 2), (5, 2), (19, 1)],
  PrimeStep.lucas 257 3 [(2, 8)],
  PrimeStep.lucas 1543 5 [(2, 1), (3, 1), (257, 1)],
  PrimeStep.lucas 70979 2 [(2, 1), (23, 1), (1543, 1)],
  PrimeStep.lucas 8095864741 6 [(2, 2), (3, 1), (5, 1), (1901, 1), (70979, 1)],
  PrimeStep.lucas 312848970746617979 2 [(2, 1), (19321529, 1), (8095864741, 1)],
  PrimeStep.lucas 1033 5 [(2, 3), (3, 1), (43, 1)],
  PrimeStep.lucas 4133 2 [(2, 2), (1033, 1)],
  PrimeStep.lucas 96053 2 [(2, 2), (11, 1), (37, 1), (59, 1)],
  PrimeStep.lucas 1303 6 [(2, 1), (3, 1), (7, 1), (31, 1)],
  PrimeStep.lucas 969433 5 [(2, 3), (3, 1), (31, 1), (1303, 1)],
  PrimeStep.lucas 3877733 2 [(2, 2), (969433, 1)],
  PrimeStep.lucas 8194293532679 7 [(2, 1), (11, 1), (96053, 1), (3877733, 1)],
  PrimeStep.lucas 338670151705623071 11 [(2, 1), (5, 1), (4133, 1), (8194293532679, 1)],
  PrimeStep.lucas 569 3 [(2, 3), (71, 1)],
  PrimeStep.lucas 1427 2 [(2, 1), (23, 1), (31, 1)],
  PrimeStep.lucas 65647709 14 [(2, 2), (7, 1), (31, 1), (53, 1), (1427, 1)],
  PrimeStep.lucas 525181673 3 [(2, 3), (65647709, 1)],
  PrimeStep.lucas 50417440609 11 [(2, 5), (3, 1), (525181673, 1)],
  PrimeStep.lucas 757063750615089191 7 [(2, 1), (5, 1), (7, 1), (13, 1), (29, 1), (569, 1), (50417440609, 1)],
  PrimeStep.lucas 647 5 [(2, 1), (17, 1), (19, 1)],
  PrimeStep.lucas 1049 3 [(2, 3), (131, 1)],
  PrimeStep.lucas 2099 2 [(2, 1), (1049, 1)],
  PrimeStep.lucas 1385341 2 [(2, 2), (3, 1), (5, 1), (11, 1), (2099, 1)],
  PrimeStep.lucas 19231 6 [(2, 1), (3, 1), (5, 1), (641, 1)],
  PrimeStep.lucas 159540377 3 [(2, 3), (17, 1), (61, 1), (19231, 1)],
  PrimeStep.lucas 1429985330425713791 7 [(2, 1), (5, 1), (647, 1), (1385341, 1), (159540377, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 1223 5 [(2, 1), (13, 1), (47, 1)],
  PrimeStep.lucas 1451 2 [(2, 1), (5, 2), (29, 1)],
  PrimeStep.lucas 1789 6 [(2, 2), (3, 1), (149, 1)],
  PrimeStep.lucas 5528011 2 [(2, 1), (3, 1), (5, 1), (103, 1), (1789, 1)],
  PrimeStep.lucas 16042287923 2 [(2, 1), (1451, 1), (5528011, 1)],
  PrimeStep.lucas 19497330328135126699 7 [(2, 1), (3, 3), (7, 1), (11, 1), (239, 1), (1223, 1), (16042287923, 1)],
  PrimeStep.lucas 1619 2 [(2, 1), (809, 1)],
  PrimeStep.lucas 3257 3 [(2, 3), (11, 1), (37, 1)],
  PrimeStep.lucas 281 3 [(2, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 563 2 [(2, 1), (281, 1)],
  PrimeStep.lucas 271 6 [(2, 1), (3, 3), (5, 1)],
  PrimeStep.lucas 1627 3 [(2, 1), (3, 1), (271, 1)],
  PrimeStep.lucas 123653 2 [(2, 2), (19, 1), (1627, 1)],
  PrimeStep.lucas 2784665561 3 [(2, 3), (5, 1), (563, 1), (123653, 1)],
  PrimeStep.lucas 1492580740697 3 [(2, 3), (67, 1), (2784665561, 1)],
  PrimeStep.lucas 204633055377315730127 5 [(2, 1), (13, 1), (1619, 1), (3257, 1), (1492580740697, 1)],
  PrimeStep.lucas 353 3 [(2, 5), (11, 1)],
  PrimeStep.lucas 542299 2 [(2, 1), (3, 1), (19, 1), (67, 1), (71, 1)],
  PrimeStep.lucas 103036811 6 [(2, 1), (5, 1), (19, 1), (542299, 1)],
  PrimeStep.lucas 6577 5 [(2, 4), (3, 1), (137, 1)],
  PrimeStep.lucas 1762637 2 [(2, 2), (67, 1), (6577, 1)],
  PrimeStep.lucas 1156289873 3 [(2, 4), (41, 1), (1762637, 1)],
  PrimeStep.lucas 336452549201974368473 3 [(2, 3), (353, 1), (103036811, 1), (1156289873, 1)],
  PrimeStep.lucas 215051 7 [(2, 1), (5, 2), (11, 1), (17, 1), (23, 1)],
  PrimeStep.lucas 27003029 2 [(2, 2), (13, 1), (19, 1), (151, 1), (181, 1)],
  PrimeStep.lucas 18396665937869473 5 [(2, 5), (3, 2), (11, 1), (215051, 1), (27003029, 1)],
  PrimeStep.lucas 1707578532353044483861 34 [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (17, 1), (18396665937869473, 1)],
  PrimeStep.lucas 1193 3 [(2, 3), (149, 1)],
  PrimeStep.lucas 3559 3 [(2, 1), (3, 1), (593, 1)],
  PrimeStep.lucas 121007 5 [(2, 1), (17, 1), (3559, 1)],
  PrimeStep.lucas 653 2 [(2, 2), (163, 1)],
  PrimeStep.lucas 20897 3 [(2, 5), (653, 1)],
  PrimeStep.lucas 8149831 3 [(2, 1), (3, 1), (5, 1), (13, 1), (20897, 1)],
  PrimeStep.lucas 585794840291299 2 [(2, 1), (3, 3), (11, 1), (121007, 1), (8149831, 1)],
  PrimeStep.lucas 8236684339294187266703 5 [(2, 1), (71, 1), (83, 1), (1193, 1), (585794840291299, 1)],
  PrimeStep.lucas 607 3 [(2, 1), (3, 1), (101, 1)],
  PrimeStep.lucas 271273 5 [(2, 3), (3, 1), (89, 1), (127, 1)],
  PrimeStep.lucas 3823 3 [(2, 1), (3, 1), (7, 2), (13, 1)],
  PrimeStep.lucas 726371 6 [(2, 1), (5, 1), (19, 1), (3823, 1)],
  PrimeStep.lucas 1452743 5 [(2, 1), (726371, 1)],
  PrimeStep.lucas 735087959 7 [(2, 1), (11, 1), (23, 1), (1452743, 1)],
  PrimeStep.lucas 1470175919 7 [(2, 1), (735087959, 1)],
  PrimeStep.lucas 8255035499208463546901 2 [(2, 2), (5, 2), (11, 1), (31, 1), (607, 1), (271273, 1), (1470175919, 1)],
  PrimeStep.lucas 529313 3 [(2, 5), (7, 1), (17, 1), (139, 1)],
  PrimeStep.lucas 701 2 [(2, 2), (5, 2), (7, 1)],
  PrimeStep.lucas 37441 17 [(2, 6), (3, 2), (5, 1), (13, 1)],
  PrimeStep.lucas 1259814769 7 [(2, 4), (3, 1), (701, 1), (37441, 1)],
  PrimeStep.lucas 90658558935333766280887 3 [(2, 1), (3, 1), (113, 1), (239, 1), (839, 1), (529313, 1), (1259814769, 1)]
]
lemma chunk15Bank_ok : checkBank chunk15Bank smallBaseKnown = true := by decide +kernel
def chunk15Known : List ℕ := bankPrimes chunk15Bank smallBaseKnown
lemma chunk15Known_prime : ∀ q ∈ chunk15Known, q.Prime :=
  checkBank_sound chunk15Bank smallBaseKnown smallBaseKnown_prime chunk15Bank_ok
def chunk15Certs : List (ℕ × RCert) :=
[
  (177559, RCert.comp 353),
  (177587, RCert.comp 257),
  (177589, RCert.primeFac [(4467918823, 1), (20221712825921, 1)] []),
  (177623, RCert.primeFac [(277, 1), (431, 1), (757063750615089191, 1)] []),
  (177643, RCert.comp 401),
  (177659, RCert.comp 101),
  (177673, RCert.comp 127),
  (177677, RCert.primeFac [(613, 1), (18367, 1), (8032575478509181, 1)] []),
  (177679, RCert.primeFac [(23, 1), (12569, 1), (312848970746617979, 1)] []),
  (177739, RCert.primeFac [(53, 1), (1707578532353044483861, 1)] []),
  (177743, RCert.primeFac [(269, 1), (336452549201974368473, 1)] []),
  (177757, RCert.comp 149),
  (177763, RCert.primeFac [(4643, 1), (19497330328135126699, 1)] []),
  (177797, RCert.primeFac [(267401, 1), (338670151705623071, 1)] []),
  (177809, RCert.comp 269),
  (177833, RCert.comp 163),
  (177839, RCert.primeFac [(11, 1), (8236684339294187266703, 1)] []),
  (177883, RCert.primeFac [(11, 1), (41, 1), (751, 1), (38039, 1), (7035815026843, 1)] []),
  (177887, RCert.primeFac [(443, 1), (204633055377315730127, 1)] []),
  (177889, RCert.primeFac [(101, 1), (641, 1), (673, 1), (2080629793447631, 1)] []),
  (177893, RCert.primeFac [(90658558935333766280887, 1)] []),
  (177907, RCert.primeFac [(67, 1), (1169677, 1), (1157008136556359, 1)] []),
  (177917, RCert.primeFac [(223, 1), (1439, 1), (282592304106045503, 1)] []),
  (177923, RCert.comp 181),
  (177929, RCert.primeFac [(71, 1), (379, 1), (2777, 1), (3583, 1), (338738315017, 1)] []),
  (177943, RCert.primeFac [(23, 1), (211, 1), (50929, 1), (367009638639001, 1)] []),
  (177949, RCert.primeFac [(11, 1), (463, 1), (77105779, 1), (231005112769, 1)] []),
  (177953, RCert.primeFac [(1044079237, 1), (86889692943631, 1)] []),
  (177959, RCert.comp 251),
  (177967, RCert.primeFac [(107, 1), (593, 1), (1429985330425713791, 1)] []),
  (177979, RCert.primeFac [(11, 1), (101, 1), (281679077, 1), (289974608659, 1)] []),
  (178037, RCert.primeFac [(11, 1), (8255035499208463546901, 1)] [])
]
lemma chunk15Range_ok : checkRangeAuto chunk15Known 177558 500 chunk15Certs = true := by decide +kernel
lemma reduced_chunk15 : ReducedDivisorRange 177558 178057 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk15Known chunk15Known_prime 500 177558 chunk15Certs chunk15Range_ok
    r hlo (by omega)

/-! ### Chunk 16: `r ∈ [178058, 178557]` (500 ints, 35 sparse certs, 166 Pratt steps) -/
def chunk16Bank : List PrimeStep :=
[
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 491 2 [(2, 1), (5, 1), (7, 2)],
  PrimeStep.lucas 673 5 [(2, 5), (3, 1), (7, 1)],
  PrimeStep.lucas 907 2 [(2, 1), (3, 1), (151, 1)],
  PrimeStep.lucas 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)],
  PrimeStep.lucas 1553 3 [(2, 4), (97, 1)],
  PrimeStep.lucas 263 5 [(2, 1), (131, 1)],
  PrimeStep.lucas 1579 3 [(2, 1), (3, 1), (263, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 2153 3 [(2, 3), (269, 1)],
  PrimeStep.lucas 1031 14 [(2, 1), (5, 1), (103, 1)],
  PrimeStep.lucas 2063 5 [(2, 1), (1031, 1)],
  PrimeStep.lucas 4127 5 [(2, 1), (2063, 1)],
  PrimeStep.lucas 5351 11 [(2, 1), (5, 2), (107, 1)],
  PrimeStep.lucas 397 5 [(2, 2), (3, 2), (11, 1)],
  PrimeStep.lucas 6353 3 [(2, 4), (397, 1)],
  PrimeStep.lucas 9521 3 [(2, 4), (5, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 1567 3 [(2, 1), (3, 3), (29, 1)],
  PrimeStep.lucas 25073 3 [(2, 4), (1567, 1)],
  PrimeStep.lucas 37951 3 [(2, 1), (3, 1), (5, 2), (11, 1), (23, 1)],
  PrimeStep.lucas 51517 6 [(2, 2), (3, 5), (53, 1)],
  PrimeStep.lucas 317 2 [(2, 2), (79, 1)],
  PrimeStep.lucas 58963 3 [(2, 1), (3, 1), (31, 1), (317, 1)],
  PrimeStep.lucas 73651 2 [(2, 1), (3, 1), (5, 2), (491, 1)],
  PrimeStep.lucas 3469 2 [(2, 2), (3, 1), (17, 2)],
  PrimeStep.lucas 13877 2 [(2, 2), (3469, 1)],
  PrimeStep.lucas 360803 2 [(2, 1), (13, 1), (13877, 1)],
  PrimeStep.lucas 393721 7 [(2, 3), (3, 1), (5, 1), (17, 1), (193, 1)],
  PrimeStep.lucas 487 3 [(2, 1), (3, 5)],
  PrimeStep.lucas 1949 2 [(2, 2), (487, 1)],
  PrimeStep.lucas 35083 2 [(2, 1), (3, 2), (1949, 1)],
  PrimeStep.lucas 420997 2 [(2, 2), (3, 1), (35083, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 1918879 30 [(2, 1), (3, 1), (13, 1), (73, 1), (337, 1)],
  PrimeStep.lucas 383 5 [(2, 1), (191, 1)],
  PrimeStep.lucas 509 2 [(2, 2), (127, 1)],
  PrimeStep.lucas 1949471 41 [(2, 1), (5, 1), (383, 1), (509, 1)],
  PrimeStep.lucas 19483 2 [(2, 1), (3, 1), (17, 1), (191, 1)],
  PrimeStep.lucas 16677449 3 [(2, 3), (107, 1), (19483, 1)],
  PrimeStep.lucas 4273 5 [(2, 4), (3, 1), (89, 1)],
  PrimeStep.lucas 27099367 3 [(2, 1), (3, 1), (7, 1), (151, 1), (4273, 1)],
  PrimeStep.lucas 229 6 [(2, 2), (3, 1), (19, 1)],
  PrimeStep.lucas 67202341 2 [(2, 2), (3, 1), (5, 1), (67, 1), (73, 1), (229, 1)],
  PrimeStep.lucas 198971 2 [(2, 1), (5, 1), (101, 1), (197, 1)],
  PrimeStep.lucas 631931897 3 [(2, 3), (397, 1), (198971, 1)],
  PrimeStep.lucas 1459 3 [(2, 1), (3, 6)],
  PrimeStep.lucas 809 3 [(2, 3), (101, 1)],
  PrimeStep.lucas 1619 2 [(2, 1), (809, 1)],
  PrimeStep.lucas 274006037 2 [(2, 2), (29, 1), (1459, 1), (1619, 1)],
  PrimeStep.lucas 1644036223 3 [(2, 1), (3, 1), (274006037, 1)],
  PrimeStep.lucas 2287 19 [(2, 1), (3, 2), (127, 1)],
  PrimeStep.lucas 1024577 3 [(2, 6), (7, 1), (2287, 1)],
  PrimeStep.lucas 180325553 3 [(2, 4), (11, 1), (1024577, 1)],
  PrimeStep.lucas 3606511061 2 [(2, 2), (5, 1), (180325553, 1)],
  PrimeStep.lucas 239 7 [(2, 1), (7, 1), (17, 1)],
  PrimeStep.lucas 379 2 [(2, 1), (3, 3), (7, 1)],
  PrimeStep.lucas 1083941 2 [(2, 2), (5, 1), (11, 1), (13, 1), (379, 1)],
  PrimeStep.lucas 74609826913 5 [(2, 5), (3, 2), (239, 1), (1083941, 1)],
  PrimeStep.lucas 1049 3 [(2, 3), (131, 1)],
  PrimeStep.lucas 162017 3 [(2, 5), (61, 1), (83, 1)],
  PrimeStep.lucas 111151114783 3 [(2, 1), (3, 1), (109, 1), (1049, 1), (162017, 1)],
  PrimeStep.lucas 104801 13 [(2, 5), (5, 2), (131, 1)],
  PrimeStep.lucas 3354260807 5 [(2, 1), (13, 1), (1231, 1), (104801, 1)],
  PrimeStep.lucas 603766945261 10 [(2, 2), (3, 2), (5, 1), (3354260807, 1)],
  PrimeStep.lucas 313 10 [(2, 3), (3, 1), (13, 1)],
  PrimeStep.lucas 89891 7 [(2, 1), (5, 1), (89, 1), (101, 1)],
  PrimeStep.lucas 1377251472851 2 [(2, 1), (5, 2), (11, 1), (89, 1), (313, 1), (89891, 1)],
  PrimeStep.lucas 2801 3 [(2, 4), (5, 2), (7, 1)],
  PrimeStep.lucas 10307681 3 [(2, 5), (5, 1), (23, 1), (2801, 1)],
  PrimeStep.lucas 20615363 2 [(2, 1), (10307681, 1)],
  PrimeStep.lucas 41230727 5 [(2, 1), (20615363, 1)],
  PrimeStep.lucas 3506013639719 13 [(2, 1), (17, 1), (41, 1), (61, 1), (41230727, 1)],
  PrimeStep.lucas 2069 2 [(2, 2), (11, 1), (47, 1)],
  PrimeStep.lucas 252419 2 [(2, 1), (61, 1), (2069, 1)],
  PrimeStep.lucas 241 7 [(2, 4), (3, 1), (5, 1)],
  PrimeStep.lucas 2411 6 [(2, 1), (5, 1), (241, 1)],
  PrimeStep.lucas 77153 3 [(2, 5), (2411, 1)],
  PrimeStep.lucas 2314591 11 [(2, 1), (3, 1), (5, 1), (77153, 1)],
  PrimeStep.lucas 24538363316419 2 [(2, 1), (3, 1), (7, 1), (252419, 1), (2314591, 1)],
  PrimeStep.lucas 827 2 [(2, 1), (7, 1), (59, 1)],
  PrimeStep.lucas 11579 2 [(2, 1), (7, 1), (827, 1)],
  PrimeStep.lucas 16001 3 [(2, 7), (5, 3)],
  PrimeStep.lucas 42571 2 [(2, 1), (3, 2), (5, 1), (11, 1), (43, 1)],
  PrimeStep.lucas 31549466694437 2 [(2, 2), (11579, 1), (16001, 1), (42571, 1)],
  PrimeStep.lucas 1583 5 [(2, 1), (7, 1), (113, 1)],
  PrimeStep.lucas 11257 10 [(2, 3), (3, 1), (7, 1), (67, 1)],
  PrimeStep.lucas 405253 2 [(2, 2), (3, 2), (11257, 1)],
  PrimeStep.lucas 2431519 3 [(2, 1), (3, 1), (405253, 1)],
  PrimeStep.lucas 230945674621 2 [(2, 2), (3, 1), (5, 1), (1583, 1), (2431519, 1)],
  PrimeStep.lucas 55426961909041 23 [(2, 4), (3, 1), (5, 1), (230945674621, 1)],
  PrimeStep.lucas 347 2 [(2, 1), (173, 1)],
  PrimeStep.lucas 17351 11 [(2, 1), (5, 2), (347, 1)],
  PrimeStep.lucas 34703 5 [(2, 1), (17351, 1)],
  PrimeStep.lucas 493993 13 [(2, 3), (3, 3), (2287, 1)],
  PrimeStep.lucas 536476399 3 [(2, 1), (3, 1), (181, 1), (493993, 1)],
  PrimeStep.lucas 47399748848069363 2 [(2, 1), (19, 1), (67, 1), (34703, 1), (536476399, 1)],
  PrimeStep.lucas 7057 5 [(2, 4), (3, 2), (7, 2)],
  PrimeStep.lucas 877 2 [(2, 2), (3, 1), (73, 1)],
  PrimeStep.lucas 15787 2 [(2, 1), (3, 2), (877, 1)],
  PrimeStep.lucas 9604097 3 [(2, 10), (83, 1), (113, 1)],
  PrimeStep.lucas 172873747 3 [(2, 1), (3, 2), (9604097, 1)],
  PrimeStep.lucas 231116002851896077 2 [(2, 2), (3, 1), (7057, 1), (15787, 1), (172873747, 1)],
  PrimeStep.lucas 461 2 [(2, 2), (5, 1), (23, 1)],
  PrimeStep.lucas 4261 2 [(2, 2), (3, 1), (5, 1), (71, 1)],
  PrimeStep.lucas 142499003 2 [(2, 1), (31, 2), (151, 1), (491, 1)],
  PrimeStep.lucas 7742415267430496581 7 [(2, 2), (3, 1), (5, 1), (461, 2), (4261, 1), (142499003, 1)],
  PrimeStep.lucas 241093 2 [(2, 2), (3, 2), (37, 1), (181, 1)],
  PrimeStep.lucas 4027 3 [(2, 1), (3, 1), (11, 1), (61, 1)],
  PrimeStep.lucas 28873591 3 [(2, 1), (3, 1), (5, 1), (239, 1), (4027, 1)],
  PrimeStep.lucas 14328976637343839201 3 [(2, 5), (5, 2), (31, 1), (83, 1), (241093, 1), (28873591, 1)],
  PrimeStep.lucas 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)],
  PrimeStep.lucas 51521 3 [(2, 6), (5, 1), (7, 1), (23, 1)],
  PrimeStep.lucas 1873 10 [(2, 4), (3, 2), (13, 1)],
  PrimeStep.lucas 18731 2 [(2, 1), (5, 1), (1873, 1)],
  PrimeStep.lucas 6668237 2 [(2, 2), (89, 1), (18731, 1)],
  PrimeStep.lucas 17009854758472522571 7 [(2, 1), (5, 1), (13, 1), (23, 1), (29, 1), (571, 1), (51521, 1), (6668237, 1)],
  PrimeStep.lucas 2333 2 [(2, 2), (11, 1), (53, 1)],
  PrimeStep.lucas 27997 5 [(2, 2), (3, 1), (2333, 1)],
  PrimeStep.lucas 44953 5 [(2, 3), (3, 1), (1873, 1)],
  PrimeStep.lucas 214695529 7 [(2, 3), (3, 1), (199, 1), (44953, 1)],
  PrimeStep.lucas 640222067479 6 [(2, 1), (3, 1), (7, 1), (71, 1), (214695529, 1)],
  PrimeStep.lucas 74099044720748333443 5 [(2, 1), (3, 1), (13, 1), (53, 1), (27997, 1), (640222067479, 1)],
  PrimeStep.lucas 6514751 11 [(2, 1), (5, 3), (11, 1), (23, 1), (103, 1)],
  PrimeStep.lucas 4861 11 [(2, 2), (3, 5), (5, 1)],
  PrimeStep.lucas 1658427371 2 [(2, 1), (5, 1), (109, 1), (313, 1), (4861, 1)],
  PrimeStep.lucas 100284968430215782123 2 [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (6514751, 1), (1658427371, 1)],
  PrimeStep.lucas 13697 3 [(2, 7), (107, 1)],
  PrimeStep.lucas 273941 2 [(2, 2), (5, 1), (13697, 1)],
  PrimeStep.lucas 5081 3 [(2, 3), (5, 1), (127, 1)],
  PrimeStep.lucas 9151 3 [(2, 1), (3, 1), (5, 2), (61, 1)],
  PrimeStep.lucas 54907 2 [(2, 1), (3, 1), (9151, 1)],
  PrimeStep.lucas 21303917 2 [(2, 2), (97, 1), (54907, 1)],
  PrimeStep.lucas 9742068204931 2 [(2, 1), (3, 2), (5, 1), (5081, 1), (21303917, 1)],
  PrimeStep.lucas 175357227688759 3 [(2, 1), (3, 2), (9742068204931, 1)],
  PrimeStep.lucas 2113651509652598485637 2 [(2, 2), (11, 1), (273941, 1), (175357227688759, 1)],
  PrimeStep.lucas 227 2 [(2, 1), (113, 1)],
  PrimeStep.lucas 653 2 [(2, 2), (163, 1)],
  PrimeStep.lucas 1307 2 [(2, 1), (653, 1)],
  PrimeStep.lucas 156841 14 [(2, 3), (3, 1), (5, 1), (1307, 1)],
  PrimeStep.lucas 2136174421 2 [(2, 2), (3, 1), (5, 1), (227, 1), (156841, 1)],
  PrimeStep.lucas 56783 5 [(2, 1), (11, 1), (29, 1), (89, 1)],
  PrimeStep.lucas 56328737 3 [(2, 5), (31, 1), (56783, 1)],
  PrimeStep.lucas 7773365707 3 [(2, 1), (3, 1), (23, 1), (56328737, 1)],
  PrimeStep.lucas 3952053067232531393987 2 [(2, 1), (7, 1), (17, 1), (2136174421, 1), (7773365707, 1)],
  PrimeStep.lucas 293 2 [(2, 2), (73, 1)],
  PrimeStep.lucas 29429201 11 [(2, 4), (5, 2), (29, 1), (43, 1), (59, 1)],
  PrimeStep.lucas 7417 5 [(2, 3), (3, 2), (103, 1)],
  PrimeStep.lucas 1571855143 3 [(2, 1), (3, 1), (11, 1), (13, 2), (19, 1), (7417, 1)],
  PrimeStep.lucas 91081019885490483737281 17 [(2, 6), (3, 1), (5, 1), (7, 1), (293, 1), (29429201, 1), (1571855143, 1)],
  PrimeStep.lucas 307 5 [(2, 1), (3, 2), (17, 1)],
  PrimeStep.lucas 1229 2 [(2, 2), (307, 1)],
  PrimeStep.lucas 1033 5 [(2, 3), (3, 1), (43, 1)],
  PrimeStep.lucas 24793 5 [(2, 3), (3, 1), (1033, 1)],
  PrimeStep.lucas 37487017 10 [(2, 3), (3, 3), (7, 1), (24793, 1)],
  PrimeStep.lucas 557 2 [(2, 2), (139, 1)],
  PrimeStep.lucas 4457 3 [(2, 3), (557, 1)],
  PrimeStep.lucas 245785723 3 [(2, 1), (3, 1), (7, 1), (13, 1), (101, 1), (4457, 1)],
  PrimeStep.lucas 91246598011815017011063 3 [(2, 1), (3, 1), (17, 1), (79, 1), (1229, 1), (37487017, 1), (245785723, 1)],
  PrimeStep.lucas 251 6 [(2, 1), (5, 3)],
  PrimeStep.lucas 503 5 [(2, 1), (251, 1)],
  PrimeStep.lucas 1597 11 [(2, 2), (3, 1), (7, 1), (19, 1)],
  PrimeStep.lucas 4321483 3 [(2, 1), (3, 1), (11, 1), (41, 1), (1597, 1)],
  PrimeStep.lucas 5279 7 [(2, 1), (7, 1), (13, 1), (29, 1)],
  PrimeStep.lucas 10559 23 [(2, 1), (5279, 1)],
  PrimeStep.lucas 7951180417 10 [(2, 7), (3, 1), (37, 1), (53, 1), (10559, 1)],
  PrimeStep.lucas 91291595815095470271707 2 [(2, 1), (19, 1), (139, 1), (503, 1), (4321483, 1), (7951180417, 1)]
]
lemma chunk16Bank_ok : checkBank chunk16Bank smallBaseKnown = true := by decide +kernel
def chunk16Known : List ℕ := bankPrimes chunk16Bank smallBaseKnown
lemma chunk16Known_prime : ∀ q ∈ chunk16Known, q.Prime :=
  checkBank_sound chunk16Bank smallBaseKnown smallBaseKnown_prime chunk16Bank_ok
def chunk16Certs : List (ℕ × RCert) :=
[
  (178069, RCert.primeFac [(41, 1), (631931897, 1), (3506013639719, 1)] []),
  (178093, RCert.primeFac [(23, 1), (233, 1), (491, 1), (25073, 1), (1377251472851, 1)] []),
  (178097, RCert.comp 313),
  (178099, RCert.comp 241),
  (178103, RCert.primeFac [(11, 2), (97, 1), (7742415267430496581, 1)] []),
  (178117, RCert.primeFac [(43, 1), (2113651509652598485637, 1)] []),
  (178127, RCert.primeFac [(23, 1), (3952053067232531393987, 1)] []),
  (178159, RCert.comp 163),
  (178169, RCert.primeFac [(11, 1), (37951, 1), (360803, 1), (603766945261, 1)] []),
  (178183, RCert.primeFac [(1918879, 1), (47399748848069363, 1)] []),
  (178187, RCert.primeFac [(907, 1), (100284968430215782123, 1)] []),
  (178223, RCert.primeFac [(393721, 1), (231116002851896077, 1)] []),
  (178237, RCert.comp 137),
  (178247, RCert.primeFac [(5351, 1), (17009854758472522571, 1)] []),
  (178253, RCert.comp 397),
  (178259, RCert.primeFac [(6353, 1), (14328976637343839201, 1)] []),
  (178289, RCert.primeFac [(43, 1), (179, 1), (2153, 1), (73651, 1), (74609826913, 1)] []),
  (178307, RCert.primeFac [(91081019885490483737281, 1)] []),
  (178327, RCert.primeFac [(137, 1), (27099367, 1), (24538363316419, 1)] []),
  (178337, RCert.comp 139),
  (178349, RCert.primeFac [(1644036223, 1), (55426961909041, 1)] []),
  (178363, RCert.comp 173),
  (178369, RCert.comp 107),
  (178393, RCert.primeFac [(1579, 1), (51517, 1), (16677449, 1), (67202341, 1)] []),
  (178397, RCert.primeFac [(11, 1), (41, 1), (673, 1), (9521, 1), (31549466694437, 1)] []),
  (178427, RCert.comp 113),
  (178433, RCert.comp 109),
  (178439, RCert.primeFac [(1231, 1), (74099044720748333443, 1)] []),
  (178447, RCert.primeFac [(420997, 1), (1949471, 1), (111151114783, 1)] []),
  (178463, RCert.comp 179),
  (178469, RCert.primeFac [(91246598011815017011063, 1)] []),
  (178499, RCert.comp 103),
  (178513, RCert.primeFac [(91291595815095470271707, 1)] []),
  (178523, RCert.comp 167),
  (178537, RCert.primeFac [(67, 1), (1553, 1), (4127, 1), (58963, 1), (3606511061, 1)] [])
]
lemma chunk16Range_ok : checkRangeAuto chunk16Known 178058 500 chunk16Certs = true := by decide +kernel
lemma reduced_chunk16 : ReducedDivisorRange 178058 178557 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk16Known chunk16Known_prime 500 178058 chunk16Certs chunk16Range_ok
    r hlo (by omega)

/-! ### Chunk 17: `r ∈ [178558, 178817]` (260 ints, 23 sparse certs, 111 Pratt steps) -/
def chunk17Bank : List PrimeStep :=
[
  PrimeStep.lucas 233 3 [(2, 3), (29, 1)],
  PrimeStep.lucas 263 5 [(2, 1), (131, 1)],
  PrimeStep.lucas 1153 5 [(2, 7), (3, 2)],
  PrimeStep.lucas 1609 7 [(2, 3), (3, 1), (67, 1)],
  PrimeStep.lucas 16091 6 [(2, 1), (5, 1), (1609, 1)],
  PrimeStep.lucas 2351 13 [(2, 1), (5, 2), (47, 1)],
  PrimeStep.lucas 4703 5 [(2, 1), (2351, 1)],
  PrimeStep.lucas 56437 2 [(2, 2), (3, 1), (4703, 1)],
  PrimeStep.lucas 3889 11 [(2, 4), (3, 5)],
  PrimeStep.lucas 272231 7 [(2, 1), (5, 1), (7, 1), (3889, 1)],
  PrimeStep.lucas 67339 3 [(2, 1), (3, 3), (29, 1), (43, 1)],
  PrimeStep.lucas 673391 29 [(2, 1), (5, 1), (67339, 1)],
  PrimeStep.lucas 1427 2 [(2, 1), (23, 1), (31, 1)],
  PrimeStep.lucas 1241491 2 [(2, 1), (3, 1), (5, 1), (29, 1), (1427, 1)],
  PrimeStep.lucas 2927 5 [(2, 1), (7, 1), (11, 1), (19, 1)],
  PrimeStep.lucas 3044081 17 [(2, 4), (5, 1), (13, 1), (2927, 1)],
  PrimeStep.lucas 757 2 [(2, 2), (3, 3), (7, 1)],
  PrimeStep.lucas 223 3 [(2, 1), (3, 1), (37, 1)],
  PrimeStep.lucas 10259 2 [(2, 1), (23, 1), (223, 1)],
  PrimeStep.lucas 108724883 2 [(2, 1), (7, 1), (757, 1), (10259, 1)],
  PrimeStep.lucas 4441 21 [(2, 3), (3, 1), (5, 1), (37, 1)],
  PrimeStep.lucas 294891283 5 [(2, 1), (3, 2), (7, 1), (17, 1), (31, 1), (4441, 1)],
  PrimeStep.lucas 7561 13 [(2, 3), (3, 3), (5, 1), (7, 1)],
  PrimeStep.lucas 120977 3 [(2, 4), (7561, 1)],
  PrimeStep.lucas 1528665373 2 [(2, 2), (3, 5), (13, 1), (120977, 1)],
  PrimeStep.lucas 2389 2 [(2, 2), (3, 1), (199, 1)],
  PrimeStep.lucas 401 3 [(2, 4), (5, 2)],
  PrimeStep.lucas 171629 2 [(2, 2), (107, 1), (401, 1)],
  PrimeStep.lucas 8200433621 2 [(2, 2), (5, 1), (2389, 1), (171629, 1)],
  PrimeStep.lucas 541 2 [(2, 2), (3, 3), (5, 1)],
  PrimeStep.lucas 235877 2 [(2, 2), (109, 1), (541, 1)],
  PrimeStep.lucas 14274332533 2 [(2, 2), (3, 2), (41, 2), (235877, 1)],
  PrimeStep.lucas 283 3 [(2, 1), (3, 1), (47, 1)],
  PrimeStep.lucas 2558280947 2 [(2, 1), (13, 1), (59, 1), (71, 1), (83, 1), (283, 1)],
  PrimeStep.lucas 204662475761 3 [(2, 4), (5, 1), (2558280947, 1)],
  PrimeStep.lucas 337 10 [(2, 4), (3, 1), (7, 1)],
  PrimeStep.lucas 677 2 [(2, 2), (13, 2)],
  PrimeStep.lucas 29789 2 [(2, 2), (11, 1), (677, 1)],
  PrimeStep.lucas 446329182781 6 [(2, 2), (3, 2), (5, 1), (13, 1), (19, 1), (337, 1), (29789, 1)],
  PrimeStep.lucas 4759 3 [(2, 1), (3, 1), (13, 1), (61, 1)],
  PrimeStep.lucas 47591 11 [(2, 1), (5, 1), (4759, 1)],
  PrimeStep.lucas 4378373 2 [(2, 2), (23, 1), (47591, 1)],
  PrimeStep.lucas 12434579321 6 [(2, 3), (5, 1), (71, 1), (4378373, 1)],
  PrimeStep.lucas 1193719614817 5 [(2, 5), (3, 1), (12434579321, 1)],
  PrimeStep.lucas 1289 6 [(2, 3), (7, 1), (23, 1)],
  PrimeStep.lucas 2579 2 [(2, 1), (1289, 1)],
  PrimeStep.lucas 359 7 [(2, 1), (179, 1)],
  PrimeStep.lucas 719 11 [(2, 1), (359, 1)],
  PrimeStep.lucas 1439 7 [(2, 1), (719, 1)],
  PrimeStep.lucas 63317 2 [(2, 2), (11, 1), (1439, 1)],
  PrimeStep.lucas 15575983 5 [(2, 1), (3, 1), (41, 1), (63317, 1)],
  PrimeStep.lucas 2410227609421 2 [(2, 2), (3, 1), (5, 1), (2579, 1), (15575983, 1)],
  PrimeStep.lucas 7499 2 [(2, 1), (23, 1), (163, 1)],
  PrimeStep.lucas 659252089 13 [(2, 3), (3, 3), (11, 1), (37, 1), (7499, 1)],
  PrimeStep.lucas 2605364255729 3 [(2, 4), (13, 1), (19, 1), (659252089, 1)],
  PrimeStep.lucas 1009 11 [(2, 4), (3, 2), (7, 1)],
  PrimeStep.lucas 673 5 [(2, 5), (3, 1), (7, 1)],
  PrimeStep.lucas 2693 2 [(2, 2), (673, 1)],
  PrimeStep.lucas 5852863284313 5 [(2, 3), (3, 1), (11, 1), (41, 1), (199, 1), (1009, 1), (2693, 1)],
  PrimeStep.lucas 269 2 [(2, 2), (67, 1)],
  PrimeStep.lucas 5563 2 [(2, 1), (3, 3), (103, 1)],
  PrimeStep.lucas 422789 2 [(2, 2), (19, 1), (5563, 1)],
  PrimeStep.lucas 10146937 7 [(2, 3), (3, 1), (422789, 1)],
  PrimeStep.lucas 5459052107 2 [(2, 1), (269, 1), (10146937, 1)],
  PrimeStep.lucas 291120330762097 5 [(2, 4), (3, 1), (11, 1), (101, 1), (5459052107, 1)],
  PrimeStep.lucas 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)],
  PrimeStep.lucas 293 2 [(2, 2), (73, 1)],
  PrimeStep.lucas 3517 2 [(2, 2), (3, 1), (293, 1)],
  PrimeStep.lucas 35171 2 [(2, 1), (5, 1), (3517, 1)],
  PrimeStep.lucas 16741397 2 [(2, 2), (7, 1), (17, 1), (35171, 1)],
  PrimeStep.lucas 840503744904259 10 [(2, 1), (3, 2), (17, 1), (191, 1), (859, 1), (16741397, 1)],
  PrimeStep.lucas 19717 2 [(2, 2), (3, 1), (31, 1), (53, 1)],
  PrimeStep.lucas 8081 3 [(2, 4), (5, 1), (101, 1)],
  PrimeStep.lucas 4816277 2 [(2, 2), (149, 1), (8081, 1)],
  PrimeStep.lucas 1796121360680627 2 [(2, 1), (7, 2), (193, 1), (19717, 1), (4816277, 1)],
  PrimeStep.lucas 431 7 [(2, 1), (5, 1), (43, 1)],
  PrimeStep.lucas 51721 7 [(2, 3), (3, 1), (5, 1), (431, 1)],
  PrimeStep.lucas 519391 6 [(2, 1), (3, 2), (5, 1), (29, 1), (199, 1)],
  PrimeStep.lucas 161180531467 2 [(2, 1), (3, 1), (51721, 1), (519391, 1)],
  PrimeStep.lucas 2734911257932057 5 [(2, 3), (3, 1), (7, 1), (101, 1), (161180531467, 1)],
  PrimeStep.lucas 4019 2 [(2, 1), (7, 2), (41, 1)],
  PrimeStep.lucas 8039 11 [(2, 1), (4019, 1)],
  PrimeStep.lucas 2467 2 [(2, 1), (3, 2), (137, 1)],
  PrimeStep.lucas 24671 11 [(2, 1), (5, 1), (2467, 1)],
  PrimeStep.lucas 2713811 6 [(2, 1), (5, 1), (11, 1), (24671, 1)],
  PrimeStep.lucas 1490537555007773707 5 [(2, 1), (3, 2), (7, 1), (47, 1), (83, 1), (139, 1), (8039, 1), (2713811, 1)],
  PrimeStep.lucas 347 2 [(2, 1), (173, 1)],
  PrimeStep.lucas 2503 3 [(2, 1), (3, 2), (139, 1)],
  PrimeStep.lucas 2503001 3 [(2, 3), (5, 3), (2503, 1)],
  PrimeStep.lucas 653 2 [(2, 2), (163, 1)],
  PrimeStep.lucas 104927959 6 [(2, 1), (3, 2), (79, 1), (113, 1), (653, 1)],
  PrimeStep.lucas 546805625086924639 3 [(2, 1), (3, 1), (347, 1), (2503001, 1), (104927959, 1)],
  PrimeStep.lucas 77646398762343298739 2 [(2, 1), (71, 1), (546805625086924639, 1)],
  PrimeStep.lucas 487 3 [(2, 1), (3, 5)],
  PrimeStep.lucas 1949 2 [(2, 2), (487, 1)],
  PrimeStep.lucas 2741 2 [(2, 2), (5, 1), (137, 1)],
  PrimeStep.lucas 5483 2 [(2, 1), (2741, 1)],
  PrimeStep.lucas 65651 2 [(2, 1), (5, 2), (13, 1), (101, 1)],
  PrimeStep.lucas 1706927 5 [(2, 1), (13, 1), (65651, 1)],
  PrimeStep.lucas 561544844461 6 [(2, 2), (3, 1), (5, 1), (5483, 1), (1706927, 1)],
  PrimeStep.lucas 8755607214835913 3 [(2, 3), (1949, 1), (561544844461, 1)],
  PrimeStep.lucas 1728006639920015789681 3 [(2, 4), (5, 1), (2467, 1), (8755607214835913, 1)],
  PrimeStep.lucas 1999 3 [(2, 1), (3, 3), (37, 1)],
  PrimeStep.lucas 4037981 2 [(2, 2), (5, 1), (101, 1), (1999, 1)],
  PrimeStep.lucas 226126937 3 [(2, 3), (7, 1), (4037981, 1)],
  PrimeStep.lucas 1213 2 [(2, 2), (3, 1), (101, 1)],
  PrimeStep.lucas 36018823 10 [(2, 1), (3, 1), (7, 2), (101, 1), (1213, 1)],
  PrimeStep.lucas 144075293 2 [(2, 2), (36018823, 1)],
  PrimeStep.lucas 2017054103 5 [(2, 1), (7, 1), (144075293, 1)],
  PrimeStep.lucas 60511623091 21 [(2, 1), (3, 1), (5, 1), (2017054103, 1)],
  PrimeStep.lucas 91541330402699562166231 6 [(2, 1), (3, 1), (5, 1), (223, 1), (226126937, 1), (60511623091, 1)]
]
lemma chunk17Bank_ok : checkBank chunk17Bank smallBaseKnown = true := by decide +kernel
def chunk17Known : List ℕ := bankPrimes chunk17Bank smallBaseKnown
lemma chunk17Known_prime : ∀ q ∈ chunk17Known, q.Prime :=
  checkBank_sound chunk17Bank smallBaseKnown smallBaseKnown_prime chunk17Bank_ok
def chunk17Certs : List (ℕ × RCert) :=
[
  (178559, RCert.primeFac [(233, 1), (263, 1), (1490537555007773707, 1)] []),
  (178567, RCert.primeFac [(204662475761, 1), (446329182781, 1)] []),
  (178573, RCert.comp 283),
  (178583, RCert.comp 107),
  (178589, RCert.comp 271),
  (178597, RCert.primeFac [(1153, 1), (272231, 1), (291120330762097, 1)] []),
  (178603, RCert.primeFac [(108724883, 1), (840503744904259, 1)] []),
  (178609, RCert.primeFac [(11, 1), (107, 1), (77646398762343298739, 1)] []),
  (178639, RCert.primeFac [(11, 1), (71, 1), (8200433621, 1), (14274332533, 1)] []),
  (178643, RCert.primeFac [(41, 1), (1241491, 1), (1796121360680627, 1)] []),
  (178649, RCert.comp 227),
  (178667, RCert.comp 373),
  (178679, RCert.comp 197),
  (178693, RCert.primeFac [(53, 1), (294891283, 1), (5852863284313, 1)] []),
  (178709, RCert.comp 173),
  (178723, RCert.comp 313),
  (178729, RCert.comp 367),
  (178757, RCert.primeFac [(91541330402699562166231, 1)] []),
  (178793, RCert.primeFac [(11, 1), (3044081, 1), (2734911257932057, 1)] []),
  (178799, RCert.primeFac [(53, 1), (1728006639920015789681, 1)] []),
  (178807, RCert.primeFac [(11, 1), (41, 1), (97, 1), (109, 1), (16091, 1), (1193719614817, 1)] []),
  (178813, RCert.primeFac [(56437, 1), (673391, 1), (2410227609421, 1)] []),
  (178817, RCert.primeFac [(23, 1), (1528665373, 1), (2605364255729, 1)] [])
]
lemma chunk17Range_ok : checkRangeAuto chunk17Known 178558 260 chunk17Certs = true := by decide +kernel
lemma reduced_chunk17 : ReducedDivisorRange 178558 178817 := by
  intro r hlo hhi
  exact checkRangeAuto_sound chunk17Known chunk17Known_prime 260 178558 chunk17Certs chunk17Range_ok
    r hlo (by omega)

lemma reduced_all : ReducedDivisorRange 170558 178817 :=
  reduced_of_split reduced_chunk1 (reduced_of_split reduced_chunk2 (reduced_of_split reduced_chunk3 (reduced_of_split reduced_chunk4 (reduced_of_split reduced_chunk5 (reduced_of_split reduced_chunk6 (reduced_of_split reduced_chunk7 (reduced_of_split reduced_chunk8 (reduced_of_split reduced_chunk9 (reduced_of_split reduced_chunk10 (reduced_of_split reduced_chunk11 (reduced_of_split reduced_chunk12 (reduced_of_split reduced_chunk13 (reduced_of_split reduced_chunk14 (reduced_of_split reduced_chunk15 (reduced_of_split reduced_chunk16 (reduced_chunk17))))))))))))))))

theorem goal_proof :
    ∀ p q r : ℕ,
      (170558 ≤ r) →
      (r ≤ 178817) →
      (q = 1307) →
      (q < 1400) →
      (p = 37) →
      p ∈ ({37,47,53,59,67,73,79,83,89} : Finset ℕ) →
      ¬(p = 37 ∧ q = 1297) →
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
  intro p q r hr_ge' hr_le' hq_eq _hq_lt hp_eq _hp_mem _hnot1297 _hpq_lt _hqr_lt _hq_le _hr_le
    _hq_ge _hr_ge _h1 _h2 _h3 B C _hBC D K u hu_pos hu_dvd hu_sq hDuC hDKuC x y hrx hxy hPrime hNoDvd _h64

  subst hp_eq; subst hq_eq
  
  let t : ℕ := 11 * r - 1692576
  let K' : ℕ := 1692576 * 1692565 * r * (r - 1) + t
  have ht_pos : 0 < t := by dsimp only [t]; omega
  have hB : B = 2 * 1692565 * r := by dsimp only [B]
  have hC : C = 2 * 1692576 * (r - 1) := by dsimp only [C]
  have hD : D = 2 * t := by dsimp only [D, t, B, C]; omega
  have hK : K = 4 * K' := by
    dsimp only [K, K']
    rw [hC, hB, hD]
    ring
  have h2u : 2 ∣ u := by
    rcases hDuC with ⟨m, hm⟩
    rw [hC, hD, Nat.mul_assoc 2 t m] at hm
    refine ⟨u / 2, ?_⟩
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
  have ht_a : t ∣ a + 1692576 * (r - 1) := by
    rcases hDuC with ⟨m, hm⟩
    rw [hu2, hC, hD, Nat.mul_assoc 2 t m] at hm
    refine ⟨m, ?_⟩
    omega
  have ht_b : t ∣ K' / a + 1692576 * (r - 1) := by
    rw [hb_eq]
    rcases hDKuC with ⟨m, hm⟩
    rw [hv2, hC, hD, Nat.mul_assoc 2 t m] at hm
    refine ⟨m, ?_⟩
    omega
  have hx_eq : x = (a + 1692576 * (r - 1)) / t := by
    dsimp only [x]
    rw [hu2, hC, hD]
    have hnum : 2 * a + 2 * 1692576 * (r - 1) = 2 * (a + 1692576 * (r - 1)) := by ring
    rw [hnum, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
  have hy_eq : y = (K' / a + 1692576 * (r - 1)) / t := by
    dsimp only [y]
    rw [hb_eq, hv2, hC, hD]
    have hnum : 2 * b + 2 * 1692576 * (r - 1) = 2 * (b + 1692576 * (r - 1)) := by ring
    rw [hnum, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
  have htx : t * x = a + 1692576 * (r - 1) := by
    rw [hx_eq]
    exact Nat.mul_div_cancel' ht_a
  have ha_min : t * (r + 1) ≤ a + 1692576 * (r - 1) := by
    rw [← htx]
    exact Nat.mul_le_mul_left t (Nat.succ_le_of_lt hrx)
  have hr1 : 1 ≤ r := by omega
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have hrP : r.Prime := hPrime r (by simp)
  have hxP : x.Prime := hPrime x (by simp)
  have hyP : y.Prime := hPrime y (by simp)
  have hr5 : r % 5 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hr1 (hNoDvd 5 (by simp) r (by simp))
  have hr7 : r % 7 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hr1 (hNoDvd 7 (by simp) r (by simp))
  have hr37 : r % 37 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hr1 (hNoDvd 37 (by simp) r (by simp))
  have hrQ : r % 1307 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hr1 (hNoDvd 1307 (by simp) r (by simp))
  have hx5 : x % 5 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hx1 (hNoDvd 5 (by simp) x (by simp))
  have hx7 : x % 7 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hx1 (hNoDvd 7 (by simp) x (by simp))
  have hx37 : x % 37 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hx1 (hNoDvd 37 (by simp) x (by simp))
  have hxQ : x % 1307 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hx1 (hNoDvd 1307 (by simp) x (by simp))
  have hxr : x % r ≠ 1 := mod_ne_one_of_not_dvd_sub_one hx1 (hNoDvd r (by simp) x (by simp))
  have hy5 : y % 5 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd 5 (by simp) y (by simp))
  have hy7 : y % 7 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd 7 (by simp) y (by simp))
  have hy37 : y % 37 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd 37 (by simp) y (by simp))
  have hyQ : y % 1307 ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd 1307 (by simp) y (by simp))
  have hyr : y % r ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd r (by simp) y (by simp))
  have hyx : y % x ≠ 1 := mod_ne_one_of_not_dvd_sub_one hy1 (hNoDvd x (by simp) y (by simp))
  rw [hx_eq] at hrx hxP hx5 hx7 hx37 hxQ hxr
  rw [hy_eq] at hyP hy5 hy7 hy37 hyQ hyr
  rw [hx_eq, hy_eq] at hxy hyx
  exact reduced_all r hr_ge' hr_le' hrP hr5 hr7 hr37 hrQ a ha_pos ha_dvd ha_sq ha_min ht_a ht_b
    hrx hxy hxP hyP hx5 hx7 hx37 hxQ hxr hy5 hy7 hy37 hyQ hyr hyx

end P411Helper

theorem goal : (
  ∀ p q r : ℕ,
      (170558 ≤ r) →
      (r ≤ 178817) →
      (q = 1307) →
      (q < 1400) →
      (p = 37) →
      p ∈ ({37,47,53,59,67,73,79,83,89} : Finset ℕ) →
      ¬(p = 37 ∧ q = 1297) →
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
  P411Helper.goal_proof
#print axioms goal
end ProofMesh.Node_p411_p37_q1307_r3
end
