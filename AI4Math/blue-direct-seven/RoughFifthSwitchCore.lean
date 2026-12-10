import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

open Finset

namespace RoughFifthSwitch

abbrev Triple := ℕ × ℕ × ℕ

def product (t : Triple) : ℕ := t.1 * t.2.1 * t.2.2

def reflected (N : ℕ) (t : Triple) : ℕ := N - product t

def OrderedPrimes (t : Triple) : Prop :=
  t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2

noncomputable def roughWindow (N : ℕ) : Finset ℕ :=
  (range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
    1 < N-p ∧ N < (N-p).minFac^5)

private theorem product_minFac {t : Triple} (ht : OrderedPrimes t) :
    (product t).minFac = t.1 := by
  obtain ⟨hu, hv, hw, huv, hvw⟩ := ht
  have htwo : 2 ≤ product t := by
    unfold product
    exact hu.two_le.trans ((Nat.le_mul_of_pos_right _ hv.pos).trans
      (Nat.le_mul_of_pos_right _ hw.pos))
  have hmin := Nat.minFac_prime (by omega : product t ≠ 1)
  have hle : (product t).minFac ≤ t.1 := Nat.minFac_le_of_dvd hu.two_le
    ((dvd_mul_right t.1 t.2.1).trans (dvd_mul_right _ t.2.2))
  rcases hmin.dvd_mul.mp (Nat.minFac_dvd (product t)) with hd | hd
  · rcases hmin.dvd_mul.mp hd with hd | hd
    · exact (Nat.prime_dvd_prime_iff_eq hmin hu).mp hd
    · have he := (Nat.prime_dvd_prime_iff_eq hmin hv).mp hd
      omega
  · have he := (Nat.prime_dvd_prime_iff_eq hmin hw).mp hd
    omega

theorem minFac_mul_of_primes {v w : ℕ} (hv : v.Prime) (hw : w.Prime) (hvw : v < w) :
    (v*w).minFac = v := by
  have htwo : 2 ≤ v*w := hv.two_le.trans (Nat.le_mul_of_pos_right _ hw.pos)
  have hmin := Nat.minFac_prime (by omega : v*w ≠ 1)
  have hle := Nat.minFac_le_of_dvd hv.two_le (dvd_mul_right v w)
  rcases hmin.dvd_mul.mp (Nat.minFac_dvd (v*w)) with hd | hd
  · exact (Nat.prime_dvd_prime_iff_eq hmin hv).mp hd
  · have he := (Nat.prime_dvd_prime_iff_eq hmin hw).mp hd
    omega

theorem product_injOn : Set.InjOn product {t | OrderedPrimes t} := by
  rintro ⟨u,v,w⟩ ht ⟨u',v',w'⟩ ht' h
  have hu : u = u' :=
    (product_minFac ht).symm.trans ((congrArg Nat.minFac h).trans (product_minFac ht'))
  subst u'
  change u*v*w = u*v'*w' at h
  rw [Nat.mul_assoc, Nat.mul_assoc] at h
  have hp := Nat.eq_of_mul_eq_mul_left ht.1.pos h
  have hv : v = v' := (minFac_mul_of_primes ht.2.1 ht.2.2.1 ht.2.2.2.2).symm.trans
    ((congrArg Nat.minFac hp).trans (minFac_mul_of_primes ht'.2.1 ht'.2.2.1 ht'.2.2.2.2))
  subst v'
  have hw := Nat.eq_of_mul_eq_mul_left ht.2.1.pos hp
  subst w'
  rfl

/-- Each surviving reflected prime in either switching box is counted once and
belongs to the frozen rough-prime window. -/
theorem prime_count_eq_card_and_le (N : ℕ) (B : Finset Triple)
    (hB : ∀ t ∈ B, OrderedPrimes t ∧ N < t.1^5 ∧
      N < 3 * product t ∧ 3 * product t < 2*N) :
    let S := (B.filter fun t => (reflected N t).Prime).image (reflected N)
    (∑ t ∈ B, if (reflected N t).Prime then (1 : ℝ) else 0) = (S.card : ℝ) ∧
      S ⊆ roughWindow N := by
  classical
  let T := B.filter fun t => (reflected N t).Prime
  have hinj : Set.InjOn (reflected N) T := by
    intro t ht s hs he
    have h₁ := hB t (mem_filter.mp ht).1
    have h₂ := hB s (mem_filter.mp hs).1
    apply product_injOn h₁.1 h₂.1
    dsimp [reflected] at he
    omega
  refine ⟨?_, ?_⟩
  · change (∑ t ∈ B, if (reflected N t).Prime then (1 : ℝ) else 0) =
      ((T.image (reflected N)).card : ℝ)
    rw [card_image_of_injOn hinj, ← sum_filter]
    simp [T]
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    obtain ⟨htB, htP⟩ := mem_filter.mp ht
    obtain ⟨hord, hrough, hlo, hhi⟩ := hB t htB
    have he : N - reflected N t = product t := by unfold reflected; omega
    have htwo : 2 ≤ product t := by
      unfold product
      exact hord.1.two_le.trans
        ((Nat.le_mul_of_pos_right _ hord.2.1.pos).trans
          (Nat.le_mul_of_pos_right _ hord.2.2.1.pos))
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, htP, ?_, ?_, ?_, ?_⟩
    · unfold reflected
      omega
    · unfold reflected
      omega
    · unfold reflected
      omega
    · omega
    · rwa [he, product_minFac hord]

noncomputable def singularFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)

theorem singularFactor_mul {a N : ℕ} (h : a.Coprime N) :
    singularFactor (a*N) = singularFactor a * singularFactor N := by
  classical
  let f := fun p : ℕ => if 2 < p then ((p : ℝ)-1)/((p : ℝ)-2) else 1
  have he := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul a N f
  rw [h.gcd_eq_one] at he
  simpa only [f, singularFactor, Finset.prod_filter, Nat.primeFactors_one,
    Finset.prod_empty, one_mul] using he

theorem singularFactor_two_primes {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (huv : u < v) (hu2 : 2 < u) :
    singularFactor (u*v) =
      (1 + 1/((u : ℝ)-2)) * (1 + 1/((v : ℝ)-2)) := by
  have hv2 : 2 < v := hu2.trans huv
  have hcop : u.Coprime v := hu.coprime_iff_not_dvd.mpr (fun h =>
    huv.ne ((Nat.prime_dvd_prime_iff_eq hu hv).mp h))
  have hu' : 2 < (u : ℝ) := by exact_mod_cast hu2
  have hv' : 2 < (v : ℝ) := by exact_mod_cast hv2
  rw [singularFactor_mul hcop]
  have hsu : u.primeFactors.filter (fun p => 2 < p) = {u} := by
    rw [hu.primeFactors]
    exact Finset.filter_eq_self.mpr (by simpa)
  have hsv : v.primeFactors.filter (fun p => 2 < p) = {v} := by
    rw [hv.primeFactors]
    exact Finset.filter_eq_self.mpr (by simpa)
  simp only [singularFactor, hsu, hsv, prod_singleton]
  field_simp [ne_of_gt (sub_pos.mpr hu'), ne_of_gt (sub_pos.mpr hv')]
  ring

#print axioms product_injOn
#print axioms prime_count_eq_card_and_le
#print axioms singularFactor_mul
#print axioms singularFactor_two_primes

theorem rough_red_cutoff {N u : ℕ} (hN : 1 ≤ N) (hu : N^10001 < u^50000) :
    N < u^5 := by
  by_contra! h
  have hpow : (u^5)^10000 ≤ N^10000 := Nat.pow_le_pow_left h 10000
  rw [← pow_mul] at hpow
  have hstep : N^10000 ≤ N^(10000+1) := Nat.pow_le_pow_right hN (Nat.le_succ _)
  exact (not_lt_of_ge (hpow.trans hstep)) hu

theorem singularFactor_sandwich {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (huv : u < v) (hu2 : 2 < u) :
    1 ≤ singularFactor (u*v) ∧ singularFactor (u*v) ≤ 1 + 3/((u : ℝ)-2) := by
  rw [singularFactor_two_primes hu hv huv hu2]
  have hu' : 3 ≤ (u : ℝ) := by exact_mod_cast hu2
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv.le
  have hA : 0 < (u : ℝ)-2 := by linarith
  have hB : 0 < (v : ℝ)-2 := by linarith
  let d := 1/((u : ℝ)-2)
  let e := 1/((v : ℝ)-2)
  have hd : 0 ≤ d := (one_div_pos.mpr hA).le
  have he : 0 ≤ e := (one_div_pos.mpr hB).le
  have hed : e ≤ d := one_div_le_one_div_of_le hA (by linarith)
  have hd1 : d ≤ 1 := (div_le_one hA).mpr (by linarith)
  change 1 ≤ (1+d)*(1+e) ∧ (1+d)*(1+e) ≤ 1+3/((u : ℝ)-2)
  have hde : d*e ≤ d := mul_le_of_le_one_right hd (hed.trans hd1)
  have hde0 := mul_nonneg hd he
  rw [show 3/((u : ℝ)-2) = 3*d by unfold d; ring]
  constructor <;> nlinarith only [hd, he, hed, hde, hde0]

#print axioms rough_red_cutoff
#print axioms singularFactor_sandwich

noncomputable def switchBox (N : ℕ) (cut : ℕ → ℕ → Prop) : Finset Triple := by
  classical
  let P := (Icc 2 N).filter Nat.Prime
  exact (P.product (P.product P)).filter fun t =>
    let a := t.1*t.2.1
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ cut t.1 a ∧ a.Coprime N ∧
      N < 3*a*t.2.2 ∧ 3*a*t.2.2 < 2*N

def redCut (N u a : ℕ) : Prop :=
  N^10001 < u^50000 ∧ u^4 ≤ N ∧ N^5 < a^12 ∧ a^2 ≤ N

def blueCut (N u a : ℕ) : Prop := N < u^5 ∧ u^4 ≤ N ∧ a^12 ≤ N^5

noncomputable def primeImage (N : ℕ) (B : Finset Triple) : Finset ℕ :=
  (B.filter fun t => (reflected N t).Prime).image (reflected N)

/-- Factor the exact singular series term at each row and count the surviving
reflections by the cardinality of their image. -/
theorem signed_sum_eq (N : ℕ) (cut : ℕ → ℕ → Prop) (C₂ : ℝ)
    (hcut : ∀ u a : ℕ, cut u a → N < u^5) :
    let B := switchBox N cut
    (∑ t ∈ B, ((if (reflected N t).Prime then (1 : ℝ) else 0) -
      2*C₂*singularFactor (t.1*t.2.1*N)/Real.log (reflected N t : ℝ))) =
      (primeImage N B).card - (2*C₂*singularFactor N) *
        ∑ t ∈ B, singularFactor (t.1*t.2.1)/Real.log (reflected N t : ℝ) := by
  classical
  let B := switchBox N cut
  have hB (t : Triple) (ht : t ∈ B) : OrderedPrimes t ∧ N < t.1^5 ∧
      N < 3*product t ∧ 3*product t < 2*N := by
    obtain ⟨hprimes, huv, hvw, hcut', _, hlo, hhi⟩ := mem_filter.mp ht
    obtain ⟨hu, hvw'⟩ := mem_product.mp hprimes
    obtain ⟨hv, hw⟩ := mem_product.mp hvw'
    exact ⟨⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2, (mem_filter.mp hw).2, huv, hvw⟩,
      hcut _ _ hcut', by simpa only [product, mul_assoc] using hlo,
      by simpa only [product, mul_assoc] using hhi⟩
  have hcount := (prime_count_eq_card_and_le N B hB).1
  change (∑ t ∈ B, if (reflected N t).Prime then (1 : ℝ) else 0) =
    ((primeImage N B).card : ℝ) at hcount
  dsimp only
  change (∑ t ∈ B, _) = _
  rw [sum_sub_distrib, hcount, mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hcop : (t.1*t.2.1).Coprime N := (mem_filter.mp ht).2.2.2.2.1
  rw [singularFactor_mul hcop]
  ring

theorem red_signed_sum_eq (N : ℕ) (hN : 1 ≤ N) (C₂ : ℝ) :
    let B := switchBox N (redCut N)
    (∑ t ∈ B, ((if (reflected N t).Prime then (1 : ℝ) else 0) -
      2*C₂*singularFactor (t.1*t.2.1*N)/Real.log (reflected N t : ℝ))) =
      (primeImage N B).card - (2*C₂*singularFactor N) *
        ∑ t ∈ B, singularFactor (t.1*t.2.1)/Real.log (reflected N t : ℝ) :=
  signed_sum_eq N (redCut N) C₂ fun _ _ h => rough_red_cutoff hN h.1

theorem blue_signed_sum_eq (N : ℕ) (C₂ : ℝ) :
    let B := switchBox N (blueCut N)
    (∑ t ∈ B, ((if (reflected N t).Prime then (1 : ℝ) else 0) -
      2*C₂*singularFactor (t.1*t.2.1*N)/Real.log (reflected N t : ℝ))) =
      (primeImage N B).card - (2*C₂*singularFactor N) *
        ∑ t ∈ B, singularFactor (t.1*t.2.1)/Real.log (reflected N t : ℝ) :=
  signed_sum_eq N (blueCut N) C₂ fun _ _ h => h.1

#print axioms signed_sum_eq
#print axioms red_signed_sum_eq
#print axioms blue_signed_sum_eq

/-- A uniform interval for the normalized main term on either box. The
least-factor lower bound can be chosen separately for each box. -/
theorem normalized_weight_bounds {N p K u v : ℕ}
    (hN : 3 < N) (hlo : N < 3*p) (hhi : p ≤ N)
    (hK : 2 < K) (hKu : K ≤ u) (hu : u.Prime) (hv : v.Prime) (huv : u < v) :
    1 / Real.log (N : ℝ) ≤ singularFactor (u*v) / Real.log (p : ℝ) ∧
      singularFactor (u*v) / Real.log (p : ℝ) ≤
        (1 + 3/((K : ℝ)-2)) / (Real.log (N : ℝ) - Real.log 3) := by
  have hN' : (3 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hp' : (N : ℝ) < 3*(p : ℝ) := by exact_mod_cast hlo
  have hpN : (p : ℝ) ≤ N := by exact_mod_cast hhi
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog0 : 0 < Real.log (N : ℝ) - Real.log 3 := by
    rw [← Real.log_div hN0 (by norm_num)]
    exact Real.log_pos (by linarith)
  have hlogp : Real.log (N : ℝ) - Real.log 3 ≤ Real.log (p : ℝ) := by
    rw [← Real.log_div hN0 (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlogp0 := hlog0.trans_le hlogp
  have hlogN := Real.log_le_log hp0 hpN
  have hK' : (2 : ℝ) < K := by exact_mod_cast hK
  have hKu' : (K : ℝ) ≤ u := by exact_mod_cast hKu
  have hfactor := singularFactor_sandwich hu hv huv (hK.trans_le hKu)
  have hupper : singularFactor (u*v) ≤ 1 + 3/((K : ℝ)-2) := by
    apply hfactor.2.trans
    gcongr
  constructor
  · exact (one_div_le_one_div_of_le hlogp0 hlogN).trans
      (div_le_div_of_nonneg_right hfactor.1 hlogp0.le)
  · calc singularFactor (u*v) / Real.log (p : ℝ)
        ≤ singularFactor (u*v) / (Real.log (N : ℝ) - Real.log 3) :=
          div_le_div_of_nonneg_left (zero_le_one.trans hfactor.1) hlog0 hlogp
      _ ≤ _ := div_le_div_of_nonneg_right hupper hlog0.le

#print axioms normalized_weight_bounds

/-- Reflections in the two official boxes are disjoint even after keeping
only the prime values. -/
theorem red_blue_disjoint (N : ℕ) :
    Disjoint (primeImage N (switchBox N (redCut N)))
      (primeImage N (switchBox N (blueCut N))) := by
  classical
  rw [Finset.disjoint_left]
  intro p hred hblue
  obtain ⟨r, hr, hre⟩ := mem_image.mp hred
  obtain ⟨b, hb, hbe⟩ := mem_image.mp hblue
  have data (cut : ℕ → ℕ → Prop) (t : Triple) (ht : t ∈ switchBox N cut) :
      OrderedPrimes t ∧ cut t.1 (t.1*t.2.1) ∧ 3 * product t < 2*N := by
    obtain ⟨hpr, huv, hvw, hc, _, _, hhi⟩ := mem_filter.mp ht
    obtain ⟨hu, hvw'⟩ := mem_product.mp hpr
    obtain ⟨hv, hw⟩ := mem_product.mp hvw'
    exact ⟨⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2, (mem_filter.mp hw).2, huv, hvw⟩,
      hc, by simpa only [product, mul_assoc] using hhi⟩
  obtain ⟨hro, hrc, hrN⟩ := data _ r (mem_filter.mp hr).1
  obtain ⟨hbo, hbc, hbN⟩ := data _ b (mem_filter.mp hb).1
  have hrb := hre.trans hbe.symm
  unfold reflected at hrb
  have eq : r = b := product_injOn hro hbo (by omega)
  subst b
  exact (not_lt_of_ge hbc.2.2) hrc.2.2.1

#print axioms red_blue_disjoint

/-- The prime-modulus roots of the two reflected linear forms `w` and
`N-a*w`. Coprimality excludes the case where the second form vanishes
identically. -/
theorem reflected_root_count (a N q : ℕ) [Fact q.Prime] (hcop : a.Coprime N) :
    ((univ : Finset (ZMod q)).filter
      (fun w => w = 0 ∨ (N : ZMod q) - (a : ZMod q)*w = 0)).card =
      if q ∣ a*N then 1 else 2 := by
  classical
  by_cases ha : (a : ZMod q) = 0
  · have hqa : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp ha
    have hn : (N : ZMod q) ≠ 0 := by
      intro hn
      have hqN := (ZMod.natCast_eq_zero_iff N q).mp hn
      have hq1 := Nat.dvd_gcd hqa hqN
      rw [hcop.gcd_eq_one] at hq1
      have hprime : q.Prime := Fact.out
      exact hprime.ne_one (Nat.dvd_one.mp hq1)
    have he : (univ.filter fun w : ZMod q =>
        w = 0 ∨ (N : ZMod q)-(a : ZMod q)*w = 0) = {0} := by
      ext w
      simp [ha, hn]
    rw [he, card_singleton, ite_eq_left (hqa.trans (dvd_mul_right _ _))]
  · have hsub (w : ZMod q) :
        (N : ZMod q)-(a : ZMod q)*w = 0 ↔ w = (N : ZMod q)/(a : ZMod q) := by
      rw [sub_eq_zero, eq_div_iff ha, mul_comm w, eq_comm]
    have he : (univ.filter fun w : ZMod q =>
        w = 0 ∨ (N : ZMod q)-(a : ZMod q)*w = 0) = {0, (N : ZMod q)/(a : ZMod q)} := by
      ext w
      simp [hsub]
    rw [he]
    by_cases hn : (N : ZMod q) = 0
    · have hqN := (ZMod.natCast_eq_zero_iff N q).mp hn
      rw [ite_eq_left (hqN.trans (dvd_mul_left _ _))]
      simp [hn]
    · have hd : ¬ q ∣ a*N := by
        intro hd
        have he' := (ZMod.natCast_eq_zero_iff (a*N) q).mpr hd
        rw [Nat.cast_mul] at he'
        exact (mul_ne_zero ha hn) he'
      rw [ite_eq_right hd, card_insert_of_notMem]
      · simp
      · simpa [eq_comm] using (div_ne_zero hn ha)

#print axioms reflected_root_count

noncomputable def reflectedEulerFactor (a N q : ℕ) [Fact q.Prime] : ℝ :=
  let bad := ((univ : Finset (ZMod q)).filter
    (fun w => w = 0 ∨ (N : ZMod q) - (a : ZMod q)*w = 0)).card
  (1 - (bad : ℝ) / q) / (1 - 1 / (q : ℝ))^2

/-- The normalized local sieve density agrees with the exact odd-prime
factor in the frozen main term. -/
theorem reflectedEulerFactor_odd (a N q : ℕ) [Fact q.Prime] (hcop : a.Coprime N)
    (hq : 2 < q) :
    reflectedEulerFactor a N q =
      (1 - 1 / ((q : ℝ) - 1)^2) *
        (if q ∣ a*N then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) := by
  have hq' : (2 : ℝ) < q := by exact_mod_cast hq
  have h0 : (q : ℝ) ≠ 0 := by linarith
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (q : ℝ) - 2 ≠ 0 := by linarith
  have h3 : 1 - 1 / (q : ℝ) ≠ 0 := by
    intro h
    apply h1
    field_simp [h0] at h
    linarith
  unfold reflectedEulerFactor
  dsimp only
  rw [reflected_root_count a N q hcop]
  split_ifs <;> push_cast <;> field_simp [h0, h1, h2, h3] <;> ring

theorem reflectedEulerFactor_two (a N : ℕ)
    (hcop : a.Coprime N) (hN : Even N) :
    reflectedEulerFactor a N 2 = 2 := by
  have hdiv : 2 ∣ a*N := (even_iff_two_dvd.mp hN).trans (dvd_mul_left _ _)
  unfold reflectedEulerFactor
  dsimp only
  rw [reflected_root_count a N 2 hcop, ite_eq_left hdiv]
  norm_num

#print axioms reflectedEulerFactor_odd
#print axioms reflectedEulerFactor_two

noncomputable def reflectedEulerFactorAll (a N q : ℕ) : ℝ :=
  if hq : q.Prime then
    letI : Fact q.Prime := ⟨hq⟩
    reflectedEulerFactor a N q
  else 1

private noncomputable def twinTerm (q : ℕ) : ℝ :=
  if q.Prime ∧ 2 < q then 1 - 1 / ((q : ℝ)-1)^2 else 1

private theorem twinTerm_multipliable : Multipliable twinTerm := by
  have hsum : Summable (fun q : ℕ => ‖(1 - twinTerm q)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4)
    unfold twinTerm
    split_ifs with hq
    · have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq.2
      have hq0 : (0 : ℝ) < (q : ℝ)^2 := by positivity
      have hden : 0 < ((q : ℝ)-1)^2 := pow_pos (by linarith) _
      rw [sub_sub_cancel, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc 1 / ((q : ℝ)-1)^2 ≤ 4 / (q : ℝ)^2 := by
            apply (div_le_div_iff₀ hden hq0).mpr
            nlinarith
        _ = _ := by ring
    · simp
  convert multipliable_one_sub_of_summable hsum using 1
  funext q
  ring

/-- The convergent Euler product of the reflected row is exactly the
singular series used in both official switch boxes. -/
theorem reflectedEulerProduct (a N : ℕ) (hn : a*N ≠ 0)
    (hcop : a.Coprime N) (hN : Even N) :
    (∏' q : ℕ, reflectedEulerFactorAll a N q) =
      2 * (∏' q : ℕ, if q.Prime ∧ 2 < q then 1 - 1 / ((q : ℝ)-1)^2 else 1) *
        singularFactor (a*N) := by
  classical
  let T := (a*N).primeFactors.filter (fun q => 2 < q)
  let c := fun q : ℕ => if q ∈ T then ((q : ℝ)-1)/((q : ℝ)-2) else 1
  let d := fun q : ℕ => if q = 2 then (2 : ℝ) else 1
  have hc : Multipliable c := multipliable_of_ne_finset_one (s := T) (by
    intro q hq
    simp [c, hq])
  have hd : Multipliable d := multipliable_of_ne_finset_one (s := ({2} : Finset ℕ)) (by
    intro q hq
    have hq' : q ≠ 2 := by simpa using hq
    simp [d, hq'])
  have he (q : ℕ) : reflectedEulerFactorAll a N q = d q * (twinTerm q * c q) := by
    by_cases hp : q.Prime
    · by_cases hq : q = 2
      · subst q
        simp [reflectedEulerFactorAll, Nat.prime_two, reflectedEulerFactor_two a N hcop hN,
          d, twinTerm, c, T]
      · have h2 : 2 < q := lt_of_le_of_ne hp.two_le (Ne.symm hq)
        have hcq : q ∈ T ↔ q ∣ a*N := by simp [T, Nat.mem_primeFactors, hp, hn, h2]
        simpa [reflectedEulerFactorAll, hp, d, twinTerm, c, hq, h2, hcq]
          using @reflectedEulerFactor_odd a N q ⟨hp⟩ hcop h2
    · have hcq : q ∉ T := by simp [T, Nat.mem_primeFactors, hp]
      have hdq : q ≠ 2 := fun he => hp (he ▸ Nat.prime_two)
      simp [reflectedEulerFactorAll, hp, d, twinTerm, c, hcq, hdq]
  have htc : (∏' q, c q) = singularFactor (a*N) := by
    rw [tprod_eq_prod (s := T) (by intro q hq; simp [c, hq])]
    change (∏ q ∈ T, c q) = ∏ q ∈ T, ((q : ℝ)-1)/((q : ℝ)-2)
    exact prod_congr rfl (by intro q hq; simp [c, hq])
  have htd : (∏' q, d q) = 2 := by simp [d, tprod_ite_eq]
  rw [tprod_congr he, hd.tprod_mul (twinTerm_multipliable.mul hc),
    twinTerm_multipliable.tprod_mul hc, htc, htd, mul_assoc]
  rfl

#print axioms reflectedEulerProduct

/-- The multipliers are indexed by their two ordered prime factors. -/
noncomputable def switchPairs (N : ℕ) (cut : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) := by
  classical
  let P := (Icc 2 N).filter Nat.Prime
  exact (P.product P).filter fun uv =>
    uv.1 < uv.2 ∧ cut uv.1 (uv.1*uv.2) ∧ (uv.1*uv.2).Coprime N

/-- The exact integer interval left for the final prime after fixing the
multiplier. -/
def rowPrimes (N a : ℕ) : Finset ℕ :=
  (Icc (N/(3*a)+1) ((2*N-1)/(3*a))).filter Nat.Prime

theorem mem_rowPrimes {N a w : ℕ} (ha : 0 < a) :
    w ∈ rowPrimes N a ↔ w.Prime ∧ N < 3*a*w ∧ 3*a*w < 2*N := by
  have hd : 0 < 3*a := by positivity
  have hlo : N/(3*a)+1 ≤ w ↔ N < 3*a*w :=
    Nat.succ_le_iff.trans (by rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm w])
  have hhi : w ≤ (2*N-1)/(3*a) ↔ 3*a*w ≤ 2*N-1 := by
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm w]
  constructor
  · intro h
    obtain ⟨hw, hprime⟩ := mem_filter.mp h
    obtain ⟨hleft, hright⟩ := mem_Icc.mp hw
    exact ⟨hprime, hlo.mp hleft, by have := hhi.mp hright; omega⟩
  · rintro ⟨hprime, hleft, hright⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo.mpr hleft, hhi.mpr (by omega)⟩, hprime⟩

private theorem third_prime_conditions {N u v w : ℕ}
    (hN : 32 ≤ N) (hu : u.Prime) (hv : v.Prime)
    (hrough : N < u^5) (hsquare : (u*v)^2 ≤ N)
    (hlo : N < 3*(u*v)*w) (hhi : 3*(u*v)*w < 2*N) :
    v < w ∧ w ≤ N := by
  have hu3 : 3 ≤ u := by
    by_contra! hu'
    have hpow := Nat.pow_le_pow_left (show u ≤ 2 by omega) 5
    have htwo : (2 : ℕ)^5 = 32 := by decide
    omega
  have ha1 : 1 ≤ u*v := Nat.mul_pos hu.pos hv.pos
  have ha2 : 2 ≤ 3*(u*v) := by
    have := Nat.mul_le_mul_left 3 ha1
    omega
  have hwN := Nat.mul_le_mul_right w ha2
  refine ⟨?_, by omega⟩
  by_contra! hwv
  have hbound : 3*(u*v)*w ≤ (u*v)^2 := by
    calc
      3*(u*v)*w ≤ 3*(u*v)*v := Nat.mul_le_mul_left _ hwv
      _ = (u*v)*(3*v) := by ring
      _ ≤ (u*v)*(u*v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu3)
      _ = (u*v)^2 := by ring
  omega

private theorem mem_switchBox_iff_mem_row {N : ℕ} {cut : ℕ → ℕ → Prop}
    (hN : 32 ≤ N) (hcut : ∀ u a : ℕ, cut u a → N < u^5 ∧ a^2 ≤ N)
    (u v w : ℕ) :
    (u,v,w) ∈ switchBox N cut ↔
      (u,v) ∈ switchPairs N cut ∧ w ∈ rowPrimes N (u*v) := by
  classical
  constructor
  · intro ht
    obtain ⟨hp, huv, _, hc, hcop, hlo, hhi⟩ := mem_filter.mp ht
    obtain ⟨hu, hvw⟩ := mem_product.mp hp
    obtain ⟨hv, hw⟩ := mem_product.mp hvw
    have huo := (mem_filter.mp hu).2
    have hvo := (mem_filter.mp hv).2
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, huv, hc, hcop⟩,
      (mem_rowPrimes (Nat.mul_pos huo.pos hvo.pos)).mpr
        ⟨(mem_filter.mp hw).2, by simpa only [mul_assoc] using hlo,
          by simpa only [mul_assoc] using hhi⟩⟩
  · rintro ⟨hpair, hrow⟩
    obtain ⟨hp, huv, hc, hcop⟩ := mem_filter.mp hpair
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have huo := (mem_filter.mp hu).2
    have hvo := (mem_filter.mp hv).2
    obtain ⟨hw, hlo, hhi⟩ := (mem_rowPrimes (Nat.mul_pos huo.pos hvo.pos)).mp hrow
    obtain ⟨hvw, hwN⟩ := third_prime_conditions hN huo hvo (hcut _ _ hc).1
      (hcut _ _ hc).2 hlo hhi
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hu, mem_product.mpr ⟨hv, ?_⟩⟩,
      huv, hvw, hc, hcop, by simpa only [mul_assoc] using hlo,
      by simpa only [mul_assoc] using hhi⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hw.two_le, hwN⟩, hw⟩

theorem sum_switchBox_eq_rows (N : ℕ) (cut : ℕ → ℕ → Prop) (hN : 32 ≤ N)
    (hcut : ∀ u a : ℕ, cut u a → N < u^5 ∧ a^2 ≤ N) (F : Triple → ℝ) :
    (∑ t ∈ switchBox N cut, F t) =
      ∑ uv ∈ switchPairs N cut, ∑ w ∈ rowPrimes N (uv.1*uv.2), F (uv.1, uv.2, w) := by
  classical
  rw [sum_sigma']
  refine sum_nbij (fun t : Triple => (⟨(t.1,t.2.1),t.2.2⟩ : Σ _ : ℕ × ℕ, ℕ))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨u,v,w⟩ ht
    exact mem_sigma.mpr ((mem_switchBox_iff_mem_row hN hcut u v w).mp ht)
  · rintro ⟨u,v,w⟩ _ ⟨u',v',w'⟩ _ h
    cases h
    rfl
  · rintro ⟨⟨u,v⟩,w⟩ ht
    exact ⟨(u,v,w), (mem_switchBox_iff_mem_row hN hcut u v w).mpr (mem_sigma.mp ht), rfl⟩

theorem blueCut_square {N u a : ℕ} (hN : 1 ≤ N) (h : blueCut N u a) :
    a^2 ≤ N := by
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  rw [← pow_mul]
  change a^12 ≤ N^6
  exact h.2.2.trans (Nat.pow_le_pow_right hN (by decide))

theorem red_sum_eq_rows (N : ℕ) (hN : 32 ≤ N) (F : Triple → ℝ) :
    (∑ t ∈ switchBox N (redCut N), F t) =
      ∑ uv ∈ switchPairs N (redCut N), ∑ w ∈ rowPrimes N (uv.1*uv.2), F (uv.1, uv.2, w) :=
  sum_switchBox_eq_rows N _ hN
    (fun _ _ h => ⟨rough_red_cutoff (by omega) h.1, h.2.2.2⟩) F

theorem blue_sum_eq_rows (N : ℕ) (hN : 32 ≤ N) (F : Triple → ℝ) :
    (∑ t ∈ switchBox N (blueCut N), F t) =
      ∑ uv ∈ switchPairs N (blueCut N), ∑ w ∈ rowPrimes N (uv.1*uv.2), F (uv.1, uv.2, w) :=
  sum_switchBox_eq_rows N _ hN (fun _ _ h => ⟨h.1, blueCut_square (by omega) h⟩) F

#print axioms red_sum_eq_rows
#print axioms blue_sum_eq_rows

end RoughFifthSwitch
