import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

namespace RedAThreeFactorBox

def primeWindow (N : ℕ) : Finset ℕ := (Icc 2 N).filter Nat.Prime

def cutoff (N u a w : ℕ) : Prop :=
  N^10001 < u^50000 ∧ u^4 ≤ N ∧ N^5 < a^12 ∧ a^2 ≤ N ∧
    a.Coprime N ∧ N < 3*a*w ∧ 3*a*w < 2*N

noncomputable def tripleBox (N : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (primeWindow N ×ˢ (primeWindow N ×ˢ primeWindow N)).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ cutoff N t.1 (t.1*t.2.1) t.2.2

noncomputable def multiplierBox (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Icc 2 N ×ˢ primeWindow N).filter fun t =>
    let u := t.1.minFac
    let v := t.1 / u
    u.Prime ∧ v.Prime ∧ u < v ∧ v < t.2 ∧ cutoff N u t.1 t.2

private theorem minFac_product {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (huv : u < v) :
    (u*v).minFac = u := by
  have h₁ : u*v ≠ 1 := by nlinarith [hu.two_le, hv.two_le]
  have hq := Nat.minFac_prime h₁
  have hle := Nat.minFac_le_of_dvd hu.two_le (dvd_mul_right u v)
  rcases hq.dvd_mul.mp (Nat.minFac_dvd (u*v)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq hu).mp h
  · have he := (Nat.prime_dvd_prime_iff_eq hq hv).mp h
    omega

private theorem factors_of_triple {N : ℕ} {u v w : ℕ}
    (h : (u, v, w) ∈ tripleBox N) :
    (u*v).minFac = u ∧ (u*v)/(u*v).minFac = v := by
  classical
  obtain ⟨huv, hcond⟩ := mem_filter.mp h
  obtain ⟨hu, hv, _⟩ := (by simpa only [mem_product] using huv :
    u ∈ primeWindow N ∧ v ∈ primeWindow N ∧ w ∈ primeWindow N)
  have hu' : u.Prime := (mem_filter.mp hu).2
  have hv' : v.Prime := (mem_filter.mp hv).2
  have he := minFac_product hu' hv' (show u < v from hcond.1)
  refine ⟨he, ?_⟩
  rw [he, Nat.mul_comm, Nat.mul_div_cancel _ hu'.pos]

/-- The actual three-prime box has one representative for every pair consisting
of its semiprime multiplier and final prime. -/
theorem image_tripleBox (N : ℕ) :
    (tripleBox N).image (fun t => (t.1*t.2.1, t.2.2)) = multiplierBox N := by
  classical
  ext t
  obtain ⟨a, w⟩ := t
  constructor
  · intro hImage
    obtain ⟨⟨u, v, w'⟩, hTriple, he⟩ := mem_image.mp hImage
    change (u*v, w') = (a, w) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨ht, hcond⟩ := mem_filter.mp hTriple
    obtain ⟨hu, hvw⟩ := mem_product.mp ht
    obtain ⟨hv, hw⟩ := mem_product.mp hvw
    obtain ⟨heu, hev⟩ := factors_of_triple hTriple
    have hu' : u.Prime := (mem_filter.mp hu).2
    have hv' : v.Prime := (mem_filter.mp hv).2
    have ha0 : 2 ≤ u*v := by nlinarith [hu'.two_le, hv'.two_le]
    have haN : u*v ≤ N := by
      have hd : (u*v)^2 ≤ N := hcond.2.2.2.2.2.1
      nlinarith
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha0, haN⟩, hw⟩, ?_⟩
    change (u*v).minFac.Prime ∧ ((u*v)/(u*v).minFac).Prime ∧
      (u*v).minFac < (u*v)/(u*v).minFac ∧ (u*v)/(u*v).minFac < w' ∧
        cutoff N (u*v).minFac (u*v) w'
    rw [hev, heu]
    exact ⟨hu', hv', hcond⟩
  · intro h
    obtain ⟨ht, hu, hv, huv, hvw, hcut⟩ := mem_filter.mp h
    obtain ⟨ha, hw⟩ := mem_product.mp ht
    let u := a.minFac
    let v := a / u
    have hprod : u*v = a := Nat.mul_div_cancel' (Nat.minFac_dvd a)
    have hwN : w ≤ N := (mem_Icc.mp (mem_filter.mp hw).1).2
    have hvN : v ≤ N := hvw.le.trans hwN
    have huN : u ≤ N := huv.le.trans hvN
    apply mem_image.mpr
    refine ⟨(u, v, w), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu.two_le, huN⟩, hu⟩,
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hv.two_le, hvN⟩, hv⟩, hw⟩⟩,
        huv, hvw, by change cutoff N u (u*v) w; rwa [hprod]⟩
    · change (u*v, w) = (a, w)
      rw [hprod]

theorem sum_tripleBox_eq_multiplierBox (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ t ∈ tripleBox N, F (t.1*t.2.1) (N-t.1*t.2.1*t.2.2)) =
      ∑ t ∈ multiplierBox N, F t.1 (N-t.1*t.2) := by
  classical
  rw [← image_tripleBox]
  symm
  apply sum_image
  rintro ⟨u, v, w⟩ h ⟨u', v', w'⟩ h' he
  have ha := congrArg Prod.fst he
  have hw := congrArg Prod.snd he
  obtain ⟨h1, h2⟩ := factors_of_triple h
  obtain ⟨h1', h2'⟩ := factors_of_triple h'
  change u*v = u'*v' at ha
  change w = w' at hw
  rw [ha] at h1 h2
  have hu := h1.symm.trans h1'
  have hv := h2.symm.trans h2'
  rw [hu, hv, hw]

/-- The reflected argument is inside the exact prime window and lies
in the reduced residue class of the target modulo the multiplier. -/
theorem reflected_window {N a w : ℕ} (h : (a,w) ∈ multiplierBox N) :
    let p := N-a*w
    N < 3*p ∧ 3*p < 2*N ∧ p ≡ N [MOD a] ∧ p.Coprime a := by
  classical
  obtain ⟨_, _, _, _, _, hcut⟩ := mem_filter.mp h
  obtain ⟨_, _, _, _, hcop, hlow, hhigh⟩ := hcut
  change N < 3 * a * w at hlow
  change 3 * a * w < 2 * N at hhigh
  rw [Nat.mul_assoc] at hlow hhigh
  let p := N-a*w
  change N < 3*p ∧ 3*p < 2*N ∧ p ≡ N [MOD a] ∧ p.Coprime a
  have haw : a*w ≤ N := by omega
  have he : a*w + p = N := by dsimp [p]; omega
  have hd : a ∣ N-p := ⟨w, by omega⟩
  refine ⟨by omega, by omega, (Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr hd, ?_⟩
  have hc : a.Coprime N := hcop
  rw [← he] at hc
  have hco : a.Coprime p := by
    rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
    apply Nat.dvd_one.mp
    rw [← hc]
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact Nat.dvd_add ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right a w)) (Nat.gcd_dvd_right _ _)
  exact hco.symm

#print axioms image_tripleBox
#print axioms sum_tripleBox_eq_multiplierBox
#print axioms reflected_window

end RedAThreeFactorBox
