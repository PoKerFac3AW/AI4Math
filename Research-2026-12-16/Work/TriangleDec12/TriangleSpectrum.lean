-- Adapted from lixiang90/AnalyticNumberTheory-Lean, SieveMethods/LargeSieve.lean. Apache-2.0.
-- Expose the integer-modulus Parseval and geometric sum lemmas from the local RenyiLib copy.
import RenyiLib
noncomputable section
open Complex Real Finset MeasureTheory Filter AnalyticNumberTheory.SieveMethods
open scoped Topology Matrix ArithmeticFunction.Moebius Classical InnerProductSpace
namespace TriangleSpectrum
theorem parseval_mod_prime (p : ℕ) (hp_pos : 0 < p) (b : ℕ → ℂ) :
    ((p : ℝ) * ∑ h ∈ Finset.range p, ‖b h‖ ^ 2 : ℝ) =
      ∑ r ∈ Finset.range p, ‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 := by
  have hc :
      ((p : ℂ) * ∑ h ∈ Finset.range p, ((‖b h‖ ^ 2 : ℝ) : ℂ)) =
        ∑ r ∈ Finset.range p,
          ((‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ r : ℕ,
        ((‖∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ h1 ∈ Finset.range p, ∑ h2 ∈ Finset.range p,
            b h1 * star (b h2) * e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) := by
      intro r
      let w := ∑ h ∈ Finset.range p, b h * e ((r : ℝ) * (h : ℝ) / (p : ℝ))
      have hw : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hw]
      dsimp [w]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h2 _ => ?_
      simp only [map_mul, ← Complex.star_def, ← e_neg]
      rw [mul_mul_mul_comm, ← e_add]
      have harg : (r : ℝ) * (h1 : ℝ) / (p : ℝ) + -((r : ℝ) * (h2 : ℝ) / (p : ℝ)) =
          (r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ) := by push_cast; ring
      rw [harg]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap :
        (∑ h1 ∈ Finset.range p, ∑ r ∈ Finset.range p, ∑ h2 ∈ Finset.range p,
          b h1 * star (b h2) * e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ))) =
        ∑ h1 ∈ Finset.range p, ∑ h2 ∈ Finset.range p,
          b h1 * star (b h2) * ∑ r ∈ Finset.range p, e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) := by
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h2 _ => by rw [← Finset.mul_sum]
    rw [hswap]
    have hgeo : ∀ h1 h2 : ℕ, h1 ∈ Finset.range p → h2 ∈ Finset.range p →
        ∑ r ∈ Finset.range p, e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) =
          if h1 = h2 then (p : ℂ) else 0 := by
      intro h1 h2 hh1 hh2
      rw [Finset.mem_range] at hh1 hh2
      by_cases heq : h1 = h2
      · subst heq
        simp [e_zero]
      · simp only [heq, ↓reduceIte]
        let z := e (((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ))
        have hz_pow : ∀ r : ℕ, e ((r : ℝ) * ((h1 : ℤ) - (h2 : ℤ)) / (p : ℝ)) = z ^ r := by
          intro r
          dsimp [z, e]
          rw [← Complex.exp_nat_mul]
          congr 1
          push_cast
          ring
        have hzp : z ^ p = 1 := by
          rw [← hz_pow p]
          have harg : (p : ℝ) * (((h1 : ℤ) : ℝ) - ((h2 : ℤ) : ℝ)) / (p : ℝ) =
              0 + (((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) := by
            have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
            push_cast
            field_simp [hpR]
            ring
          rw [harg, e_add_int, e_zero]
        have hz_ne : z ≠ 1 := by
          intro h1z
          dsimp [z, e] at h1z
          rw [Complex.exp_eq_one_iff] at h1z
          obtain ⟨k, hk⟩ := h1z
          have hden : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
          have hdiv : ((((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
            have hmul : (((((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) / (p : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) =
                (k : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast at hk ⊢; linear_combination hk
            exact mul_right_cancel₀ hden hmul
          have hre' := congrArg Complex.re hdiv
          simp only [← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_re] at hre'
          have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
          have hZ : (h1 : ℤ) - (h2 : ℤ) = k * (p : ℤ) := by
            have hmulR : (((h1 : ℤ) - (h2 : ℤ) : ℤ) : ℝ) = ((k * (p : ℤ) : ℤ) : ℝ) := by
              field_simp [hpR] at hre'
              push_cast at hre' ⊢
              linarith [hre']
            exact_mod_cast hmulR
          have h1Z : (h1 : ℤ) < (p : ℤ) := by exact_mod_cast hh1
          have h2Z : (h2 : ℤ) < (p : ℤ) := by exact_mod_cast hh2
          have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
          rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
          · have : k ≤ -1 := by omega
            have : k * (p : ℤ) ≤ -(p : ℤ) := by nlinarith
            omega
          · simp at hZ; omega
          · have : 1 ≤ k := by omega
            have : (p : ℤ) ≤ k * (p : ℤ) := by nlinarith
            omega
        simp_rw [hz_pow]
        have hsum_gp := geom_sum_mul z p
        rw [hzp, sub_self, mul_eq_zero] at hsum_gp
        exact hsum_gp.resolve_right (sub_ne_zero.mpr hz_ne)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h1 hh1 => ?_
    rw [Finset.sum_eq_single h1]
    · rw [hgeo h1 h1 hh1 hh1]
      simp only [ite_true]
      have hbb : b h1 * star (b h1) = ((‖b h1‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hbb]
      ring
    · intro h2 hh2 hne
      rw [hgeo h1 h2 hh1 hh2]
      simp [hne.symm]
    · intro hnot
      exact absurd hh1 hnot
  exact_mod_cast hc

theorem sum_e_div_prime_eq_zero {p r : ℕ} (hp_pos : 0 < p) (hr_pos : 0 < r) (hr_lt : r < p) :
    ∑ h ∈ Finset.range p, e ((r : ℝ) * (h : ℝ) / (p : ℝ)) = 0 := by
  let z := e ((r : ℝ) / (p : ℝ))
  have hz_pow : ∀ h : ℕ, e ((r : ℝ) * (h : ℝ) / (p : ℝ)) = z ^ h := fun h => by
    dsimp [z, e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hzp : z ^ p = 1 := by
    rw [← hz_pow p]
    have harg : (r : ℝ) * (p : ℝ) / (p : ℝ) = 0 + ((r : ℤ) : ℝ) := by
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      push_cast; field_simp [hpR]; ring
    rw [harg, e_add_int, e_zero]
  have hz_ne : z ≠ 1 := by
    intro h1z
    dsimp [z, e] at h1z
    rw [Complex.exp_eq_one_iff] at h1z
    obtain ⟨k, hk⟩ := h1z
    have hden : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hdiv : ((r : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
      have hmul : (((r : ℝ) / (p : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast at hk ⊢; linear_combination hk
      exact mul_right_cancel₀ hden hmul
    have hre := congrArg Complex.re hdiv
    simp only [← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_re] at hre
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hrZ : (r : ℤ) = k * (p : ℤ) := by
      have hmulR : ((r : ℤ) : ℝ) = ((k * (p : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hpR] at hre; linarith [hre]
      exact_mod_cast hmulR
    have hr_posZ : (0 : ℤ) < r := by exact_mod_cast hr_pos
    have hr_ltZ : (r : ℤ) < p := by exact_mod_cast hr_lt
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp_pos
    rcases le_or_gt k 0 with hk0 | hk1
    · have : k * (p : ℤ) ≤ 0 := by nlinarith
      omega
    · have : (p : ℤ) ≤ k * (p : ℤ) := by nlinarith
      omega
  simp_rw [hz_pow]
  have hsum_gp := geom_sum_mul z p
  rw [hzp, sub_self, mul_eq_zero] at hsum_gp
  exact hsum_gp.resolve_right (sub_ne_zero.mpr hz_ne)

end TriangleSpectrum
end
#print axioms TriangleSpectrum.parseval_mod_prime
