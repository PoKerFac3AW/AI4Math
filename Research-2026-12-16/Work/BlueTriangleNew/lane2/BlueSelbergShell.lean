import BlueAdaptiveSpectrum
import BlueSelberg
open Finset TriangleSharp BlueCenteredPhysical
open scoped ArithmeticFunction.Moebius

namespace TriangleSpectrum
noncomputable section

/-- Full Selberg coefficients, cut in the reduced denominator, not the divisor d. -/
def topCoeff (Q q : ℕ) : ℂ :=
  if Q ≤ 2*q then coeff Q (selbergW Q) q else 0

def bottomCoeff (Q q : ℕ) : ℂ :=
  if Q ≤ 2*q then 0 else coeff Q (selbergW Q) q

lemma topCoeff_exact (Q q : ℕ) (hq : q ∈ Icc 1 Q) (ht : Q ≤ 2*q) :
    topCoeff Q q = (selbergW Q q:ℂ) / q := by
  obtain ⟨hpos,hmax⟩ := mem_Icc.mp hq
  rw [topCoeff,if_pos ht,coeff,sum_eq_single_of_mem q hq,if_pos (dvd_refl q)]
  intro d hd he
  by_cases hv : q ∣ d
  · obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    have hlt : q < d := lt_of_le_of_ne (Nat.le_of_dvd hd1 hv) (Ne.symm he)
    have hdq : d = Q := by
      have e : 2*q ≤ d := by
        obtain ⟨k,rfl⟩ := hv
        have hk : 1 < k := by
          by_contra! t
          have := Nat.mul_le_mul_left q t
          omega
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hk
      omega
    subst d
    have hd' : (Q:ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    simp [hv,selbergW,div_self hd']
  · simp [hv]

lemma topCoeff_norm (Q q : ℕ) (hq : q ∈ Icc 1 Q) (ht : Q ≤ 2*q) :
    ‖topCoeff Q q‖^2 * (q:ℝ)^2 ≤ (Real.log 2)^2 := by
  obtain ⟨hpos,hmax⟩ := mem_Icc.mp hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast hpos
  have h1 : 1 ≤ (Q:ℝ)/q := (one_le_div hp).mpr (by exact_mod_cast hmax)
  have h2 : (Q:ℝ)/q ≤ 2 := (div_le_iff₀ hp).mpr (by exact_mod_cast ht)
  rw [topCoeff_exact Q q hq ht, ← mul_pow, norm_div, Complex.norm_natCast,
      div_mul_cancel₀ _ hp.ne', Complex.norm_real, Real.norm_eq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [selbergW,abs_mul,abs_of_nonneg (Real.log_nonneg h1)]
  exact (mul_le_of_le_one_left (Real.log_nonneg h1)
    (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q)) :
      |(μ q:ℝ)| ≤ 1)).trans (Real.log_le_log (by linarith) h2)

def shellTail (Q n : ℕ) := tailR Q n + approxW Q (bottomCoeff Q) n

lemma shellTail_exact (Q h n : ℕ) (hn : 2*h ≤ n) :
    haar raw h n - (signal Q h (topCoeff Q) n).re = haar (shellTail Q) h n := by
  rw [model_exact Q h n _ hn]
  have eq (m : ℕ) : approxW Q (topCoeff Q) m + approxW Q (bottomCoeff Q) m = lambdaR Q m := by
    rw [lambdaR, ← divisor_model]
    unfold approxW
    rw [← Complex.add_re, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [← add_mul]
    simp only [topCoeff, bottomCoeff]
    split <;> simp
  congr 1
  funext m
  dsimp [shellTail,tailR]
  linarith [eq m]

theorem selberg_wide_shell (N L : ℕ) (Q : ℕ → ℕ) (C : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (s : SelbergInput C)
    (ok : ∀ k < L, 1 ≤ Q k ∧ Q k ^ 2 ≤ N) :
    |tri N raw raw - adjustedSum N L Q (fun k => topCoeff (Q k))| ≤
      (24+21888*C+576*(Real.log 2)^2)*N*(Real.log N)^2 := by
  have t := spectral_shell N L Q (fun k => topCoeff (Q k)) C ((Real.log 2)^2)
    hn a hc (sq_nonneg _) s (by
      intro k hk
      obtain ⟨h1,h2⟩ := ok k hk
      refine ⟨h1,h2,?_⟩
      intro q hq
      by_cases hv : Q k ≤ 2*q
      · exact Or.inr ⟨hv,topCoeff_norm _ _ hq hv⟩
      · exact Or.inl (if_neg hv))
  apply t.trans; exact le_of_eq (by ring)

end
end TriangleSpectrum
#print axioms TriangleSpectrum.topCoeff_exact
#print axioms TriangleSpectrum.shellTail_exact
#print axioms TriangleSpectrum.selberg_wide_shell

