import BlueExactPower
import TriangleSpectralTarget
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def residueMass (Q h : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ‖b q‖^2 * (2 * (q:ℝ) * (min (h%q) (q-h%q) : ℕ))

lemma amp_sharp (Q h : ℕ) (b : ℕ → ℂ) :
    (∑ p ∈ fareyPairs Q, ‖amp b h p‖^2) ≤ residueMass Q h b := by
  unfold fareyPairs residueMass
  rw [sum_biUnion]
  · refine sum_le_sum fun q hq => ?_
    rw [sum_image (by intro i _ j _ he; exact (Prod.mk.inj he).2)]
    simp only [amp,fareyFraction,norm_mul,mul_pow,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
      (exact_response_power q h (mem_Icc.mp hq).1).le
  · intro q _ r _ hqr
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,e⟩ := mem_image.mp hy
    exact hqr (Prod.mk.inj e).1.symm

set_option maxHeartbeats 800000 in
theorem large_cut_sharp (N X Q h : ℕ) (b : ℕ → ℂ) (hq : 1 ≤ Q) :
    power2 (cut X Q h b) N ≤ ((N:ℝ)+Q^2)* (residueMass Q h b) := by
  let c := fun p : ℕ × ℕ => fun n : ℕ => e (fareyFraction p*n)
  have s (a : ℕ → ℂ) := analytic_large_sieve_add_inv (fareyPairs Q) fareyFraction
    (wellSpacedModOne_fareyPairs hq) a 0 N
  simp only [inv_inv,Nat.zero_add] at s
  simp only [trigPoly,Nat.zero_add] at s
  have z := (duality_iff (Ioc 0 N) (fareyPairs Q) c
    (show 0 ≤ (N:ℝ)+(Q:ℝ)^2 by positivity)).mp s (amp b h)
  apply le_trans _ (z.trans (mul_le_mul_of_nonneg_left (amp_sharp Q h b) (by positivity)))
  unfold power2
  rw [show range (N+1) = insert 0 (Ioc 0 N) by ext; simp,sum_insert (by simp)]
  simp only [show cut X Q h b 0 = 0 by simp [cut],zero_pow (by decide : 2 ≠ 0),zero_add]
  refine sum_le_sum fun i hi => ?_
  change cut X Q h b i ^2 ≤ ‖signal Q h b i‖^2
  unfold cut; split
  · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  · simp


theorem spectral_adaptive (N L : ℕ) (Q : ℕ → ℕ) (b : ℕ → ℕ → ℂ) (C D : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (hd : 0 ≤ D) (s : SelbergInput C)
    (d : ℕ → ℝ) (budget : ∑ k ∈ range L, d k ≤ D*((L:ℝ)+1))
    (ok : ∀ k < L, 1 ≤ Q k ∧ 0 ≤ d k ∧
      ((N:ℝ)+(Q k:ℝ)^2) * residueMass (Q k) (2^k) (b k) ≤ d k * N * (↑(2^k:ℕ):ℝ)) :
    |tri N raw raw - adjustedSum N L Q b| ≤ (24+21888*C+288*(D/4))*N*(Real.log N)^2 := by
  let u := 1+Real.log N
  have h1 : 1 ≤ u := by unfold u; linarith [log_lower N (by omega)]
  have hp : 0 < u := by linarith
  have hx : cutoffH L ≤ N := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ h1 (n:=2)) (Nat.cast_nonneg (α:=ℝ) (cutoffH L))
    rw [one_mul] at this
    exact_mod_cast this.trans a.1
  have j := from_integral C s
  have cr (m : ℕ) (hm : m ≤ N) : (∑ i ∈ range (m+1), (Chebyshev.psi i - (i:ℝ))^2) ≤ 32*C*N^2 := by
    apply (from_J C hc j (m+1)).trans
    have r : ((m+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show m+1 ≤ 2*N by omega)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r 2) hc]
  apply le_trans _ (haar_log_cost N L (by omega) a C (D/4) hc (by positivity))
  apply (abs_sub_le _ (∑ k ∈ range L, hband raw N (2^k)) _).trans
  refine add_le_add (by simpa only [mul_assoc] using cubic_target N L hn _ cr) ?_
  unfold adjustedSum
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ range L, (24*(32*C)+4*d k)*u*N := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hq,_hdk,hm⟩ := ok k (mem_range.mp hk)
      exact adj_cost N (cutoffH L) (2^k) _ u (32*C) (d k) h1 (by positivity) (by positivity) a.1
        (J_window N N (by omega) le_rfl C hc j) (J_window N _ (by omega) hx C hc j)
        ((large_cut_sharp N _ _ _ _ hq).trans hm)
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      have ub := mul_le_mul_of_nonneg_right budget (show 0 ≤ u*N by positivity)
      have z : 0 ≤ 24*(32*C)*u*N := by positivity
      unfold u at *
      linarith

/-- A dyadic denominator shell has bounded power *for every h*, including h=1. -/
theorem shell_mass (Q h : ℕ) (b : ℕ → ℂ) (D : ℝ) (hd : 0 ≤ D) (hq : 1 ≤ Q)
    (supp : ∀ q ∈ Icc 1 Q, b q = 0 ∨ (Q ≤ 2*q ∧ ‖b q‖^2 * (q:ℝ)^2 ≤ D)) :
    residueMass Q h b ≤ 4*D*h := by
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  apply le_of_mul_le_mul_left _ hQ
  unfold residueMass
  rw [mul_sum]
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, 4*D*h := by
      refine sum_le_sum fun q hmem => ?_
      rcases supp q hmem with hz | ⟨hhalf,hcoef⟩
      · simp only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]
        positivity
      have hh : (Q:ℝ) ≤ 2*q := by exact_mod_cast hhalf
      have hmin : (↑(min (h%q) (q-h%q)):ℝ) ≤ h := by
        exact_mod_cast (min_le_left _ _).trans (Nat.mod_le h q)
      apply (mul_le_mul_of_nonneg_right hh (by positivity :
        0 ≤ ‖b q‖^2 * (2 * (q:ℝ) * (min (h%q) (q-h%q) : ℕ)))).trans
      linarith [mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α:=ℝ) h),
        mul_le_mul_of_nonneg_left hmin (show 0 ≤ ‖b q‖^2*(q:ℝ)^2 by positivity)]
    _ = _ := by simp [Nat.card_Icc]

theorem spectral_shell (N L : ℕ) (Q : ℕ → ℕ) (b : ℕ → ℕ → ℂ) (C D : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (hd : 0 ≤ D) (s : SelbergInput C)
    (ok : ∀ k < L, 1 ≤ Q k ∧ Q k ^ 2 ≤ N ∧
      ∀ q ∈ Icc 1 (Q k), b k q = 0 ∨ (Q k ≤ 2*q ∧ ‖b k q‖^2 * (q:ℝ)^2 ≤ D)) :
    |tri N raw raw - adjustedSum N L Q b| ≤ (24+21888*C+288*(8*D/4))*N*(Real.log N)^2 := by
  apply spectral_adaptive N L Q b C (8*D) hn a hc (by positivity) s (fun _ => 8*D)
  · rw [sum_const,card_range,nsmul_eq_mul]; linarith
  · intro k hk
    obtain ⟨hq,hs,supp⟩ := ok k hk
    refine ⟨hq,by positivity,?_⟩
    have hh : (Q k:ℝ)^2 ≤ N := by exact_mod_cast hs
    apply (mul_le_mul_of_nonneg_left (shell_mass _ (2^k) _ D hd hq supp)
      (show 0 ≤ (N:ℝ)+(Q k:ℝ)^2 by positivity)).trans
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ D*(↑(2^k:ℕ):ℝ) by positivity)]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.spectral_adaptive
#print axioms TriangleSpectrum.spectral_shell

