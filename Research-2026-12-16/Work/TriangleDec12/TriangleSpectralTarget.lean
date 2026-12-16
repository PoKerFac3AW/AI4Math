import TriangleSpectralCut
import TriangleCutBudget
open Finset TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def allowed (N h Q : ℕ) (b : ℕ → ℂ) (D : ℝ) :=
  1 ≤ Q ∧ Q ≤ h ∧ Q^3 ≤ N*h ∧ spectrum Q b ≤ D*Q

lemma model_power (N X h Q : ℕ) (b : ℕ → ℂ) (D : ℝ) (hd : 0 ≤ D) (ok : allowed N h Q b D) :
    power2 (cut X Q h b) N ≤ 8*D*N*h := by
  obtain ⟨hq,hh,hs,hspec⟩ := ok
  apply (large_cut N X Q h b hq).trans
  have r : ((N:ℝ)+Q^2)*Q ≤ 2*N*h := by
    have e : (Q:ℝ)^3 ≤ N*h := by exact_mod_cast hs
    have t : (Q:ℝ) ≤ h := by exact_mod_cast hh
    linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) N)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hspec (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : (0:ℝ) ≤ N+(Q:ℝ)^2)).trans
  linarith [mul_le_mul_of_nonneg_left r hd]

def adjustedSum (N L : ℕ) (Q : ℕ → ℕ) (b : ℕ → ℕ → ℂ) :=
  ∑ k ∈ range L, adjBand N (cutoffH L) (2^k) (cut (cutoffH L) (Q k) (2^k) (b k))

theorem spectral_target (N L : ℕ) (Q : ℕ → ℕ) (b : ℕ → ℕ → ℂ) (C D : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (hd : 0 ≤ D) (s : SelbergInput C)
    (ok : ∀ k < L, allowed N (2^k) (Q k) (b k) D) :
    |tri N raw raw - adjustedSum N L Q b| ≤ (24+21888*C+288*(2*D))*N*(Real.log N)^2 := by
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
  apply le_trans _ (haar_log_cost N L (by omega) a C (2*D) hc (by positivity))
  apply (abs_sub_le _ (∑ k ∈ range L, hband raw N (2^k)) _).trans
  refine add_le_add (by simpa only [mul_assoc] using cubic_target N L hn _ cr) ?_
  unfold adjustedSum
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k ∈ range L, (24*(32*C)+4*(8*D))*u*N := by
      refine sum_le_sum fun k hk => ?_
      exact adj_cost N (cutoffH L) (2^k) _ u (32*C) (8*D) h1 (by positivity) (by positivity) a.1
        (J_window N N (by omega) le_rfl C hc j) (J_window N _ (by omega) hx C hc j)
        (model_power N _ _ _ _ D hd (ok k (mem_range.mp hk)))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have z : 0 ≤ (24*(32*C)+4*(8*D))*u*N := by positivity
      unfold u at *
      linarith
end
end TriangleSpectrum
#print axioms TriangleSpectrum.spectral_target
