import TriangleFixed
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

theorem prime_window (M h i : ℕ) (hi : i ≤ M) (hh : h ≤ i) :
    win (core 0) M h i = (∑ a ∈ Ioc (i-h) i, primeW 0 a) - h := by
  have e : (Icc 1 M).filter (fun a => a ≤ i ∧ i < a+h) = Ioc (i-h) i := by
    ext; simp; omega
  rw [win,← sum_filter,e]
  simp [primeW,sum_add_distrib,Nat.card_Ioc,show i-(i-h)=h by omega]

theorem fixed_mid : ∃ D : ℝ, 0 ≤ D ∧ ∀ (N T X L : ℕ) (u C : ℝ),
    2 ≤ N → N+2^L ≤ T → 2^L ≤ X → X ≤ T → 0 < X → 1 ≤ u → 0 ≤ C → u^2*X ≤ T →
    windowBound X (C*u^2) → windowBound T (C*u^2) →
    (∀ m ≤ T, (∑ i ∈ range (m+1), (Chebyshev.psi i - (i:ℝ))^2) ≤ C*T^2) →
    |tri N raw raw - fixedSum N X L| ≤
      5*T*Real.log T + (5*C+6*D)*(L+1:ℝ)*T*u / 2 + C*T^2/(2:ℝ)^L := by
  obtain ⟨D,hd,h⟩ := fixed_bands
  refine ⟨D,hd,?_⟩
  intro N T X L u C hn ht hl hx hx0 hu hc scale small full cramer
  have hi (k : ℕ) (hk : k < L) : N+2*2^k ≤ T := by
    rw [← pow_succ']
    exact le_trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) hk) N) ht
  have b := h N T X L u C hx hi hu hc scale small full

  have m := mean_sum N 1 (by omega)
  have w : mean N 1 = tri N raw raw + line raw (N+1)/2 := by
    unfold mean
    rw [m,step]; simp; ring
  rw [cascade N 1 L] at w
  simp only [mul_one] at w
  have pow : 0 < (2:ℕ)^L := by positivity
  have d := diag_line (N+1) T (by omega) (by omega)
  have a (m : ℕ) (hm : m ≤ T) : |accum m| ≤ C*T^2 := by
    have z := tail_eq raw (le_refl m)
    rw [smooth_eq,Nat.sub_self,accum_zero,sub_zero] at z
    rw [← z]
    apply (energy_le _ _ _).trans
    rw [coarse_psi]
    exact cramer m hm
  have e : |mean N (2^L)| ≤ C*T^2/(2:ℝ)^L := by
    unfold mean
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2*↑(2^L:ℕ))]
    push_cast
    field_simp
    linarith [abs_sub (accum (N+2^L)) (accum (N-2^L)),a _ ht,a (N-2^L) (by omega)]
  have r : |(∑ k ∈ range L, band N (2^k)) - fixedSum N X L| ≤
      (5*C+6*D)*(L+1:ℝ)*T*u / 2 := by
    unfold fixedSum
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    linarith
  have eq : tri N raw raw - fixedSum N X L =
      -line raw (N+1)/2 + ((∑ k ∈ range L, band N (2^k)) - fixedSum N X L) + mean N (2^L) := by
    linarith
  rw [eq]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ r)) e
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith
end
end TriangleSharp
#print axioms TriangleSharp.fixed_bands
#print axioms TriangleSharp.fixed_mid




#print axioms TriangleSharp.prime_window
#check TriangleSharp.fixed_mid
