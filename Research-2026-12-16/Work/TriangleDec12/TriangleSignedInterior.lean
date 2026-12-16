import TriangleBandRemoval
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

theorem prime_bands : ∃ D : ℝ, 0 ≤ D ∧ ∀ (N T X L : ℕ) (u C : ℝ),
    X ≤ T → 0 < X → (∀ k < L, N+2*2^k ≤ T) → 1 ≤ u → 0 ≤ C → u^2*X ≤ T →
    windowBound X (C*u^2) → windowBound T (C*u^2) →
    ∃ R ∈ Ioc (X/2) X, 2 * (∑ k ∈ range L, |band N (2^k) - bandsFor (primeInterior R) N (2^k)|) ≤
      (13*C+4*D)*(L+1:ℝ)*T*u := by
  obtain ⟨D,hd,t⟩ := tail_bound
  refine ⟨D,hd,?_⟩
  intro N T X L u C hx hx0 hn hu hc scale small full
  obtain ⟨R,hr,b⟩ := choose_cut T X L hx hx0 (C*u^2*X) (by positivity) small
  refine ⟨R,hr,?_⟩
  have a : budget T L raw ≤ (L+1:ℝ)*(C*u^2*T) := by
    unfold budget
    calc
      _ ≤ ∑ _k ∈ range (L+1), C*u^2*T := by
        refine sum_le_sum fun k hk => ?_
        rw [div_le_iff₀ (by positivity)]
        apply (full _).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast min_le_left _ _
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring
  let g := fun i => clip R i + tailLoss R i
  have eq : primeInterior R = mix raw g (-1) := by
    funext i; unfold primeInterior mix g clip tailLoss loss; split_ifs <;> first | ring1 | omega
  have c : budget T L g ≤ 2*(3*(L+1:ℝ)*(C*u^2*X)) + 2*((L+1:ℝ)*D*T) :=
    (budget_add T L _ _).trans (add_le_add (mul_le_mul_of_nonneg_left b (by norm_num))
      (mul_le_mul_of_nonneg_left (t T L R) (by norm_num)))
  rw [eq]
  apply le_of_mul_le_mul_left _ (show 0 < u by linarith)
  rw [← mul_assoc, mul_comm u 2]
  apply (band_cost N T L raw g u hu hn).trans
  apply (add_le_add a (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 2*u^2))).trans
  have := mul_le_mul_of_nonneg_right scale (show 0 ≤ 12*((L:ℝ)+1)*C*u^2 by positivity)
  linarith


def signedInterior (N R L : ℕ) := ∑ k ∈ range L, bandsFor (primeInterior R) N (2^k)

theorem signed_interior : ∃ D : ℝ, 0 ≤ D ∧ ∀ (N T X L : ℕ) (u C : ℝ),
    2 ≤ N → N+2^L ≤ T → N ≤ 2^L → X ≤ T → 0 < X → 1 ≤ u → 0 ≤ C → u^2*X ≤ T →
    windowBound X (C*u^2) → windowBound T (C*u^2) →
    ∃ R ∈ Ioc (X/2) X, |tri N raw raw - signedInterior N R L| ≤
      5*T*Real.log T + (13*C+4*D)*(L+1:ℝ)*T*u / 2 + C*u^2*T := by
  obtain ⟨D,hd,h⟩ := prime_bands
  refine ⟨D,hd,?_⟩
  intro N T X L u C hn ht hl hx hx0 hu hc scale small full
  have hi (k : ℕ) (hk : k < L) : N+2*2^k ≤ T := by
    rw [← pow_succ']
    exact le_trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) hk) N) ht
  obtain ⟨R,hr,b⟩ := h N T X L u C hx hx0 hi hu hc scale small full
  refine ⟨R,hr,?_⟩
  have m := mean_sum N 1 (by omega)
  have w : mean N 1 = tri N raw raw + line raw (N+1)/2 := by
    unfold mean
    rw [m,step]; simp; ring
  rw [cascade N 1 L] at w
  simp only [mul_one] at w
  have d := diag_line (N+1) T (by omega) (by omega)
  have e : |mean N (2^L)| ≤ C*u^2*T := by
    apply (coarse N _ hl).trans
    rw [div_le_iff₀ (by positivity)]
    apply (energy_mono _ _ _ _ ht).trans
    apply (full _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show min (N+2^L) T ≤ 2*2^L by omega)
  have r : |(∑ k ∈ range L, band N (2^k)) - signedInterior N R L| ≤
      (13*C+4*D)*(L+1:ℝ)*T*u / 2 := by
    unfold signedInterior
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    linarith
  have eq : tri N raw raw - signedInterior N R L =
      -line raw (N+1)/2 + ((∑ k ∈ range L, band N (2^k)) - signedInterior N R L) + mean N (2^L) := by
    linarith
  rw [eq]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ r)) e
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith
end
end TriangleSharp
#print axioms TriangleSharp.prime_bands
#print axioms TriangleSharp.signed_interior
