import TriangleWholeWindows
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

lemma core_eq : core 0 = mix raw (tailLoss 0) (-1) := by
  funext i
  by_cases hi : 0 < i
  · simp [mix,tailLoss,hi,loss]
  · rw [show i=0 by omega]; simp [mix,tailLoss,raw,core]

lemma raw_budget (M L : ℕ) (B : ℝ) (hb : 0 ≤ B) (w : windowBound M B) :
    budget M L raw ≤ (L+1:ℝ)*(B*M) := by
  unfold budget
  calc
    _ ≤ ∑ _k ∈ range (L+1), B*M := by
      refine sum_le_sum fun k hk => ?_
      rw [div_le_iff₀ (by positivity)]
      apply (w _).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast min_le_left _ _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

def fixedSum (N X L : ℕ) := ∑ k ∈ range L, insideBand (core 0) N (2^k) X

theorem fixed_bands : ∃ D : ℝ, 0 ≤ D ∧ ∀ (N T X L : ℕ) (u C : ℝ),
    X ≤ T → (∀ k < L, N+2*2^k ≤ T) → 1 ≤ u → 0 ≤ C → u^2*X ≤ T →
    windowBound X (C*u^2) → windowBound T (C*u^2) →
    2 * (∑ k ∈ range L, |band N (2^k) - insideBand (core 0) N (2^k) X|) ≤
      (5*C+6*D)*(L+1:ℝ)*T*u := by
  obtain ⟨D,hd,t⟩ := tail_bound
  refine ⟨D,hd,?_⟩
  intro N T X L u C hx hi hu hc scale small full
  have hp : 0 < u := by linarith
  have b (M : ℕ) (w : windowBound M (C*u^2)) :
      budget M L (core 0) ≤ 2*((L+1:ℝ)*(C*u^2*M)) + 2*((L+1:ℝ)*D*M) := by
    rw [core_eq]
    have a : 0 ≤ budget M L (mix raw (tailLoss 0) 1) := by unfold budget energy; positivity
    have e := parallelogram M L raw (tailLoss 0) 1
    rw [one_pow,mul_one] at e
    linarith [raw_budget M L _ (by positivity) w,t M L 0]
  have p := band_cost N T L raw (tailLoss 0) u hu hi
  rw [← core_eq] at p
  have q := whole_cost (core 0) N T L X u hp.le hi
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,mul_comm u 2]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=range L) (fun k _ => abs_sub_le (bandsFor raw N (2^k)) (bandsFor (core 0) N (2^k)) (insideBand (core 0) N (2^k) X)))
    (by positivity : 0 ≤ 2*u))
  rw [sum_add_distrib,mul_add]
  apply (add_le_add p q).trans
  have a := mul_le_mul_of_nonneg_left (t T L 0) (sq_nonneg u)
  have c := mul_le_mul_of_nonneg_left (b X small) (sq_nonneg u)
  have d := mul_le_mul_of_nonneg_left scale (show 0 ≤ ((L:ℝ)+1)*C*u^2 by positivity)
  have e := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx : (X:ℝ) ≤ T) (show 0 ≤ ((L:ℝ)+1)*D*u^2 by positivity)
  have f := mul_le_mul_of_nonneg_left (one_le_pow₀ hu (n:=2)) (show 0 ≤ ((L:ℝ)+1)*D*T by positivity)
  linarith [b T full,raw_budget T L _ (by positivity) full]

theorem fixed_interior : ∃ D : ℝ, 0 ≤ D ∧ ∀ (N T X L : ℕ) (u C : ℝ),
    2 ≤ N → N+2^L ≤ T → N ≤ 2^L → X ≤ T → 0 < X → 1 ≤ u → 0 ≤ C → u^2*X ≤ T →
    windowBound X (C*u^2) → windowBound T (C*u^2) →
    |tri N raw raw - fixedSum N X L| ≤
      5*T*Real.log T + (5*C+6*D)*(L+1:ℝ)*T*u / 2 + C*u^2*T := by
  obtain ⟨D,hd,h⟩ := fixed_bands
  refine ⟨D,hd,?_⟩
  intro N T X L u C hn ht hl hx hx0 hu hc scale small full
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
  have d := diag_line (N+1) T (by omega) (by omega)
  have e : |mean N (2^L)| ≤ C*u^2*T := by
    apply (coarse N _ hl).trans
    rw [div_le_iff₀ (by positivity)]
    apply (energy_mono _ _ _ _ ht).trans
    apply (full _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show min (N+2^L) T ≤ 2*2^L by omega)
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
#print axioms TriangleSharp.fixed_interior


