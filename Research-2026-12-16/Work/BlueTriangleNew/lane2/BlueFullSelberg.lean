import BlueSelbergShell
open Finset TriangleSharp BlueCenteredPhysical
open scoped ArithmeticFunction.Moebius

namespace TriangleSpectrum
noncomputable section

lemma selbergW_abs (Q : ℕ) (d : ℕ) (hd : d ∈ Icc 1 Q) :
    |selbergW Q d| ≤ Real.log ((Q:ℝ)/d) := by
  obtain ⟨a,b⟩ := mem_Icc.mp hd
  have hl : 0 ≤ Real.log ((Q:ℝ)/d) := Real.log_nonneg
    ((one_le_div (by exact_mod_cast (show 0 < d by omega) : (0:ℝ) < d)).mpr (by exact_mod_cast b))
  rw [selbergW,abs_mul,abs_of_nonneg hl]
  exact mul_le_of_le_one_left hl (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d)))

lemma full_early (Q h : ℕ) :
    residueMass Q h (coeff Q (selbergW Q)) ≤ 2*hs Q^5*h := by
  have alt : (∑ q ∈ Icc 1 Q, 1/(q:ℝ)) = hs Q := by
    rw [show Icc 1 Q = (range Q).image Nat.succ by
        ext i; simp only [mem_Icc,mem_image,mem_range]
        constructor
        · intro hi; exact ⟨i-1, by omega, by omega⟩
        · rintro ⟨j,hj,rfl⟩; omega,
      sum_image (fun i _ j _ h => Nat.succ.inj h)]
    simp [hs]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (2*hs Q^4*h)*(1/(q:ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      have hp : 0 < q := (mem_Icc.mp hq).1
      have hqr : 0 < (q:ℝ) := by positivity
      have mono : hs (Q/q) ≤ hs Q := by
        unfold hs
        exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_le_self Q q))
          (fun _ _ _ => by positivity)
      have bound : ‖coeff Q (selbergW Q) q‖^2 * (q:ℝ)^2 ≤ hs Q^4 := by
        rw [← mul_pow, show 4 = 2*2 by rfl, pow_mul]
        exact pow_le_pow_left₀ (by positivity) ((coeff_row_log Q q _ hp (selbergW_abs Q)).trans
          (pow_le_pow_left₀ (hs_nonneg _) mono 2)) 2
      have hm : (↑(min (h%q) (q-h%q)):ℝ) ≤ h := by
        exact_mod_cast (min_le_left _ _).trans (Nat.mod_le h q)
      rw [← div_eq_mul_one_div, le_div_iff₀ hqr]
      linarith [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) h),
        mul_le_mul_of_nonneg_left hm (show 0 ≤ ‖coeff Q (selbergW Q) q‖^2*(q:ℝ)^2 by positivity)]
    _ = _ := by rw [← mul_sum,alt];ring

lemma full_late (Q h : ℕ) (hq : Q ≤ h) :
    residueMass Q h (coeff Q (selbergW Q)) ≤ 1536*(h:ℝ) := by
  calc
    _ ≤ 2*spectrum Q (coeff Q (selbergW Q)) := by
      unfold residueMass spectrum
      rw [mul_sum]
      refine sum_le_sum fun q hmem => ?_
      have hq' : (↑(min (h%q) (q-h%q)):ℝ) ≤ q := by
        exact_mod_cast (min_le_right _ _).trans (Nat.sub_le q (h%q))
      linarith [mul_le_mul_of_nonneg_left hq'
        (show 0 ≤ ‖coeff Q (selbergW Q) q‖^2*q by positivity)]
    _ ≤ _ := by linarith [spectrum_log_divisor Q _ (selbergW_abs Q),
      (Nat.cast_le.mpr hq : (Q:ℝ) ≤ h)]

/-- One common Selberg cutoff for all windows, down to h=1.
    No leftover low-denominator add-back. -/
theorem selberg_global (N L Q T : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (s : SelbergInput C)
    (hq : 1 ≤ Q) (hsq : Q^2 ≤ N) (ht : Q ≤ 2^T)
    (cost : (T:ℝ)*hs Q^5 ≤ (L:ℝ)+1) :
    |tri N raw raw - adjustedSum N L (fun _ => Q) (fun _ => coeff Q (selbergW Q))| ≤
      (24+21888*C+72*3076)*N*(Real.log N)^2 := by
  let d : ℕ → ℝ := fun k => 3072 + if k < T then 4*hs Q^5 else 0
  have hs0 : 0 ≤ hs Q := hs_nonneg _
  have budget : ∑ k ∈ range L, d k ≤ 3076*((L:ℝ)+1) := by
    unfold d
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
    have hcnt : ((range L).filter (fun k => k < T)).card ≤ T := by
      exact (card_le_card (show (range L).filter (fun k => k < T) ⊆ range T from
        fun k hk => mem_range.mpr (mem_filter.mp hk).2)).trans_eq (card_range T)
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt : (((range L).filter
      (fun k => k < T)).card:ℝ) ≤ T) (show 0 ≤ hs Q^5 by positivity)]
  have actual (k : ℕ) : 0 ≤ d k ∧
      ((N:ℝ)+(Q:ℝ)^2) * residueMass Q (2^k) (coeff Q (selbergW Q)) ≤ d k * N * (↑(2^k:ℕ):ℝ) := by
    have hN : (Q:ℝ)^2 ≤ N := by exact_mod_cast hsq
    have hX : (N:ℝ)+(Q:ℝ)^2 ≤ 2*N := by linarith
    unfold d
    split
    · refine ⟨by positivity,?_⟩
      apply (mul_le_mul hX (full_early Q (2^k)) (by unfold residueMass; positivity) (by positivity)).trans
      linarith [show (0:ℝ) ≤ N*(↑(2^k:ℕ):ℝ) by positivity]
    · rename_i hk
      refine ⟨by positivity,?_⟩
      have hh : Q ≤ 2^k := ht.trans (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk))
      apply (mul_le_mul hX (full_late Q (2^k) hh) (by unfold residueMass; positivity) (by positivity)).trans
      exact le_of_eq (by ring)
  apply (spectral_adaptive N L (fun _ => Q) (fun _ => coeff Q (selbergW Q)) C 3076
    hn a hc (by norm_num) s d budget (fun k _ => ⟨hq,actual k⟩)).trans
  exact le_of_eq (by ring)

lemma hs_dyadic (T : ℕ) : hs (2^T) ≤ (T:ℝ)+1 := by
  induction T with
  | zero => norm_num [hs]
  | succ k ih =>
    have hp : 0 < (2^k:ℕ) := by positivity
    have r : hs (2^(k+1)) ≤ hs (2^k) + 1 := by
      unfold hs
      rw [pow_succ,mul_two,sum_range_add]
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ∑ _i ∈ range (2^k:ℕ), 1/(↑(2^k:ℕ):ℝ) := by
          refine sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity) ?_
          rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α:=ℝ) i]
        _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp
    rw [Nat.cast_succ]; linarith

theorem selberg_dyadic (N L Q T : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (a : admissible N L) (hc : 0 ≤ C) (s : SelbergInput C)
    (hq : 1 ≤ Q) (hsq : Q^2 ≤ N) (ht : Q ≤ 2^T)
    (cost : T*(T+1)^5 ≤ L+1) :
    |tri N raw raw - adjustedSum N L (fun _ => Q) (fun _ => coeff Q (selbergW Q))| ≤
      (24+21888*C+72*3076)*N*(Real.log N)^2 := by
  apply selberg_global N L Q T C hn a hc s hq hsq ht
  have mono : hs Q ≤ hs (2^T) := by
    unfold hs
    exact sum_le_sum_of_subset_of_nonneg (range_mono ht) (fun _ _ _ => by positivity)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs_nonneg Q) (mono.trans (hs_dyadic T)) 5)
    (Nat.cast_nonneg (α:=ℝ) T)).trans
  exact_mod_cast cost

end
end TriangleSpectrum
#print axioms TriangleSpectrum.full_early
#print axioms TriangleSpectrum.full_late
#print axioms TriangleSpectrum.selberg_global
#print axioms TriangleSpectrum.selberg_dyadic

