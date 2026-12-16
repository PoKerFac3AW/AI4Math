import BlueLorentzStrip
open Finset BlueRHMicro BlueDyadicCubic BlueExplicitMatrix
open MGWLS AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools
namespace BlueShellTail
noncomputable section
set_option maxHeartbeats 1300000

theorem cards (hRH : RHyp) (Z : ZetaZeroEnumeration) (s : ℕ → Finset ℕ)
    (hs : ∀ t : ℕ, ∀ i ∈ s t, (2:ℝ)^t ≤ (Z.zero i).im ∧ (Z.zero i).im ≤ 2*(2:ℝ)^t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, (((s t).card:ℝ)/(2:ℝ)^t)^2 ≤ C*(2:ℝ)^t := by
  obtain ⟨K,hK,hp⟩ := wide_pairs hRH
  let B := ∑ t ∈ range 17, ((s t).card:ℝ)^2
  have hb : 0 ≤ B := sum_nonneg fun _ _ => by positivity
  refine ⟨8*K+B, by positivity, ?_⟩
  intro t
  let T := (2:ℝ)^t
  have ht : 1 ≤ T := one_le_pow₀ (by norm_num)
  have ht0 : 0 < T := by linarith
  rw [div_pow,div_le_iff₀ (by positivity : 0 < T^2)]
  by_cases hu : Real.exp 8 ≤ T
  · have he : num (s t) (fun i => (Z.zero i).im) 0 T = ((s t).card:ℝ)^2 := by
      have he' (i : ℕ) (hi : i ∈ s t) :
          (s t).filter (fun k => |(Z.zero i).im-(Z.zero k).im-0| ≤ T) = s t := by
        apply filter_true_of_mem
        intro k hk
        obtain ⟨h1,h2⟩ := hs t i hi
        obtain ⟨h3,h4⟩ := hs t k hk
        unfold T;exact abs_le.mpr ⟨by linarith,by linarith⟩
      unfold num
      rw [sum_congr rfl (g := fun _ => ((s t).card:ℝ)) (fun i hi => by rw [he' i hi]),
        sum_const,nsmul_eq_mul,sq]
    rw [← he]
    have hl := (Real.le_log_iff_exp_le ht0).2 hu
    have h0 : 0 < Real.log T := by linarith
    have h1 : 1+T*Real.log T ≤ 2*T*Real.log T := by nlinarith
    have h2 : Real.log T ≤ 2*Real.sqrt T := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht0)
      rw [Real.log_sqrt ht0.le] at h
      linarith
    have h3 := pow_le_pow_left₀ h0.le h2 2
    rw [mul_pow,Real.sq_sqrt ht0.le] at h3
    refine (hp T hu Z (s t) (hs t) 0 T ht0.le).trans
      ((mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ K*T*Real.log T)).trans ?_)
    change 2*T*Real.log T*(K*T*Real.log T) ≤ (8*K+B)*T*T^2
    linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2*K*T^2),
      show 0 ≤ B*T^3 by positivity]
  have hm : t ∈ range 17 := by
    have hv := (Real.log_lt_iff_lt_exp ht0).2 (not_le.mp hu)
    unfold T at hv
    rw [Real.log_pow] at hv
    have hr : (t:ℝ) < 17 := by nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α := ℝ) t]
    exact mem_range.mpr (by exact_mod_cast hr)
  have hsmall : ((s t).card:ℝ)^2 ≤ B :=
    single_le_sum (f := fun u => ((s u).card:ℝ)^2) (fun _ _ => by positivity) hm
  exact hsmall.trans ((show B ≤ 8*K+B by linarith).trans
    ((le_mul_of_one_le_right (by positivity) ht).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))))

#print axioms cards
end
end BlueShellTail
