import BlueStripe
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def smallCost (N h T q r : ℕ) : ℝ :=
  if q*r ≤ T then h*Real.sqrt T*sqAmp N q else 0

lemma sc_nonneg (N h T q r : ℕ) : 0 ≤ smallCost N h T q r := by
  unfold smallCost sqAmp
  split <;> positivity

lemma cost_avg (N h T : ℕ) (ht : T^3 ≤ N^2) :
    (∑ q ∈ Icc 1 N, ∑ r ∈ Icc 1 N, smallCost N h T q r) ≤ h*(N:ℝ)*trueWeight N := by
  have hb : (T:ℝ) * Real.sqrt T ≤ N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),← pow_succ]
    exact_mod_cast ht
  unfold trueWeight
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq : 0 < q := (mem_Icc.mp hq).1
  let s := (Icc 1 N).filter (fun r => q*r ≤ T)
  have hcard : s.card ≤ T/q := by
    have a : s ⊆ Icc 1 (T/q) := by
      intro r hr
      obtain ⟨u,v⟩ := mem_filter.mp hr
      exact mem_Icc.mpr ⟨(mem_Icc.mp u).1,(Nat.le_div_iff_mul_le hq).mpr (by rwa [Nat.mul_comm])⟩
    simpa [Nat.card_Icc] using card_le_card a
  have b : (s.card:ℝ)*q ≤ T := by
    exact_mod_cast (Nat.le_div_iff_mul_le hq).mp hcard
  unfold smallCost
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change (s.card:ℝ) * _ ≤ _
  unfold sqAmp
  have c := (mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg _)).trans hb
  linarith [mul_le_mul_of_nonneg_right c (show 0 ≤ (h:ℝ)*q*‖trueCoeff N q‖^2 by positivity)]


def highDen (N X M h T : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, ∑ r ∈ (Icc 1 N).erase q,
    if q*r ≤ T then 0 else cv (clippedPacket N X q h) (clippedPacket N X r h) M

theorem low_cost (N X M h T : ℕ) (ht : T^3 ≤ N^2) :
    |offDen N X M h - highDen N X M h T| ≤ 2*h*(N:ℝ)*trueWeight N := by
  calc
    _ ≤ ∑ q ∈ Icc 1 N, ∑ r ∈ Icc 1 N, (smallCost N h T q r + smallCost N h T r q) := by
      unfold offDen highDen
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun q hq => ?_
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset q _)
        (fun _ _ _ => add_nonneg (sc_nonneg _ _ _ _ _) (sc_nonneg _ _ _ _ _)))
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hd,hr⟩ := mem_erase.mp hr
      unfold smallCost
      rw [Nat.mul_comm r q]
      split
      · rw [sub_zero,clipped_stripe,← mul_add]
        apply (stripe_bound _ _ _ _ _ _ _ (mem_Icc.mp hq).1 (mem_Icc.mp hr).1 hd.symm).trans
        unfold sqAmp
        gcongr
        exact_mod_cast (by assumption : q*r ≤ T)
      · simp
    _ ≤ _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f:=fun q r => smallCost N h T r q)]
      linarith [cost_avg N h T ht]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.low_cost
