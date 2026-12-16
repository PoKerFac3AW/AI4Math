import BlueBlend
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

def wholeGroup (N X M h p : ℕ) :=
  cv (packSum N X h (multset N p)) (packSum N X h (multset N p)) M

lemma whole_single (N X M h p : ℕ) (hp : p.Prime) (hpN : p ≤ N)
    (hs : N < p^2) (hh : 2*h ≤ p) (hx : 2*h ≤ X) (hm : M ≤ N) :
    |wholeGroup N X M h p| ≤ 8*h*(∑ n ∈ Icc 1 N, spike N p n ^ 2) + 12*N*h*limb N p := by
  let f := packSum N X h (multset N p)
  have pw : power2 f N ≤ 2*power2 (peak N X p h) N + 2*power2 (baseCut N X p h) N := by
    unfold power2 f
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [grouped_packets _ _ _ _ _ hp hs hx (Nat.le_of_lt_succ (mem_range.mp hi))]
    nlinarith [sq_nonneg (peak N X p h i - baseCut N X p h i)]
  have pe := pulse_power N X h p (spike N p) hh hx (fun n hn => by simp [spike,hn])
  change power2 (peak N X p h) N ≤ _ at pe
  have cvb : |cv f f M| ≤ power2 f N := by
    linarith [cv_young f f M 1 (by norm_num),power_mono f hm]
  change |cv f f M| ≤ _
  linarith [base_energy N X h p hp hs hpN, show 0 ≤ 4*(N:ℝ)*h*limb N p by unfold limb;positivity]

theorem group_square_cost (N X M h G : ℕ) (hn : 3 ≤ N) (hg : N < G^2)
    (hh : 2*h ≤ G) (hx : 2*h ≤ X) (hm : M ≤ N) :
    |∑ p ∈ bigP N G, wholeGroup N X M h p| ≤ bulkK*N*h*Real.log N := by
  have u : (∑ p ∈ bigP N G, ∑ n ∈ Icc 1 N, spike N p n ^ 2) ≤ 32*N*Real.log N := by
    apply le_trans _ (shared_energy N (by omega))
    have sub : bigP N G ⊆ (Icc 1 N).filter (fun p => p.Prime ∧ N<p^2) := by
      intro p hp
      obtain ⟨a,b,c⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨a,b,hg.trans_le (Nat.pow_le_pow_left c 2)⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
    exact sum_le_sum fun p hp => (shared_reindex N p (mem_filter.mp hp).2.1.pos).symm.le
  have v : (∑ p ∈ bigP N G, limb N p) ≤ 49*radCap^2*(1+Real.log N) :=
    (mult_le N G hg _ (by intros;positivity)).trans (true_weight_bound N (by omega))
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ bigP N G, (8*h*(∑ n ∈ Icc 1 N, spike N p n ^ 2) + 12*N*h*limb N p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨a,b,c⟩ := mem_filter.mp hp
      exact whole_single _ _ _ _ _ b (mem_Icc.mp a).2 (hg.trans_le (Nat.pow_le_pow_left c 2))
        (hh.trans c) hx hm
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      apply (add_le_add (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 8*(h:ℝ)))
        (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 12*(N:ℝ)*h))).trans
      unfold bulkK
      have l : 1+Real.log N ≤ 3*Real.log N := by linarith [log_lower N (by omega)]
      linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ 12*(N:ℝ)*h*(49*radCap^2) by positivity)]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.group_square_cost
