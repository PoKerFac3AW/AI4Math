import BlueMidSquare
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def survivor (N X M h P Q T : ℕ) : ℝ :=
  ∑ q ∈ Ioc P N, ∑ r ∈ Ioc P N,
    if q ≠ r ∧ Q < max q r ∧ T < q*r then packCv N X M h q r else 0

def upperDiag (N X M h P Q : ℕ) : ℝ :=
  ∑ q ∈ Ioc P N, if Q < q then packCv N X M h q q else 0

lemma upper_diag_cost (N X M h P Q : ℕ) (hm : M ≤ N) :
    |upperDiag N X M h P Q| ≤ 4*N*h*trueWeight N := by
  unfold upperDiag trueWeight
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have sub : Ioc P N ⊆ Icc 1 N := fun q hq =>
    mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1),(mem_Ioc.mp hq).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
  refine sum_le_sum fun q hq => ?_
  split
  · unfold packCv
    apply le_trans _ ((power_mono _ hm).trans (packet_energy N X q h (sub hq)))
    linarith [cv_young (clippedPacket N X q h) (clippedPacket N X q h) M 1 (by norm_num)]
  · rw [abs_zero]; positivity

lemma thin_cost (N X M h P Q T : ℕ) (hq : Q ≤ N) (ht : T^3 ≤ N^2) :
    |(∑ q ∈ Ioc P N, ∑ r ∈ Ioc P N, packCv N X M h q r) -
     (∑ q ∈ Ioc P Q, ∑ r ∈ Ioc P Q, packCv N X M h q r) -
      upperDiag N X M h P Q - survivor N X M h P Q T| ≤ 2*h*N*trueWeight N := by
  have sub : Ioc P N ⊆ Icc 1 N := by
    intro q hq
    simp only [mem_Ioc,mem_Icc] at *;omega
  have e : Ioc P Q = (Ioc P N).filter (· ≤ Q) := by ext x;simp;omega
  have b : upperDiag N X M h P Q =
      ∑ q ∈ Ioc P N, ∑ r ∈ Ioc P N,
        if r = q then (if Q < q then packCv N X M h q q else 0) else 0 := by
    unfold upperDiag
    refine sum_congr rfl fun q hq => ?_
    simp [hq]
  rw [b,e]
  simp_rw [sum_filter]
  unfold survivor
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ Icc 1 N, ∑ r ∈ Icc 1 N, (smallCost N h T q r + smallCost N h T r q) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => sum_nonneg fun _ _ => add_nonneg (sc_nonneg _ _ _ _ _) (sc_nonneg _ _ _ _ _)))
      refine sum_le_sum fun q hq' => ?_
      have eq (p : Prop) [Decidable p] (f : ℕ → ℝ) :
          (if p then ∑ r ∈ Ioc P N, f r else 0) = ∑ r ∈ Ioc P N, if p then f r else 0 := by
        by_cases u : p <;> simp [u]
      rw [eq,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => add_nonneg (sc_nonneg _ _ _ _ _) (sc_nonneg _ _ _ _ _)))
      refine sum_le_sum fun r hr => ?_
      have c := add_nonneg (sc_nonneg N h T q r) (sc_nonneg N h T r q)
      by_cases hd : q ≠ r ∧ Q < max q r ∧ q*r ≤ T
      · have u : ¬ (q ≤ Q ∧ r ≤ Q) := by omega
        rw [← ite_and,if_neg u,if_neg (Ne.symm hd.1),if_neg (by omega :
          ¬ (q ≠ r ∧ Q < max q r ∧ T < q*r)),sub_zero,sub_zero,sub_zero]
        unfold smallCost packCv
        rw [Nat.mul_comm r q,if_pos hd.2.2,if_pos hd.2.2,clipped_stripe,← mul_add]
        apply (stripe_bound _ _ _ _ _ _ _ (mem_Icc.mp (sub hq')).1 (mem_Icc.mp (sub hr)).1 hd.1).trans
        unfold sqAmp
        gcongr
        exact_mod_cast hd.2.2
      · apply le_trans _ c
        by_cases he : q = r
        · subst r; by_cases hh : q ≤ Q <;> simp [hh, show Q < q ↔ ¬q ≤ Q by omega]
        · rw [← ite_and,if_neg (Ne.symm he)]
          by_cases u : q ≤ Q ∧ r ≤ Q
          · rw [if_pos u,if_neg (by omega : ¬ (q ≠ r ∧ Q < max q r ∧ T < q*r))];simp
          · rw [if_neg u,if_pos (by omega : q ≠ r ∧ Q < max q r ∧ T < q*r)];simp
    _ ≤ _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f:=fun q r => smallCost N h T r q)]
      linarith [cost_avg N h T ht]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.thin_cost
