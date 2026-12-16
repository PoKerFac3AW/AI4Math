import BlueGroup
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

def pruned (N X M h P Q T G : ℕ) : ℝ :=
  ∑ q ∈ Ioc P N, ∑ r ∈ Ioc P N,
    if (∃ p ∈ bigP N G, p ∣ q ∧ p ∣ r) then 0 else
      if q ≠ r ∧ Q < max q r ∧ T < q*r then packCv N X M h q r else 0

def affected (N X M h p q r : ℕ) : ℝ :=
  if p ∣ q ∧ p ∣ r then |packCv N X M h q r| else 0

lemma affected_nonneg (N X M h p q r : ℕ) : 0 ≤ affected N X M h p q r := by
  unfold affected;split <;> positivity

lemma mass_affected (N X M h p : ℕ) (hp : 0 < p) :
    (∑ q ∈ Icc 1 N, ∑ r ∈ Icc 1 N, affected N X M h p q r) = groupMass N X M h p := by
  let f (q : ℕ) := ∑ r ∈ (Icc 1 N).filter (fun r => p ∣ r), |packCv N X M h q r|
  calc
    _ = ∑ q ∈ (Icc 1 N).filter (fun q => p ∣ q), f q := by
      rw [sum_filter]
      refine sum_congr rfl fun q hq => ?_
      unfold f affected
      rw [sum_filter]
      by_cases t : p ∣ q <;> simp [t]
    _ = _ := by
      rw [← mult_index N p hp f]
      refine sum_congr rfl fun u hu => ?_
      exact (mult_index N p hp (fun r => |packCv N X M h (p*u) r|)).symm

theorem prune_cost (N X M h P Q T G : ℕ) (hg : N < G^2) (hs : N^2*h ≤ G^3)
    (hh : 0 < h) (hm : 1 ≤ M) (hmn : M ≤ N) (hx : 2*h ≤ X) :
    |survivor N X M h P Q T - pruned N X M h P Q T G| ≤
      3920*Real.exp 6*N*h*(1+Real.log N) := by
  apply le_trans _ (orbit_mass N X M h G hg hs hh hm hmn hx)
  have sub : Ioc P N ⊆ Icc 1 N := by
    intro i hi; obtain ⟨u,v⟩ := mem_Ioc.mp hi;exact mem_Icc.mpr ⟨by omega,v⟩
  calc
    _ ≤ ∑ q ∈ Icc 1 N, ∑ r ∈ Icc 1 N, ∑ p ∈ bigP N G, affected N X M h p q r := by
      unfold survivor pruned
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => affected_nonneg _ _ _ _ _ _ _))
      refine sum_le_sum fun q hq => ?_
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => sum_nonneg fun _ _ => affected_nonneg _ _ _ _ _ _ _))
      refine sum_le_sum fun r hr => ?_
      by_cases t : ∃ p ∈ bigP N G, p ∣ q ∧ p ∣ r
      · rw [ite_eq_left t,sub_zero]
        obtain ⟨p,hp,a⟩ := t
        apply le_trans _ (single_le_sum (f:=fun p => affected N X M h p q r)
          (fun p _ => affected_nonneg _ _ _ _ _ _ _) hp)
        rw [affected,ite_eq_left a]
        split <;> simp
      · rw [ite_eq_right t,sub_self,abs_zero]
        exact sum_nonneg fun p _ => affected_nonneg _ _ _ _ _ _ _
    _ = _ := by
      rw [show (∑ q ∈ Icc 1 N, ∑ r ∈ Icc 1 N, ∑ p ∈ bigP N G, affected N X M h p q r) =
        ∑ q ∈ Icc 1 N, ∑ p ∈ bigP N G, ∑ r ∈ Icc 1 N, affected N X M h p q r from
        sum_congr rfl (fun q _ => sum_comm),sum_comm]
      exact sum_congr rfl fun p hp => mass_affected _ _ _ _ _ (mem_filter.mp hp).2.1.pos

end
end TriangleSpectrum
#print axioms TriangleSpectrum.prune_cost
