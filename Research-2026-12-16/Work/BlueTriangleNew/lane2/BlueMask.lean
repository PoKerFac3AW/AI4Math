import BlueBulk
open Finset TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def marked (N X M h Q T p q r : ℕ) :=
  if p ∣ q ∧ p ∣ r then
    if q ≠ r ∧ Q < max q r ∧ T < q*r then packCv N X M h q r else 0
  else 0

lemma marked_sum (N X M h P Q T p : ℕ)
    (hp : P < p) (hq : Q < p) (ht : T < p^2) :
    groupedOff N X M h p =
      ∑ q ∈ Ioc P N, ∑ r ∈ Ioc P N, marked N X M h Q T p q r := by
  have e : multset N p = (Ioc P N).filter (fun q => p ∣ q) := by
    ext q
    simp only [multset,mem_filter,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨⟨u,v⟩,w⟩;exact ⟨⟨hp.trans_le (Nat.le_of_dvd u w),v⟩,w⟩
    · rintro ⟨⟨u,v⟩,w⟩;exact ⟨⟨by omega,v⟩,w⟩
  unfold groupedOff
  rw [e,sum_filter]
  refine sum_congr rfl fun q hqu => ?_
  by_cases u : p ∣ q
  · rw [ite_eq_left u,show ((Ioc P N).filter (fun x => p ∣ x)).erase q =
        (Ioc P N).filter (fun r => p ∣ r ∧ r ≠ q) by ext r;simp;tauto,sum_filter]
    refine sum_congr rfl fun r hru => ?_
    have pq := Nat.le_of_dvd (by have := mem_Ioc.mp hqu;omega : 0 < q) u
    unfold marked
    by_cases v : p ∣ r
    · have pr := Nat.le_of_dvd (by have := mem_Ioc.mp hru;omega : 0 < r) v
      have lo := hq.trans_le (pq.trans (le_max_left q r))
      have hi : T < q*r := ht.trans_le (by rw [sq];exact Nat.mul_le_mul pq pr)
      by_cases t : q = r <;> simp [u,v,lo,hi,t,ne_comm]
    · simp [v]
  · simp [marked,u]

theorem bulk_split (N X M h P Q T G : ℕ)
    (hg : N < G^2) (hp : P < G) (hq : Q < G) (ht : T ≤ N) :
    survivor N X M h P Q T - pruned N X M h P Q T G =
      ∑ p ∈ bigP N G, groupedOff N X M h p := by
  have z : (∑ p ∈ bigP N G, groupedOff N X M h p) =
      ∑ p ∈ bigP N G, ∑ q ∈ Ioc P N, ∑ r ∈ Ioc P N, marked N X M h Q T p q r := by
    refine sum_congr rfl fun p h => ?_
    have z := (mem_filter.mp h).2.2
    exact marked_sum _ _ _ _ _ _ _ _ (hp.trans_le z) (hq.trans_le z)
      ((ht.trans_lt hg).trans_le (Nat.pow_le_pow_left z 2))
  unfold survivor pruned
  rw [z,← sum_sub_distrib,sum_comm (s:=bigP N G)]
  refine sum_congr rfl fun q hq' => ?_
  rw [← sum_sub_distrib,sum_comm (s:=bigP N G)]
  refine sum_congr rfl fun r hr => ?_
  by_cases a : ∃ p ∈ bigP N G, p ∣ q ∧ p ∣ r
  · rw [ite_eq_left a,sub_zero]
    obtain ⟨p,hp,d⟩ := a
    rw [sum_eq_single_of_mem p hp]
    · rw [marked,ite_eq_left d]
    · intro u hu he
      unfold marked
      exact ite_eq_right fun e => he (big_unique N G q u p hg (by have := mem_Ioc.mp hq';omega)
        (mem_Ioc.mp hq').2 hu hp e.1 d.1)
  · rw [ite_eq_right a,sub_self]
    exact (sum_eq_zero (fun p hp => by
      unfold marked
      exact ite_eq_right fun e => a ⟨p,hp,e⟩)).symm

end
end TriangleSpectrum
#print axioms TriangleSpectrum.bulk_split
