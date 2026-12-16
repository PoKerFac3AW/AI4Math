import BlueWhole
import BlueRampRH
open Finset TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

def selective (N X M h P Q T G m : ℕ) :=
  ∑ q ∈ Ioc P N, ∑ r ∈ Ioc P N,
    if q ∈ rough N m ∨ r ∈ rough N m then 0 else pairMask N X M h Q T G q r

lemma rect_exp (N X M h : ℕ) (S T U : Finset ℕ) (hs : S ⊆ U) (ht : T ⊆ U) :
    cv (packSum N X h S) (packSum N X h T) M =
    ∑ q ∈ U, ∑ r ∈ U, if q ∈ S ∧ r ∈ T then packCv N X M h q r else 0 := by
  rw [← sum_subset hs (fun q _ hq => by simp [hq])]
  unfold cv packSum
  simp_rw [sum_mul_sum]
  rw [sum_comm (s:=range (M+1))]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm (s:=range (M+1)),← sum_subset ht (fun r _ hr => by simp [hr])]
  exact sum_congr rfl fun r hr => by simp [hq,hr,packCv,cv]

lemma selective_split (N X M h P Q T G m : ℕ)
    (hg : N < G^2) (hl : G ≤ N/m+1) (hp : P ≤ N/m) (hq : Q ≤ N/m) (ht : T ≤ N/m) :
    pruned N X M h P Q T G - selective N X M h P Q T G m =
      2*cv (packSum N X h (rough N m)) (packSum N X h (Ioc P N)) M -
      cv (packSum N X h (rough N m)) (packSum N X h (rough N m)) M -
      ∑ p ∈ upperSet N m, wholeGroup N X M h p := by
  let U := Ioc P N
  let R := rough N m
  have sub : upperSet N m ⊆ bigP N G := fun p u =>
    mem_filter.mpr ⟨(mem_filter.mp u).1,(mem_filter.mp u).2.1,hl.trans (mem_filter.mp u).2.2⟩
  have sm (p : ℕ) (u : p ∈ upperSet N m) : multset N p ⊆ U := by
    intro q z
    obtain ⟨a,b⟩ := mem_filter.mp z
    have y := Nat.le_of_dvd (mem_Icc.mp a).1 b
    have l := (mem_filter.mp u).2.2
    exact mem_Ioc.mpr ⟨by omega,(mem_Icc.mp a).2⟩
  have sr : R ⊆ U := by
    intro q z
    obtain ⟨a,p,b,c⟩ := mem_filter.mp z
    exact sm p b (mem_filter.mpr ⟨a,c⟩)
  have e : (∑ p ∈ upperSet N m, wholeGroup N X M h p) =
      ∑ p ∈ upperSet N m, ∑ q ∈ U, ∑ r ∈ U,
        if q ∈ multset N p ∧ r ∈ multset N p then packCv N X M h q r else 0 :=
    sum_congr rfl fun p u => rect_exp N X M h _ _ _ (sm p u) (sm p u)
  rw [two_mul,cv_swap (packSum N X h (rough N m)) (packSum N X h (Ioc P N)) M]
  -- split the two orientations
  rw [show cv (packSum N X h (Ioc P N)) (packSum N X h (rough N m)) M +
       cv (packSum N X h (Ioc P N)) (packSum N X h (rough N m)) M =
       cv (packSum N X h R) (packSum N X h U) M + cv (packSum N X h U) (packSum N X h R) M by
          rw [cv_swap (packSum N X h R) (packSum N X h U) M],
    rect_exp _ _ _ _ R U U sr (Subset.refl U),rect_exp _ _ _ _ U R U (Subset.refl U) sr,
    rect_exp _ _ _ _ R R U sr sr,e,sum_comm (s:=upperSet N m)]
  simp only [pruned,selective,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun q aq => ?_
  rw [sum_comm (s:=upperSet N m)]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun r ar => ?_
  have qmem : q ∈ Icc 1 N := by have := mem_Ioc.mp aq; simp;omega
  have rmem : r ∈ Icc 1 N := by have := mem_Ioc.mp ar; simp;omega
  have qpos := (mem_Icc.mp qmem).1
  have rpos := (mem_Icc.mp rmem).1
  have eq : (∑ p ∈ upperSet N m, if q ∈ multset N p ∧ r ∈ multset N p then packCv N X M h q r else 0) =
      if ∃ p ∈ upperSet N m, p ∣ q ∧ p ∣ r then packCv N X M h q r else 0 := by
    split
    next a =>
      obtain ⟨p,u,d,b⟩ := a
      rw [sum_eq_single_of_mem p u]
      · simp [multset,qmem,rmem,d,b]
      · intro t ut ne
        exact ite_eq_right fun z => ne (big_unique N G q t p hg qpos (mem_Icc.mp qmem).2
          (sub ut) (sub u) (mem_filter.mp z.1).2 d)
    next a =>
      exact sum_eq_zero fun p u => ite_eq_right fun z => a ⟨p,u,(mem_filter.mp z.1).2,(mem_filter.mp z.2).2⟩
  rw [eq]
  have aU : q ∈ U := aq
  have bU : r ∈ U := ar
  simp only [R,aU,bU,and_true,true_and,pairMask]
  by_cases z : ∃ p ∈ upperSet N m, p ∣ q ∧ p ∣ r
  · obtain ⟨p,u,d,b⟩ := z
    have c : q ∈ rough N m := mem_filter.mpr ⟨qmem,p,u,d⟩
    have f : r ∈ rough N m := mem_filter.mpr ⟨rmem,p,u,b⟩
    rw [ite_eq_left (show ∃ p ∈ bigP N G, p ∣ q ∧ p ∣ r from ⟨p,sub u,d,b⟩),
      ite_eq_left (show ∃ p ∈ upperSet N m, p ∣ q ∧ p ∣ r from ⟨p,u,d,b⟩)]
    simp [c,f] <;> ring
  rw [ite_eq_right z]
  by_cases t : q ∈ rough N m ∨ r ∈ rough N m
  · have k : ¬∃ p ∈ bigP N G, p ∣ q ∧ p ∣ r := by
      rintro ⟨p,u,d,b⟩
      rcases t with a|a
      · obtain ⟨v,w,y⟩ := (mem_filter.mp a).2
        have e' := big_unique N G q p v hg qpos (mem_Icc.mp qmem).2 u (sub w) d y
        exact z ⟨p,e'.symm ▸ w,d,b⟩
      · obtain ⟨v,w,y⟩ := (mem_filter.mp a).2
        have e' := big_unique N G r p v hg rpos (mem_Icc.mp rmem).2 u (sub w) b y
        exact z ⟨p,e'.symm ▸ w,d,b⟩
    have j : q ≠ r ∧ Q < max q r ∧ T < q*r := by
      rcases t with a|a
      · obtain ⟨v,w,y⟩ := (mem_filter.mp a).2
        have lo := (mem_filter.mp w).2.2
        have dv := Nat.le_of_dvd qpos y
        have := Nat.le_mul_of_pos_right q rpos
        exact ⟨fun e' => z ⟨v,w,y,e' ▸ y⟩,by omega,by omega⟩
      · obtain ⟨v,w,y⟩ := (mem_filter.mp a).2
        have lo := (mem_filter.mp w).2.2
        have dv := Nat.le_of_dvd rpos y
        have := Nat.le_mul_of_pos_left r qpos
        exact ⟨fun e' => z ⟨v,w,e'.symm ▸ y,y⟩,by omega,by omega⟩
    rw [ite_eq_right k,ite_eq_left j,ite_eq_left t]
    split_ifs <;> first | ring1 | tauto
  simp [(not_or.mp t).1,(not_or.mp t).2]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.selective_split
