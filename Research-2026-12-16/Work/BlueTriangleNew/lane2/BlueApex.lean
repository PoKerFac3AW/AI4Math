import BlueEdge
import BlueNonprime
open Finset TriangleSharp BlueCenteredPhysical ArithmeticFunction
namespace TriangleSpectrum
noncomputable section

def apex (N : ℕ) := (Ioc (N/2) N).filter Nat.Prime
def focus (N X h : ℕ) := packSum N X h (apex N)

lemma apex_fact (N p n : ℕ) (hp : p ∈ apex N) (hi : n ≤ N) (hn : 0 < n)
    (hd : p ∣ n) : n = p := by
  have u := (mem_Ioc.mp (mem_filter.mp hp).1).1
  obtain ⟨d,rfl⟩ := hd
  have v : d ≤ 1 := by
    by_contra! ht
    have w := Nat.mul_le_mul_left p (show 2 ≤ d by omega)
    omega
  have t : d = 1 := by
    by_contra z
    rw [show d=0 by omega,mul_zero] at hn;omega
  rw [t,mul_one]

lemma apex_single (N X h p i : ℕ) (hp : p ∈ apex N) (hi : i ≤ N)
    (hx : 2*h ≤ X) :
    clippedPacket N X p h i = -peak N X p h i := by
  obtain ⟨b,pr⟩ := mem_filter.mp hp
  obtain ⟨u,v⟩ := mem_Ioc.mp b
  have pp := pr.two_le
  have hs : N < p^2 := by nlinarith [show N < 2*p by omega]
  have k : multset N p = {p} := by
    ext n
    simp only [multset,mem_filter,mem_Icc,mem_singleton]
    exact ⟨fun a => apex_fact N p n hp a.1.2 a.1.1 a.2,fun a => by subst n; exact ⟨⟨pr.pos,v⟩,dvd_refl _⟩⟩
  have d : N/p = 1 := by
    apply le_antisymm
    · exact (Nat.div_le_iff_le_mul pr.pos).mpr (by omega)
    · exact (Nat.le_div_iff_mul_le pr.pos).mpr (by omega)
  have z : baseCut N X p h i = 0 := by
    simp [baseCut,d,cut,signal,AnalyticNumberTheory.SieveMethods.fareyPairs,amp,
      AnalyticNumberTheory.SieveMethods.fareyFraction,response,range_one,
      AnalyticNumberTheory.SieveMethods.e_zero]
  have w := grouped_packets N X p h i pr hs hx hi
  rwa [packSum,k,sum_singleton,z,sub_zero] at w

lemma spike_total (N n : ℕ) (hn : 1 ≤ n) (hi : n ≤ N) :
    (∑ p ∈ apex N, spike N p n) = shellΛ N n - nonprimeTop N n := by
  by_cases t : n ∈ apex N
  · obtain ⟨b,pr⟩ := mem_filter.mp t
    have lo := (mem_Ioc.mp b).1
    have l : 0 < Real.log n := Real.log_pos (by exact_mod_cast pr.one_lt)
    rw [sum_eq_single_of_mem n t]
    · simp [spike,pr,Nat.div_self pr.pos,shellΛ,lo,nonprimeTop,primeRatio,
        vonMangoldt_apply_prime pr,div_mul_cancel₀ _ l.ne']
    · intro p hp hn'
      exact ite_eq_right fun d => hn' (apex_fact N p n hp hi hn d).symm
  · have a : ¬ (N/2 < n ∧ n.Prime) := fun h => t (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.1,hi⟩,h.2⟩)
    rw [sum_eq_zero (fun p hp => by
      unfold spike
      exact ite_eq_right fun d => t ((apex_fact N p n hp hi hn d).symm ▸ hp))]
    unfold shellΛ nonprimeTop primeRatio
    split_ifs <;> first | ring1 | tauto

theorem focus_exact (N X h i : ℕ) (hi : i ≤ N) (hx : 2*h ≤ X) :
    focus N X h i = clipH (nonprimeTop N) X h i - clipH (shellΛ N) X h i := by
  unfold focus packSum
  rw [sum_congr rfl (fun p hp => apex_single N X h p i hp hi hx)]
  by_cases t : X < i
  · have e (f : ℕ → ℝ) : haar f h i = ∑ d ∈ range h, (f (i-d) - f (i-h-d)) := by
      rw [haar,box_offsets _ _ _ (by omega),box_offsets _ _ _ (by omega),sum_sub_distrib]
    simp only [peak,clipH,ite_eq_left t,e,sum_neg_distrib]
    rw [sum_comm,← sum_neg_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    have := mem_range.mp hd
    rw [sum_sub_distrib,spike_total N (i-d) (by omega) (by omega),
      spike_total N (i-h-d) (by omega) (by omega)]
    ring
  · simp [peak,clipH,t]

open BlueMobius
lemma apex_quiet (N X h p i : ℕ) (hp : p ∈ apex N) (hi : i ≤ N/2) (hx : 2*h ≤ X) :
    clippedPacket N X p h i = 0 := by
  rw [apex_single _ _ _ _ _ hp (by omega) hx,peak]
  by_cases t : X < i
  · have b (n : ℕ) (hn : 0 < n) (hu : n ≤ N/2) : spike N p n = 0 := by
      unfold spike
      exact ite_eq_right fun d => (not_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).1)
        ((Nat.le_of_dvd hn d).trans hu)
    rw [ite_eq_left t,haar_offsets' _ _ _ (by omega),sum_eq_zero]
    · simp
    · intro d hd
      have z := mem_range.mp hd
      rw [b (i-d) (by omega) (by omega),b (i-h-d) (by omega) (by omega),sub_zero]
  · simp [t]

lemma apex_zero (N X M h p r : ℕ) (hp : p ∈ apex N) (hr : r ∈ apex N)
    (hm : M ≤ N) (hx : 2*h ≤ X) :
    packCv N X M h p r = 0 := by
  unfold packCv cv
  refine sum_eq_zero fun i hi => ?_
  by_cases t : i ≤ N/2
  · rw [apex_quiet _ _ _ _ _ hp t hx,zero_mul]
  · rw [apex_quiet _ _ _ _ _ hr (by omega : M-i ≤ N/2) hx,mul_zero]

def pairMask (N X M h Q T G q r : ℕ) :=
  if (∃ p ∈ bigP N G, p ∣ q ∧ p ∣ r) then 0 else
    if q ≠ r ∧ Q < max q r ∧ T < q*r then packCv N X M h q r else 0

lemma apex_pair (N X M h Q T G p r : ℕ) (hp : p ∈ apex N)
    (hr : r ∈ Icc 1 N) (hq : Q ≤ N/2) (ht : T ≤ N/2) (hm : M ≤ N) (hx : 2*h ≤ X) :
    pairMask N X M h Q T G p r = packCv N X M h p r := by
  by_cases t : p = r
  · subst r
    simp [pairMask,apex_zero _ _ _ _ _ _ hp hp hm hx]
  have z : ¬ ∃ u ∈ bigP N G, u ∣ p ∧ u ∣ r := by
    rintro ⟨u,hu,d,e⟩
    have up := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp hu).2.1 (mem_filter.mp hp).2).mp d
    obtain ⟨a,b⟩ := mem_Icc.mp hr
    exact t (apex_fact N p r hp b a (by simpa [up] using e)).symm
  have u := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have v := Nat.le_mul_of_pos_right p (mem_Icc.mp hr).1
  rw [pairMask,ite_eq_right z,ite_eq_left ⟨t,by omega,by omega⟩]

def restCross (N X M h P Q T G : ℕ) :=
  ∑ q ∈ Ioc P N, ∑ r ∈ Ioc P N,
    if q ∈ apex N ∨ r ∈ apex N then 0 else pairMask N X M h Q T G q r

lemma apex_split (N X M h P Q T G : ℕ)
    (hp : P ≤ N/2) (hq : Q ≤ N/2) (ht : T ≤ N/2) (hm : M ≤ N) (hx : 2*h ≤ X) :
    pruned N X M h P Q T G - restCross N X M h P Q T G =
      2*cv (focus N X h) (packSum N X h (Ioc P N)) M := by
  let f := fun q r => if q ∈ apex N then packCv N X M h q r else 0
  let s := Ioc P N
  have eq : (∑ q ∈ s, ∑ r ∈ s, f q r) =
      cv (focus N X h) (packSum N X h s) M := by
    have sub : apex N ⊆ s := fun i hi =>
      mem_Ioc.mpr ⟨hp.trans_lt (mem_Ioc.mp (mem_filter.mp hi).1).1,(mem_Ioc.mp (mem_filter.mp hi).1).2⟩
    rw [← sum_subset sub (fun q hq hq' => by simp [f,hq'])]
    unfold cv focus packSum
    simp_rw [sum_mul_sum]
    rw [sum_comm (s:=range (M+1))]
    refine sum_congr rfl fun q hq => ?_
    rw [sum_comm (s:=range (M+1))]
    simp [f,hq,packCv,cv]
  simp only [pruned,restCross,← sum_sub_distrib]
  calc
    _ = ∑ q ∈ s, ∑ r ∈ s, (f q r + f r q) := by
      refine sum_congr rfl fun q hq' => sum_congr rfl fun r hr' => ?_
      change pairMask N X M h Q T G q r - _ = _
      have qmem : q ∈ Icc 1 N := by have := mem_Ioc.mp hq';simp;omega
      have rmem : r ∈ Icc 1 N := by have := mem_Ioc.mp hr';simp;omega
      by_cases a : q ∈ apex N
      · rw [apex_pair _ _ _ _ _ _ _ _ _ a rmem hq ht hm hx]
        by_cases b : r ∈ apex N
        · simp [f,a,b,apex_zero _ _ _ _ _ _ b a hm hx]
        · simp [f,a,b]
      by_cases b : r ∈ apex N
      · have symm : pairMask N X M h Q T G q r = pairMask N X M h Q T G r q := by
          simp only [pairMask, max_comm q r,Nat.mul_comm q r,ne_comm (a:=q) (b:=r),
            show (∃ p ∈ bigP N G, p ∣ q ∧ p ∣ r) ↔ (∃ p ∈ bigP N G, p ∣ r ∧ p ∣ q) by
              constructor <;> rintro ⟨p,hp,a,b⟩ <;> exact ⟨p,hp,b,a⟩,
            show packCv N X M h q r = packCv N X M h r q from cv_swap _ _ _]
        rw [symm,apex_pair _ _ _ _ _ _ _ _ _ b qmem hq ht hm hx]
        simp [f,a,b]
      simp [a,b,f]
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f:=fun q r => f r q),eq,two_mul]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.apex_split
