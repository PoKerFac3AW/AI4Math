import BluePair
import BlueArithmeticGap
import TriangleDivMean
open Finset CentralSelberg OAI.Problem337 TrianglePrimitive TriangleTail BlueCenteredPhysical
namespace TriangleSharp.BlueShort
noncomputable section
set_option maxHeartbeats 600000

def fac (p : ℕ) : ℝ := (p:ℝ)*(p-1)/((p+1)*(p-2))
lemma fac_ge (p : ℕ) (hp : 2 < p) : 1 ≤ fac p := by
  have v : (2:ℝ) < p := by exact_mod_cast hp
  unfold fac
  rw [le_div_iff₀ (by have : 0 < (p:ℝ)-2 := by linarith
                      positivity)]
  linarith

lemma telescope (n : ℕ) (hn : 2 ≤ n) :
    (∏ p ∈ Ioc 2 n, fac p) = 3*((n:ℝ)-1)/(n+1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [prod_Ioc_succ_top hn,ih,fac]
    push_cast
    have v : (2:ℝ) ≤ n := by exact_mod_cast hn
    have q : (n:ℝ)+1-2 ≠ 0 := by linarith
    field_simp
    ring

lemma euler_dw (m N : ℕ) (hp : 0 < m) (hm : m ≤ N) (s : Finset ℕ)
    (hs : s ⊆ m.primeFactors) : (∏ p ∈ s, (1+(1:ℝ)/p)) ≤ divWeight N m := by
  let f := fun t : Finset ℕ => ∏ p ∈ t, p
  have good (t : Finset ℕ) (ht : t ∈ s.powerset) : (f t).primeFactors = t :=
    Nat.primeFactors_prod (fun p h => Nat.prime_of_mem_primeFactors (hs ((mem_powerset.mp ht) h)))
  have dv (t : Finset ℕ) (ht : t ∈ s.powerset) : f t ∣ m :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ ((mem_powerset.mp ht).trans hs)) (Nat.prod_primeFactors_dvd m)
  have sub : s.powerset.image f ⊆ Ioc 0 N := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos (dv t ht) hp,(Nat.le_of_dvd hp (dv t ht)).trans hm⟩
  rw [prod_one_add,divWeight]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => by unfold hit; split <;> positivity))
  rw [sum_image (fun t ht u hu e => (good t ht).symm.trans ((congrArg Nat.primeFactors e).trans (good u hu)))]
  refine sum_le_sum fun t ht => ?_
  rw [prod_div_distrib,prod_const_one,hit,ite_eq_left (dv t ht)]
  simp only [f,Nat.cast_prod,le_refl]

lemma singular_dw (m N : ℕ) (hp : 0 < m) (hm : m ≤ N) (hn : 2 ≤ N) :
    singular m ≤ 3*divWeight N m := by
  let s := m.primeFactors.filter fun p => 2 < p
  have sub : s ⊆ Ioc 2 N := fun p h => mem_Ioc.mpr
    ⟨(mem_filter.mp h).2,(Nat.le_of_dvd hp (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)).trans hm⟩
  have f : (∏ p ∈ s, fac p) ≤ 3 := by
    apply le_trans (b:=∏ p ∈ Ioc 2 N, fac p)
    · rw [← prod_sdiff sub]
      exact le_mul_of_one_le_left (prod_nonneg fun p h => zero_le_one.trans (fac_ge p (mem_Ioc.mp (sub h)).1))
        (by
          rw [← prod_const_one (s:=Ioc 2 N \ s) (M:=ℝ)]
          exact prod_le_prod₀ (fun _ _ => zero_le_one) (fun p h => fac_ge p (mem_Ioc.mp (mem_sdiff.mp h).1).1))
    rw [telescope N hn,div_le_iff₀ (by positivity)]
    linarith
  have e : singular m = (∏ p ∈ s, fac p) * ∏ p ∈ s, (1+(1:ℝ)/p) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p h => ?_
    have a : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp h).2
    have b : 0 < (p:ℝ)-2 := by linarith
    unfold fac
    field_simp
    ring
  rw [e]
  exact mul_le_mul f (euler_dw _ _ hp hm s (filter_subset _ _)) (by positivity) (by norm_num)


lemma odd_card (m : ℕ) (hm : ¬Even m) :
    (PrimePairSieve.primePairs m).card ≤ 2 := by
  apply le_trans (b:=({2,m-2} : Finset ℕ).card)
  · apply card_le_card
    intro p hp
    obtain ⟨h,hp,hq⟩ := mem_filter.mp hp
    have := mem_Icc.mp h
    rw [mem_insert,mem_singleton]
    by_contra! no
    apply hm
    have hq1 : m-p ≠ 2 := by omega
    simpa only [Nat.add_sub_of_le (show p ≤ m by omega)] using
      (hp.odd_of_ne_two no.1).add_odd (hq.odd_of_ne_two hq1)
  · exact (card_insert_le _ _).trans (by simp)

theorem all_pairs :
    ∃ K : ℝ, 0 < K ∧ ∃ Y : ℕ, ∀ N m : ℕ, Y ≤ N → N ≤ 2*m → m ≤ N →
      ((PrimePairSieve.primePairs m).card:ℝ)*(Real.log N)^2 ≤ K*N*(1+divWeight N m) := by
  obtain ⟨C,hc,Y,e⟩ := all_pair_upper
  refine ⟨4 + 12*C,by positivity,2*Y+4,?_⟩
  intro N m hn hm hu
  have n : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have s := dw_pos N m
  have l := log_lower N (by omega)
  by_cases h : Even m
  · have a := e m (by omega) h
    have v : N ≤ m^2 := by nlinarith [show 2 ≤ m by omega]
    have ll := Real.log_le_log n (show (N:ℝ) ≤ (m:ℝ)^2 by exact_mod_cast v)
    rw [Real.log_pow] at ll
    norm_num at ll
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ll 2)
      (Nat.cast_nonneg (α:=ℝ) (PrimePairSieve.primePairs m).card)
    have c := mul_le_mul_of_nonneg_left
      (mul_le_mul (show (m:ℝ) ≤ N by exact_mod_cast hu)
        (singular_dw m N (by omega) hu (by omega)) (zero_le_one.trans (singular_one_le m)) n.le) hc.le
    linarith only [a,b,c,n,mul_nonneg hc.le n.le,mul_nonneg n.le s]
  · have b : ((PrimePairSieve.primePairs m).card:ℝ) ≤ 2 := by exact_mod_cast odd_card m h
    have d := Real.pow_div_factorial_le_exp _ (by linarith : 0 ≤ Real.log N) 2
    rw [Real.exp_log n] at d
    norm_num [Nat.factorial] at d
    linarith only [d,mul_le_mul_of_nonneg_right b (sq_nonneg (Real.log N)),
      mul_nonneg hc.le n.le,mul_nonneg n.le s,mul_nonneg (mul_nonneg hc.le n.le) s]

def slots (N H m : ℕ) := if N < m + 3*H then PrimePairSieve.primePairs m else ∅

theorem short_charge :
    ∃ K : ℝ, 0 < K ∧ ∃ Y : ℕ, ∀ N H : ℕ, Y ≤ N → 6*H ≤ N →
      (∑ m ∈ range (N+1), ((slots N H m).card:ℝ)) * (Real.log N)^2 ≤
        K*N*(9*H + (1+Real.log N)) := by
  obtain ⟨K,hk,Y,e⟩ := all_pairs
  refine ⟨K,hk,Y,?_⟩
  intro N H hn hh
  have eq : (range (N+1)).filter (fun m => N < m+3*H) = Ioc (N-3*H) N := by
    ext m; simp; omega
  have a : ∑ m ∈ range (N+1), ((slots N H m).card:ℝ) =
      ∑ m ∈ Ioc (N-3*H) N, ((PrimePairSieve.primePairs m).card:ℝ) := by
    rw [← eq,sum_filter]
    refine sum_congr rfl fun m _ => ?_
    unfold slots
    split <;> simp
  rw [a,sum_mul]
  apply (sum_le_sum (fun m hm => e N m hn (by have u := mem_Ioc.mp hm; omega) (mem_Ioc.mp hm).2)).trans
  rw [← mul_sum,sum_add_distrib,sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have c := dw_average N (N-3*H) (3*H)
  rw [Nat.sub_add_cancel (show 3*H ≤ N by omega)] at c
  rw [show N-(N-3*H) = 3*H by omega]
  push_cast at c ⊢
  linarith


lemma away_zero (N X M J k : ℕ) (hm : N ≤ M+2*2^k) (hk : k < J) (cut : 2*2^k ≤ X) :
    away X M (2^k) (slots N (2^J)) = 0 := by
  have v : 2*2^k ≤ (2:ℕ)^J := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hk
  unfold away
  refine sum_eq_zero fun d hd => sum_eq_zero fun e he => sum_eq_zero fun i hi => ?_
  obtain ⟨h,no⟩ := mem_sdiff.mp hi
  have a := (mem_filter.mp h).2
  have b := mem_range.mp hd
  have c := mem_range.mp he
  by_cases hp : (i-d).Prime
  · by_cases hq : (M-i-e).Prime
    · exfalso
      apply no
      apply mem_filter.mpr ⟨h,?_⟩
      rw [slots,ite_eq_left (by omega)]
      have q : M-d-e-(i-d) = M-i-e := by omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp,q.symm ▸ hq⟩
    · simp [tap,primeW,core,hq]
  · simp [tap,primeW,core,hp]

lemma far_zero (N X J k : ℕ) (hk : k < J) (cut : 2*2^k ≤ X) :
    farHB N X (2^k) (slots N (2^J)) = 0 := by
  unfold farHB
  rw [away_zero N X N J k (by omega) hk cut,
    away_zero N X (N-2^k) J k (by omega) hk cut,
    away_zero N X (N-2*2^k) J k (by omega) hk cut]
  simp

theorem Haar_short_absolute :
    ∃ K : ℝ, 0 < K ∧ ∃ Y : ℕ, ∀ N X J : ℕ, Y ≤ N → 6*2^J ≤ N → 2^J ≤ X →
      (∑ k ∈ range J, |primeHBand N X (2^k)|) ≤
        K*N*(9*(2:ℝ)^J + (1+Real.log N)) := by
  obtain ⟨K,hk,Y,e⟩ := short_charge
  refine ⟨21*K,by positivity,Y,?_⟩
  intro N X J hn hh hx
  have cut (k : ℕ) (hk : k < J) : 2*2^k ≤ X := by
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide) hk).trans hx
  have t := BlueTotal.adaptive N X J (slots N (2^J)) cut
  have q := e N (2^J) hn hh
  push_cast at q
  calc
    _ = ∑ k ∈ range J, |primeHBand N X (2^k) - farHB N X (2^k) (slots N (2^J))| := by
      refine sum_congr rfl fun k h => ?_
      rw [far_zero N X J k (mem_range.mp h) (cut _ (mem_range.mp h)),sub_zero]
    _ ≤ _ := t.trans (by linarith only [q])

theorem Haar_short_log_sq :
    ∃ K : ℝ, 0 < K ∧ ∃ Y : ℕ, ∀ N X J : ℕ, Y ≤ N → 6*2^J ≤ N → 2^J ≤ X →
      (2:ℝ)^J ≤ 2*(Real.log N)^2 →
      (∑ k ∈ range J, |primeHBand N X (2^k)|) ≤ K*N*(Real.log N)^2 := by
  obtain ⟨K,hk,Y,e⟩ := Haar_short_absolute
  refine ⟨24*K,by positivity,Y,?_⟩
  intro N X J hn hh hx budget
  have l := log_lower N (by
    have h : 0 < (2:ℕ)^J := by positivity
    omega)
  have b : 9*(2:ℝ)^J+(1+Real.log N) ≤ 24*(Real.log N)^2 := by
    nlinarith [sq_nonneg (Real.log N-1/2)]
  exact (e N X J hn hh hx).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by ring))

end
end TriangleSharp.BlueShort
#print axioms TriangleSharp.BlueShort.singular_dw
#print axioms TriangleSharp.BlueShort.short_charge
#print axioms TriangleSharp.BlueShort.Haar_short_absolute
#print axioms TriangleSharp.BlueShort.Haar_short_log_sq
