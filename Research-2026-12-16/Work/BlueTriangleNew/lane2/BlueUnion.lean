import BlueWing
import BlueStripCond
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

lemma raw_sector (N X M h P : ℕ) (hn : 0 < N) (hp : P ≤ N)
    (hx : 2*h+1 ≤ X) (hm : M ≤ N) :
    cv (rawClipped X h) (rawClipped X h) M =
    cv (cut X P h (trueCoeff N)) (cut X P h (trueCoeff N)) M +
      2 * rectangle N X P h M + ∑ q ∈ Ioc P N, ∑ r ∈ Ioc P N, packCv N X M h q r := by
  have b : cv (rawClipped X h) (rawClipped X h) M =
      cv (packSum N X h (Icc 1 N)) (packSum N X h (Icc 1 N)) M := by
    unfold cv packSum
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [raw_exact_packets _ _ _ _ hn hx (by omega : i ≤ N),
        raw_exact_packets _ _ _ _ hn hx (by omega : M-i ≤ N)]
  have e : Icc 1 N = Icc 1 P ∪ Ioc P N := by ext x;simp;omega
  have d : Disjoint (Icc 1 P) (Ioc P N) := by
    apply disjoint_left.mpr
    intro x a b
    exact (not_lt.mpr (mem_Icc.mp a).2) (mem_Ioc.mp b).1
  have u : cut X P h (trueCoeff N) = packSum N X h (Icc 1 P) :=
    funext fun i => (prefix_sum N X P h i).symm
  have v : (∑ q ∈ Ioc P N, ∑ r ∈ Icc 1 P, packCv N X M h q r) = rectangle N X P h M := by
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
    unfold packCv
    rw [cv_swap]
  rw [b,u,pack_cv_expansion,pack_cv_expansion,e]
  simp_rw [sum_union d,sum_add_distrib]
  rw [v]
  unfold rectangle packCv
  ring

def unionCost (C : ℝ) := 768*C+4704*Real.exp 6+66*(49*radCap^2)

theorem survivor_cost (N X M h P Q T : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (hp : 1 ≤ P) (hp' : P ≤ h) (hh : h ≤ N)
    (hs : P^3 ≤ N*h) (hq : Q^2 ≤ N) (ht : T^3 ≤ N^2)
    (hx : 2*h+1 ≤ X) (hm : M ≤ N) (hc : 0 ≤ C) (s : SelbergInput C) :
    |cv (rawClipped X h) (rawClipped X h) M - survivor N X M h P Q T| ≤
      unionCost C*N*h*Real.log N := by
  have e := raw_sector N X M h P (by omega) (by omega) hx hm
  have a := abs_le.mp (rectangle_cond N X P h M C hn hp hp' hh hs hx hm hc s)
  have b : |cv (cut X P h (trueCoeff N)) (cut X P h (trueCoeff N)) M| ≤
      392 * Real.exp 6 * N * h := by
    have p := model_power N X h P (trueCoeff N) (49 * Real.exp 6) (by positivity)
      ⟨hp,hp',hs,prefix_spectrum N P (by omega)⟩
    linarith [cv_young (cut X P h (trueCoeff N)) (cut X P h (trueCoeff N)) M 1
      (by norm_num),power_mono (cut X P h (trueCoeff N)) hm]
  have c := abs_le.mp (thin_cost N X M h P Q T (by nlinarith) ht)
  have d := abs_le.mp (upper_diag_cost N X M h P Q hm)
  have f : |∑ q ∈ Ioc P Q, ∑ r ∈ Ioc P Q, packCv N X M h q r| ≤ 16*N*h*trueWeight N := by
    by_cases t : P ≤ Q
    · exact mid_cost _ _ _ _ _ _ hm hp t hq
    · rw [show Ioc P Q = ∅ by ext x; simp;omega,sum_empty,abs_zero]
      unfold trueWeight;positivity
  have u := abs_le.mp f
  have v := abs_le.mp b
  have w := mul_le_mul_of_nonneg_left (true_weight_bound N (by omega))
    (by positivity : 0 ≤ (N:ℝ)*h)
  have hl : 1 ≤ 2*Real.log N := by linarith [log_lower N (by omega)]
  have x := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (N:ℝ)*h*(49*radCap^2))
  have y := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (N:ℝ)*h*Real.exp 6)
  unfold unionCost
  rw [abs_le]
  constructor <;> linarith

end
end TriangleSpectrum
#print axioms TriangleSpectrum.survivor_cost
