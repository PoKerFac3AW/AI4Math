import BlueStack
import BlueUnion
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section

lemma wide_mid_cost (N X M h P Q : ℕ) (hm : M ≤ N) (hp : 1 ≤ P) (hpq : P ≤ Q) (hs : Q ≤ N) :
    |∑ q ∈ Ioc P Q, ∑ r ∈ Ioc P Q, packCv N X M h q r| ≤
      32*N*h*trueWeight N + 12544 * Real.exp 6 * h * Q^2 := by

  rw [← pack_cv_expansion]
  let f := packSum N X h (Ioc P Q)
  have b : |cv f f M| ≤ power2 f N := by
    linarith [cv_young f f M 1 (by norm_num),power_mono f hm]
  apply b.trans
  have u : power2 f N ≤ 2*power2 (cut X Q h (trueCoeff N)) N +
                        2*power2 (cut X P h (trueCoeff N)) N := by
    unfold f power2
    rw [pack_mid _ _ _ _ _ hpq,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (cut X Q h (trueCoeff N) i + cut X P h (trueCoeff N) i)]

  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr hpq : (P:ℝ) ≤ Q) 2) (show 0 ≤ Real.exp 6*(h:ℝ) by positivity)
  linarith [wide_power N X Q h hs (by omega), wide_power N X P h (hpq.trans hs) hp]

def wideCost (C : ℝ) := 768*C+42336*Real.exp 6+114*(49*radCap^2)

theorem wide_survivor_cost (N X M h P Q T : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (hp : 1 ≤ P) (hp' : P ≤ h) (hh : h ≤ N)
    (hs : P^3 ≤ N*h) (hq : Q ≤ N) (qwide : (Q:ℝ)^2 ≤ N*(1+Real.log N)) (ht : T^3 ≤ N^2)
    (hx : 2*h+1 ≤ X) (hm : M ≤ N) (hc : 0 ≤ C) (s : SelbergInput C) :
    |cv (rawClipped X h) (rawClipped X h) M - survivor N X M h P Q T| ≤
      wideCost C*N*h*Real.log N := by
  have e := raw_sector N X M h P (by omega) (by omega) hx hm
  have a := abs_le.mp (rectangle_cond N X P h M C hn hp hp' hh hs hx hm hc s)
  have b : |cv (cut X P h (trueCoeff N)) (cut X P h (trueCoeff N)) M| ≤
      392 * Real.exp 6 * N * h := by
    have p := model_power N X h P (trueCoeff N) (49 * Real.exp 6) (by positivity)
      ⟨hp,hp',hs,prefix_spectrum N P (by omega)⟩
    linarith [cv_young (cut X P h (trueCoeff N)) (cut X P h (trueCoeff N)) M 1
      (by norm_num),power_mono (cut X P h (trueCoeff N)) hm]
  have c := abs_le.mp (thin_cost N X M h P Q T hq ht)
  have d := abs_le.mp (upper_diag_cost N X M h P Q hm)
  have f : |∑ q ∈ Ioc P Q, ∑ r ∈ Ioc P Q, packCv N X M h q r| ≤ 32*N*h*trueWeight N + 12544 * Real.exp 6 * h * Q^2 := by
    by_cases t : P ≤ Q
    · exact wide_mid_cost _ _ _ _ _ _ hm hp t hq
    · rw [show Ioc P Q = ∅ by ext x; simp;omega,sum_empty,abs_zero]
      unfold trueWeight;positivity
  have u := abs_le.mp f
  have v := abs_le.mp b
  have w := mul_le_mul_of_nonneg_left (true_weight_bound N (by omega))
    (by positivity : 0 ≤ (N:ℝ)*h)
  have hl : 1 ≤ 2*Real.log N := by linarith [log_lower N (by omega)]
  have x := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (N:ℝ)*h*(49*radCap^2))
  have y := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (N:ℝ)*h*Real.exp 6)
  have qw := mul_le_mul_of_nonneg_left qwide (by positivity : 0 ≤ Real.exp 6*(h:ℝ))
  unfold wideCost
  rw [abs_le]
  constructor <;> linarith

end
end TriangleSpectrum
#print axioms TriangleSpectrum.wide_survivor_cost
