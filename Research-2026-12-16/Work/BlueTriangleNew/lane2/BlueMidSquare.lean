import BlueHigh
import BlueStrip

open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def packSum (N X h : ℕ) (S : Finset ℕ) (i : ℕ) :=
  ∑ q ∈ S, clippedPacket N X q h i

def packCv (N X M h q r : ℕ) :=
  cv (clippedPacket N X q h) (clippedPacket N X r h) M

theorem prefix_energy (N X Q h : ℕ) (hq : 1 ≤ Q) (hs : Q^2 ≤ N) :
    power2 (cut X Q h (trueCoeff N)) N ≤ 4*N*h*trueWeight N := by
  have hh : Q ≤ N := by nlinarith
  have e : residueMass Q h (trueCoeff N) ≤ 2*h*trueWeight N := by
    unfold residueMass trueWeight
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show Icc 1 Q ⊆ Icc 1 N from Icc_subset_Icc le_rfl hh) (by intros;positivity))
    refine sum_le_sum fun q hq => ?_
    have hm : (↑(min (h%q) (q-h%q)):ℝ) ≤ h := by
      exact_mod_cast (min_le_left _ _).trans (Nat.mod_le h q)
    rw [show 2*(h:ℝ)*(q*‖trueCoeff N q‖^2) = ‖trueCoeff N q‖^2*(2*q*h) by ring]
    gcongr
  apply (large_cut_sharp N X Q h (trueCoeff N) hq).trans
  have hn : (Q:ℝ)^2 ≤ N := by exact_mod_cast hs
  have w := mul_le_mul (show (N:ℝ)+Q^2 ≤ 2*N by linarith) e
    (by unfold residueMass; positivity) (by positivity)
  linarith

lemma pack_cv_expansion (N X M h : ℕ) (S : Finset ℕ) :
    cv (packSum N X h S) (packSum N X h S) M =
      ∑ q ∈ S, ∑ r ∈ S, packCv N X M h q r := by
  unfold packCv cv packSum
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]

lemma pack_mid (N X h P Q : ℕ) (hp : P ≤ Q) :
    packSum N X h (Ioc P Q) = fun i =>
      cut X Q h (trueCoeff N) i - cut X P h (trueCoeff N) i := by
  funext i
  rw [← BlueMobius.prefix_sum,← BlueMobius.prefix_sum]
  have e : Icc 1 Q = Icc 1 P ∪ Ioc P Q := by ext x; simp;omega
  have d : Disjoint (Icc 1 P) (Ioc P Q) := by
    apply disjoint_left.mpr
    intro x a b
    exact (not_lt.mpr (mem_Icc.mp a).2) (mem_Ioc.mp b).1
  rw [e,sum_union d,add_sub_cancel_left];rfl

lemma mid_cost (N X M h P Q : ℕ) (hm : M ≤ N) (hp : 1 ≤ P) (hpq : P ≤ Q) (hs : Q^2 ≤ N) :
    |∑ q ∈ Ioc P Q, ∑ r ∈ Ioc P Q, packCv N X M h q r| ≤ 16*N*h*trueWeight N := by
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
  linarith [prefix_energy N X Q h (by omega) hs,
    prefix_energy N X P h hp ((Nat.pow_le_pow_left hpq 2).trans hs)]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.mid_cost
