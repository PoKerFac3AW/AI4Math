import BlueUnionTarget

open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def ringCoeff (N P q : ℕ) := if P < q then trueCoeff N q else 0

lemma ring_cut (N X h P Q : ℕ) :
    cut X Q h (ringCoeff N P) = packSum N X h (Ioc P Q) := by
  funext i
  by_cases t : X < i
  · simp only [cut,packSum,clippedPacket,ite_eq_left t,← Complex.re_sum]
    congr 1
    unfold signal fareyPairs
    rw [sum_biUnion]
    · have u : Ioc P Q = (Icc 1 Q).filter (P < ·) := by ext x; simp;omega
      rw [u,sum_filter]
      refine sum_congr rfl fun q hq => ?_
      rw [sum_image (fun a _ b _ he => (Prod.mk.inj he).2),sum_filter]
      unfold packet
      by_cases y : P < q
      · rw [ite_eq_left y]
        refine sum_congr rfl fun a _ => ?_
        simp only [numerator,amp,fareyFraction,ite_mul,zero_mul,ringCoeff,ite_eq_left y]
        rw [div_mul_eq_mul_div, mul_comm (a:ℝ)]
      · simp [amp,ringCoeff,y]
    · intro q _ r _ hqr
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,he⟩ := mem_image.mp hy
      exact hqr (Prod.mk.inj he).1.symm
  · simp [cut,packSum,clippedPacket,t]

lemma annulus_mass (N h P Q : ℕ) (hs : Q ≤ N) (hq : 1 ≤ Q) (hp : Q/2 ≤ P) :
    residueMass Q h (ringCoeff N P) ≤ 196 * Real.exp 6 * h := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<Q)
  have e : (Q:ℝ) * residueMass Q h (ringCoeff N P) ≤ 4*h*spectrum Q (trueCoeff N) := by
    unfold residueMass spectrum
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun q hq => ?_
    unfold ringCoeff
    split
    · have u : (Q:ℝ) ≤ 2*q := by exact_mod_cast (show Q ≤ 2*q by omega)
      have v : (↑(min (h%q) (q-h%q)):ℝ) ≤ h := by
        exact_mod_cast (min_le_left _ _).trans (Nat.mod_le h q)
      apply le_trans (mul_le_mul u
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ 2*q))
          (sq_nonneg ‖trueCoeff N q‖)) (by positivity) (by positivity))
      exact le_of_eq (by ring)
    · rw [norm_zero,zero_pow (by decide : 2≠0),zero_mul,mul_zero];positivity
  apply (e.trans (mul_le_mul_of_nonneg_left (BlueMobius.prefix_spectrum N Q hs)
    (by positivity))).trans
  exact le_of_eq (by ring)

lemma annulus_power (N X h P Q : ℕ) (hs : Q ≤ N) (hq : 1 ≤ Q) (hp : Q/2 ≤ P)
    (hv : N ≤ Q^2) :
    power2 (packSum N X h (Ioc P Q)) N ≤ 392 * Real.exp 6 * h * Q^2 := by
  rw [← ring_cut]
  apply (large_cut_sharp _ _ _ _ _ hq).trans
  have v : (N:ℝ) ≤ Q^2 := by exact_mod_cast hv
  apply (mul_le_mul (show (N:ℝ)+Q^2 ≤ 2*Q^2 by linarith) (annulus_mass N h P Q hs hq hp)
    (by unfold residueMass;positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end
end TriangleSpectrum
#print axioms TriangleSpectrum.annulus_power
