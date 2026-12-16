import BlueAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

lemma energy_add (N : ℕ) (f g : ℕ → ℝ) :
    power2 (fun i => f i + g i) N ≤ 2*power2 f N + 2*power2 g N := by
  unfold power2
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (f i - g i)]

lemma pack_add (N X h A B Q : ℕ) (hab : A ≤ B) (hbq : B ≤ Q) :
    packSum N X h (Ioc A Q) = fun i =>
      packSum N X h (Ioc A B) i + packSum N X h (Ioc B Q) i := by
  have u : Ioc A Q = Ioc A B ∪ Ioc B Q := by ext x; simp;omega
  have d : Disjoint (Ioc A B) (Ioc B Q) := by
    apply disjoint_left.mpr
    intro x a b
    exact (not_lt.mpr (mem_Ioc.mp a).2) (mem_Ioc.mp b).1
  funext i
  unfold packSum
  rw [u,sum_union d]

theorem stack_energy (N X h A Q : ℕ) (hs : Q ≤ N) (ha : N ≤ (A+1)^2) :
    power2 (packSum N X h (Ioc A Q)) N ≤ 1568 * Real.exp 6 * h * Q^2 := by
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    by_cases hq : Q ≤ A
    · rw [show Ioc A Q = ∅ by ext x;simp;omega]
      simp [power2,packSum]; positivity
    have hv : N ≤ Q^2 := ha.trans (Nat.pow_le_pow_left (by omega) 2)
    by_cases hp : Q/2 ≤ A
    · apply (annulus_power _ _ _ _ _ hs (by omega) hp hv).trans
      linarith [show 0 ≤ Real.exp 6*(h:ℝ)*Q^2 by positivity]
    rw [pack_add N X h A (Q/2) Q (by omega) (by omega)]
    apply (energy_add _ _ _).trans
    have v : 2*(↑(Q/2:ℕ):ℝ) ≤ Q := by exact_mod_cast (show 2*(Q/2) ≤ Q by omega)
    have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v 2)
      (by positivity : 0 ≤ Real.exp 6*(h:ℝ))
    linarith [ih (Q/2) (by omega) (by omega),annulus_power N X h (Q/2) Q hs (by omega) le_rfl hv]

theorem wide_power (N X Q h : ℕ) (hs : Q ≤ N) (hq : 1 ≤ Q) :
    power2 (cut X Q h (trueCoeff N)) N ≤
      8*N*h*trueWeight N + 3136*Real.exp 6*h*Q^2 := by
  by_cases e : Q^2 ≤ N
  · linarith [prefix_energy N X Q h hq e,
      show 0 ≤ (N:ℝ)*h*trueWeight N by unfold trueWeight; positivity,
      show 0 ≤ Real.exp 6*(h:ℝ)*Q^2 by positivity]
  let A := Nat.nthRoot 2 N
  have ha : 1 ≤ A := (Nat.le_nthRoot_iff (by decide : 2≠0)).mpr (by simpa using hq.trans hs)
  have hav : A ≤ Q := ((Nat.nthRoot_lt_iff (by decide : 2 ≠ 0)).mpr (not_le.mp e)).le
  have z : cut X Q h (trueCoeff N) = fun i =>
      cut X A h (trueCoeff N) i + packSum N X h (Ioc A Q) i := by
    rw [pack_mid _ _ _ _ _ hav]
    funext i
    ring
  rw [z]
  apply (energy_add _ _ _).trans
  have x := prefix_energy N X A h ha ((Nat.le_nthRoot_iff (by decide : 2≠0)).mp le_rfl)
  have y := stack_energy N X h A Q hs (Nat.lt_pow_nthRoot_add_one (by decide : 2≠0) N).le
  linarith

end
end TriangleSpectrum
#print axioms TriangleSpectrum.wide_power
