import BlueEulerMean
import BlueTrueCross
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace BlueMobius
noncomputable section
open TriangleSpectrum
def flat (s : Finset ℕ) (N : ℕ) := ∑ q ∈ Icc 1 N, env s q

lemma flat_insert (s : Finset ℕ) (N p : ℕ) (hp : p.Prime) (ha : p ∉ s)
    (hs : ∀ a ∈ s, a.Prime) :
    flat (insert p s) N = flat s N + 6/(p:ℝ) * flat s (N/p) := by
  have e (q : ℕ) : env (insert p s) q =
      env s q + (if p ∣ q then (6/(p:ℝ)) * env s q else 0) := by
    unfold env
    rw [prod_insert ha]
    split <;> simp [factor]; ring
  unfold flat
  simp_rw [e]
  rw [sum_add_distrib,← sum_filter,← mult_index N p hp.pos (fun q => (6/(p:ℝ)) * env s q),mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [env_mul s p i hp ha hs]

theorem flat_bound (s : Finset ℕ) (hs : ∀ a ∈ s, a.Prime) (N : ℕ) :
    flat s N ≤ (∏ p ∈ s, (1+6/(p:ℝ)^2))*(N:ℝ) := by
  induction s using Finset.induction_on generalizing N with
  | empty => simp [flat,env,Nat.card_Icc]
  | @insert p s ha ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ a ∈ s, a.Prime := fun a he => hs a (mem_insert_of_mem he)
    have sub : (↑(N/p:ℕ):ℝ) ≤ N / (p:ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℝ)<p)]
      exact_mod_cast Nat.div_mul_le_self N p
    rw [flat_insert s N p hp ha hs',prod_insert ha]
    apply (add_le_add (ih hs' N) (mul_le_mul_of_nonneg_left
      ((ih hs' (N/p)).trans (mul_le_mul_of_nonneg_left sub (by positivity))) (by positivity : 0 ≤ 6/(p:ℝ)))).trans
    exact le_of_eq (by ring)

theorem prefix_spectrum (N Q : ℕ) (hq : Q ≤ N) :
    TriangleSpectrum.spectrum Q (trueCoeff N) ≤ 49 * Real.exp 6 * Q := by
  calc
    _ ≤ 49 * flat (primesTo Q) Q := by
      unfold flat TriangleSpectrum.spectrum trueCoeff
      rw [mul_sum]
      refine sum_le_sum fun q h => ?_
      obtain ⟨ha,hb⟩ := mem_Icc.mp h
      rw [env_eq Q q ha hb]
      have a := pow_le_pow_left₀ (by positivity) (coeff_totient N q ha (hb.trans hq)) 2
      rw [mul_comm _ ((q:ℝ)^2), ← mul_pow]
      apply a.trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (totient_factor q ha) (by norm_num : (0:ℝ) ≤ 49))
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((flat_bound (primesTo Q) (fun i h => (mem_filter.mp h).2) Q).trans
        (mul_le_mul_of_nonneg_right (prod_bound Q) (Nat.cast_nonneg Q))) (by norm_num)

theorem prefix_power (N X Q h : ℕ) (hq : 1 ≤ Q) (hs : Q^2 ≤ N) :
    power2 (cut X Q h (trueCoeff N)) N ≤ 392 * Real.exp 6 * N * Q := by
  have hqN : Q ≤ N := by nlinarith
  have hs' : (Q:ℝ)^2 ≤ N := by exact_mod_cast hs
  apply (large_cut N X Q h (trueCoeff N) hq).trans
  apply (mul_le_mul (show (N:ℝ)+Q^2 ≤ 2*N by linarith)
    (mul_le_mul_of_nonneg_left (prefix_spectrum N Q hqN) (by norm_num : (0:ℝ) ≤ 4))
    (by unfold TriangleSpectrum.spectrum; positivity) (by positivity)).trans
  exact le_of_eq (by ring)
end
end BlueMobius
#print axioms BlueMobius.prefix_power