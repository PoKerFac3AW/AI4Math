import TrianglePulseSpec
import TriangleHaarFar
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp
namespace TriangleSpectrum
noncomputable section

def spectrum (Q : ℕ) (b : ℕ → ℂ) := ∑ q ∈ Icc 1 Q, ‖b q‖^2 * (q:ℝ)^2
def amp (b : ℕ → ℂ) (h : ℕ) (p : ℕ × ℕ) := b p.1 * response (fareyFraction p) h

lemma amp_power (Q h : ℕ) (b : ℕ → ℂ) :
    (∑ p ∈ fareyPairs Q, ‖amp b h p‖^2) ≤ 4*spectrum Q b := by
  unfold fareyPairs spectrum
  rw [sum_biUnion,mul_sum]
  · refine sum_le_sum fun q hq => ?_
    rw [sum_image (by intro i _ j _ he; exact (Prod.mk.inj he).2)]
    simp only [amp,fareyFraction,norm_mul,mul_pow,← mul_sum]
    rw [mul_left_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
      (response_power q h (mem_Icc.mp hq).1)
  · intro q _ r _ hqr
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,e⟩ := mem_image.mp hy
    exact hqr (Prod.mk.inj e).1.symm

def signal (Q h : ℕ) (b : ℕ → ℂ) (n : ℕ) :=
  ∑ p ∈ fareyPairs Q, amp b h p * e (fareyFraction p*n)
def cut (X Q h : ℕ) (b : ℕ → ℂ) (n : ℕ) :=
  if X < n then (signal Q h b n).re else 0

set_option maxHeartbeats 800000 in
theorem large_cut (N X Q h : ℕ) (b : ℕ → ℂ) (hq : 1 ≤ Q) :
    power2 (cut X Q h b) N ≤ ((N:ℝ)+Q^2)* (4*spectrum Q b) := by
  let c := fun p : ℕ × ℕ => fun n : ℕ => e (fareyFraction p*n)
  have s (a : ℕ → ℂ) := analytic_large_sieve_add_inv (fareyPairs Q) fareyFraction
    (wellSpacedModOne_fareyPairs hq) a 0 N
  simp only [inv_inv,Nat.zero_add] at s
  simp only [trigPoly,Nat.zero_add] at s
  have z := (duality_iff (Ioc 0 N) (fareyPairs Q) c
    (show 0 ≤ (N:ℝ)+(Q:ℝ)^2 by positivity)).mp s (amp b h)
  apply le_trans _ (z.trans (mul_le_mul_of_nonneg_left (amp_power Q h b) (by positivity)))
  unfold power2
  rw [show range (N+1) = insert 0 (Ioc 0 N) by ext; simp,sum_insert (by simp)]
  simp only [show cut X Q h b 0 = 0 by simp [cut],zero_pow (by decide : 2 ≠ 0),zero_add]
  refine sum_le_sum fun i hi => ?_
  change cut X Q h b i ^2 ≤ ‖signal Q h b i‖^2
  unfold cut; split
  · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  · simp

end
end TriangleSpectrum
#print axioms TriangleSpectrum.large_cut
