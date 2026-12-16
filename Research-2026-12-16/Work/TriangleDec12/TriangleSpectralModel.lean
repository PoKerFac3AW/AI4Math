import TriangleSpectralCut
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp
namespace TriangleSpectrum
noncomputable section

def approxW (Q : ℕ) (b : ℕ → ℂ) (n : ℕ) :=
  (∑ p ∈ fareyPairs Q, b p.1 * e (fareyFraction p*n)).re

lemma phasor (θ : ℝ) (h n : ℕ) (hn : 2*h ≤ n) :
    response θ h * e (θ*n) =
    ∑ d ∈ range h, (e (θ*↑(n-d:ℕ)) - e (θ*↑(n-h-d:ℕ))) := by
  unfold response block
  rw [star_mul,star_sub,star_one,star_sum,mul_comm (1 - _),sum_mul,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have := mem_range.mp hd
  rw [← e_neg,← e_neg,Nat.cast_sub (show d ≤ n by omega),
    Nat.cast_sub (show d ≤ n-h by omega),Nat.cast_sub (show h ≤ n by omega),
    mul_sub,mul_one,sub_mul,← e_add,← e_add,← e_add]
  ring_nf

lemma model_window (Q h n : ℕ) (b : ℕ → ℂ) (hn : 2*h ≤ n) :
    (signal Q h b n).re =
      ∑ d ∈ range h, (approxW Q b (n-d) - approxW Q b (n-h-d)) := by
  unfold signal amp approxW
  simp only [Complex.re_sum,mul_assoc,phasor _ h n hn,mul_sum,mul_sub,Complex.sub_re]
  rw [sum_comm]
  simp only [sum_sub_distrib]

lemma box_offsets (f : ℕ → ℝ) (n h : ℕ) (hn : h ≤ n) :
    boxW f h n = ∑ d ∈ range h, f (n-d) := by
  unfold boxW BlueCenteredPhysical.win
  rw [← sum_filter]
  symm
  apply sum_bij (fun d _ => n-d)
  · intro d hd; simp only [mem_range,mem_filter,mem_Icc] at *; omega
  · intro d hd e he eq; simp only [mem_range] at *; omega
  · intro i hi; refine ⟨n-i,?_,?_⟩ <;> simp only [mem_filter,mem_Icc,mem_range] at * <;> omega
  · intros; rfl

theorem model_exact (Q h n : ℕ) (b : ℕ → ℂ) (hn : 2*h ≤ n) :
    haar raw h n - (signal Q h b n).re =
      haar (fun m => ArithmeticFunction.vonMangoldt m - approxW Q b m) h n := by
  rw [model_window Q h n b hn]
  unfold haar
  simp only [box_offsets _ n h (by omega),box_offsets _ (n-h) h (by omega),raw,sum_sub_distrib]
  ring

end
end TriangleSpectrum
#print axioms TriangleSpectrum.model_exact
