import TriangleOddBridge
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def residual (N H R G k : ℕ) (F : Finset (ℕ × ℕ)) :=
  primePart N H R G F + ∑ j ∈ range k, band N (2^j*H)

theorem odd_target : ∃ K : ℝ, 0 ≤ K ∧ ∀ (N H T R G k : ℕ) (F : Finset (ℕ × ℕ)),
    2 ≤ T → 0 < H → H ≤ N → N+H ≤ T → (R:ℝ) ≤ Real.sqrt T → (H:ℝ) ≤ Real.sqrt T →
    (∀ s ∈ F, 0 < s.1+s.2) → H*(F.card*(2*G+1)) ≤ T → N ≤ 2^k*H →
    |tri N raw raw - residual N H R G k F| ≤ K*T*(1+Real.log T)^2 +
      energy raw (N+2^k*H) (N+2^k*H) / (2*(↑(2^k*H : ℕ):ℝ)) := by
  obtain ⟨C,hc,h⟩ := paired_transfer
  refine ⟨C+5,by positivity,?_⟩
  intro N H T R G k F ht hh hn hu hr hs hf size hk
  have a := h N H T R G F (by omega) hh hn hu hr hs hf size
  have b := correction N H T R G F ht hh hn hu
  rw [cascade N H k] at b
  have c := coarse N _ hk
  have d : 5*(T:ℝ)*Real.log T ≤ 5*T*(1+Real.log T)^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Real.log T + 1/2)]) (by positivity)
  unfold residual
  rw [abs_le]
  obtain ⟨a1,a2⟩ := abs_le.mp a
  obtain ⟨b1,b2⟩ := abs_le.mp b
  obtain ⟨c1,c2⟩ := abs_le.mp c
  constructor <;> linarith

lemma coarse_psi (M : ℕ) : energy raw M M =
    ∑ i ∈ range (M+1), (Chebyshev.psi i - (i:ℝ))^2 := by
  unfold energy
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have e : (Icc 1 M).filter (fun a => a ≤ i ∧ i < a+M) = Ioc 0 i := by
    ext; simp; omega
  rw [win,← sum_filter,e,Chebyshev.psi,Nat.floor_natCast]
  simp [raw,sum_sub_distrib]

end
end TriangleSharp
#print axioms TriangleSharp.odd_target
#print axioms TriangleSharp.coarse_psi
