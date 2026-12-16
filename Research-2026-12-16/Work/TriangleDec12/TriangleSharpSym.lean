import TriangleSharpPrime
open Finset ArithmeticFunction
namespace TriangleSharp
noncomputable section

def oddPrime (N H R G : ℕ) (F : Finset (ℕ × ℕ)) :=
  ∑ i ∈ range H, (primeFar R (N-H+i+1) G F - primeFar R (N+i+1) G F)

theorem symmetric : ∃ K : ℝ, 0 ≤ K ∧ ∀ (N H T R G : ℕ) (F : Finset (ℕ × ℕ)),
    1 ≤ T → H ≤ N → N+H ≤ T → (R:ℝ) ≤ Real.sqrt T → (H:ℝ) ≤ Real.sqrt T →
    (∀ s ∈ F, 0 < s.1+s.2) → H*(F.card*(2*G+1)) ≤ T →
    |2*tri N raw raw - tri (N-H) raw raw - tri (N+H) raw raw - oddPrime N H R G F| ≤ K*T*(1+Real.log T)^2 := by
  obtain ⟨C,hc,h⟩ := loss_mass
  refine ⟨4*(C+7)+5,by positivity,?_⟩
  intro N H T R G F ht hn hT hr hh hf size
  let L := 1+Real.log T
  let D : ℝ := ((F.card*(2*G+1):ℕ):ℝ)
  have l : 1 ≤ L := by unfold L; linarith [Real.log_nonneg (by exact_mod_cast ht : (1:ℝ) ≤ T)]
  have l0 : 0 ≤ L := by linarith
  have mass : (∑ a ∈ Ioc 0 T, loss R a) ≤ (C+7)*Real.sqrt T := by apply (h T R).trans; rw [add_mul]; gcongr
  have per (m : ℕ) (hm : m ≤ T) :
      |line raw m - primeFar R m G F + linearPart R m| ≤ 2*L*((C+7)*Real.sqrt T)+D*L^2 := by
    have a := (line_error m T R hm ht).trans (mul_le_mul_of_nonneg_left mass (by change 0 ≤ 2*L; positivity))
    have b := prime_near T R m G F hf ht hm
    rw [line_split] at b
    rw [show line raw m - primeFar R m G F + linearPart R m =
        line raw m - line (core R) m + (line (core R) m + linearPart R m - primeFar R m G F) by ring]
    exact (abs_add_le _ _).trans (add_le_add a b)
  have pair (m : ℕ) (hm : 1 ≤ m) (hu : m+H ≤ T) :
      |line raw m - line raw (m+H) - (primeFar R m G F - primeFar R (m+H) G F)| ≤
      2*(2*L*((C+7)*Real.sqrt T)+D*L^2)+3*(H:ℝ)*L := by
    have a := abs_le.mp (per m (by omega))
    have b := abs_le.mp (per (m+H) hu)
    have c := linear_gap R m (m+H) T hm (by omega) hu
    rw [Nat.add_sub_cancel_left] at c
    change |linearPart R (m+H) - linearPart R m| ≤ 3*(H:ℝ)*L at c
    obtain ⟨u,v⟩ := abs_le.mp c
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have e1 := edge_eq N H hn
  have e2 := edge_eq (N+H) H (by omega)
  rw [Nat.add_sub_cancel,TrianglePrimitive.range_row] at e2
  have e3 : tri N raw raw - tri (N-H) raw raw = ∑ i ∈ range H, line raw (N-H+i+1) := by
    rw [e1,← TrianglePrimitive.range_row, Nat.sub_add_cancel hn]
  rw [show 2*tri N raw raw - tri (N-H) raw raw - tri (N+H) raw raw =
    (tri N raw raw-tri (N-H) raw raw)-(tri (N+H) raw raw-tri N raw raw) by ring,e3,e2,oddPrime,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range H, (2*(2*L*((C+7)*Real.sqrt T)+D*L^2)+3*(H:ℝ)*L) := by
      refine sum_le_sum fun i hi => ?_
      have := mem_range.mp hi
      have z := pair (N-H+i+1) (by omega) (by omega)
      rw [show N-H+i+1+H=N+i+1 by omega] at z
      exact z
    _ = 4*(C+7)*((H:ℝ)*Real.sqrt T)*L + 2*(H*D)*L^2 + 3*(H*H:ℝ)*L := by rw [sum_const,card_range,nsmul_eq_mul]; ring
    _ ≤ 4*(C+7)*(T:ℝ)*L^2 + 2*T*L^2 + 3*T*L^2 := by
      have h1 : (H:ℝ)*Real.sqrt T ≤ T := (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt (by positivity)).le
      have h2 : (H:ℝ)*H ≤ T := (mul_le_mul_of_nonneg_left hh (by positivity)).trans h1
      have h3 : (H:ℝ)*D ≤ T := by unfold D; exact_mod_cast size
      have h4 : L ≤ L^2 := by nlinarith
      gcongr
    _ = _ := by unfold L; ring
end
end TriangleSharp
#print axioms TriangleSharp.symmetric

namespace TriangleSharp
noncomputable section

def pairedMean (N H R G : ℕ) (F : Finset (ℕ × ℕ)) :=
  (∑ i ∈ range H, (tri (N-i) raw raw + tri (N+i) raw raw + oddPrime N i R G F))/(2*H)

theorem paired_transfer : ∃ K : ℝ, 0 ≤ K ∧ ∀ (N H T R G : ℕ) (F : Finset (ℕ × ℕ)),
    1 ≤ T → 0 < H → H ≤ N → N+H ≤ T → (R:ℝ) ≤ Real.sqrt T → (H:ℝ) ≤ Real.sqrt T →
    (∀ s ∈ F, 0 < s.1+s.2) → H*(F.card*(2*G+1)) ≤ T →
    |tri N raw raw - pairedMean N H R G F| ≤ K*T*(1+Real.log T)^2 := by
  obtain ⟨C,hc,h⟩ := symmetric
  refine ⟨C/2,by positivity,?_⟩
  intro N H T R G F ht h0 hn hT hr hh hf size
  have hp : (0:ℝ) < H := by exact_mod_cast h0
  have e : tri N raw raw - pairedMean N H R G F =
      (∑ i ∈ range H, (2*tri N raw raw-tri (N-i) raw raw-tri (N+i) raw raw-oddPrime N i R G F))/(2*H) := by
    unfold pairedMean
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp; ring
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*H),div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range H, C*T*(1+Real.log T)^2 := by
      refine sum_le_sum fun i hi => ?_
      have hi' := (mem_range.mp hi).le
      exact h N i T R G F ht (by omega) (by omega) hr ((Nat.cast_le.mpr hi').trans hh) hf ((Nat.mul_le_mul_right _ hi').trans size)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
end
end TriangleSharp
#print axioms TriangleSharp.paired_transfer
