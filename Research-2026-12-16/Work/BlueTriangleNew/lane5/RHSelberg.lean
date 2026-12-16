import GlobalAdd
-- Definitions and integral discretization match the original TriangleSharp baseline.
open Finset MeasureTheory
namespace TriangleSharp
noncomputable section

def err (i : ℕ) := Chebyshev.psi i - (i:ℝ)
def Jbound (C : ℝ) : Prop := ∀ M h : ℕ, 0 < h → h ≤ M →
    (∑ j ∈ range M, (err (j+h)-err j)^2) ≤ C*M*h*(1+Real.log (M/h:ℝ))^2

def deltaPsi (h : ℕ) (x : ℝ) := (Chebyshev.psi (x+h) - Chebyshev.psi x - h)^2

def SelbergInput (C : ℝ) : Prop := ∀ M h : ℕ, 0 < h → h ≤ M →
    (∫ x in (0:ℝ)..M, deltaPsi h x) ≤ C*M*h*(1+Real.log (M/h:ℝ))^2

lemma delta_const (i h : ℕ) :
    Set.EqOn (deltaPsi h) (fun _ => (err (i+h)-err i)^2) (Set.uIoo (i:ℝ) (↑(i+1:ℕ):ℝ)) := by
  rw [Set.uIoo_of_le (by exact_mod_cast Nat.le_succ i)]
  intro x hx
  obtain ⟨hl,hr⟩ := hx
  push_cast at hr
  have a : ⌊x⌋₊ = i := Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) i] : 0 ≤ x) |>.mpr ⟨hl.le,hr⟩
  have b : ⌊x+(h:ℝ)⌋₊ = i+h := by
    rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) h] : 0 ≤ x+(h:ℝ))]
    push_cast; constructor <;> linarith
  simp only [deltaPsi,err,Chebyshev.psi,a,b,Nat.floor_natCast]
  push_cast; ring

theorem integral_J (M h : ℕ) :
    (∫ x in (0:ℝ)..M, deltaPsi h x) = ∑ i ∈ range M, (err (i+h)-err i)^2 := by
  have e := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun i : ℕ => (i:ℝ)) (μ:=volume) (n:=M) (f:=deltaPsi h)
    (fun i _ => (intervalIntegrable_const (c:=(err (i+h)-err i)^2)).congr_uIoo (delta_const i h).symm)
  rw [Nat.cast_zero] at e
  rw [← e]
  refine sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_congr_uIoo (delta_const i h),intervalIntegral.integral_const]
  simp


theorem RH_selbergInput (rh : RiemannHypothesis) : ∃ K : ℝ, 0 < K ∧ SelbergInput K := by
  obtain ⟨K,hk,allD⟩ := BlueGrid.RH_all_D rh
  refine ⟨K,hk,?_⟩
  intro M h hh hm
  rw [integral_J]
  have k := allD M h hh hm
  simp only [BlueGrid.D_eq] at k
  exact k

end
end TriangleSharp
#print axioms TriangleSharp.RH_selbergInput
