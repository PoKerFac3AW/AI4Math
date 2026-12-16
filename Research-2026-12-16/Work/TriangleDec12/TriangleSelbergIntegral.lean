import TriangleOneInput
open Finset BlueCenteredPhysical MeasureTheory
namespace TriangleSharp
noncomputable section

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

theorem from_integral (C : ℝ) (s : SelbergInput C) : Jbound C := by
  intro M h hh hm
  rw [← integral_J]; exact s M h hh hm

theorem haar_integral : ∃ D : ℝ, 0 ≤ D ∧ ∀ (N X L : ℕ) (C : ℝ),
    3 ≤ N → 0 ≤ C → (1+Real.log N)^2*X ≤ N → SelbergInput C →
    |tri N raw raw - ∑ k ∈ range L, primeHBand N X (2^k)| ≤
      12*N*Real.log N + 7*(32*C)*N^2/(2:ℝ)^L + (24*(32*C)+16*D)*(L+1:ℝ)*N*(1+Real.log N) := by
  obtain ⟨D,hd,t⟩ := haar_target
  refine ⟨D,hd,?_⟩
  intro N X L C hn hc scale s
  have h1 : 1 ≤ 1+Real.log N := by linarith [log_lower N (by omega)]
  have hx : X ≤ N := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ h1 (n:=2)) (Nat.cast_nonneg (α:=ℝ) X)
    rw [one_mul] at this
    exact_mod_cast this.trans scale
  have j := from_integral C s
  apply t N X L _ _ hn h1 (by positivity) scale (J_window N X (by omega) hx C hc j)
    (J_window N N (by omega) le_rfl C hc j)
  intro m hm
  apply (from_J C hc j (m+1)).trans
  have a : ((m+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show m+1 ≤ 2*N by omega)
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2) hc]
end
end TriangleSharp
#print axioms TriangleSharp.haar_integral
