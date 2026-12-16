import Conjectures.Goldbach.GmSmoothedExplicitFormula
import BlueLogEdges
open GoldbachR581 GoldbachR581.Triangular BlueLogEdges Finset
namespace BlueGmExact
noncomputable section
set_option maxHeartbeats 1000000

def cut (X i h : ℕ) (u : ℝ) :=
  difference (Real.log ((i:ℝ)+u)) (delta X) (Real.log (((i-h:ℕ):ℝ)+u)) (delta X)

def principal : DirichletCharacter ℂ 1 := 1
lemma primitive : principal.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one

lemma uint (n : ℕ) : principal (n : ZMod 1) = 1 := by
  rw [Subsingleton.elim (n : ZMod 1) 1, map_one]

lemma value (X i h n : ℕ) (hi : i < 2*X) (hn : 1 ≤ n)
    (u : ℝ) (hu : 1/4 ≤ u) (hu' : u ≤ 3/4) :
    cut X i h u (Real.log n) = if n ∈ Ioc (i-h) i then 1 else 0 := by
  have hX : 0 < X := by omega
  have hi' : i-h < 2*X := by omega
  unfold cut difference
  by_cases h₁ : n ≤ i-h
  · rw [window_eq_one (BlueLogEdges.left X i n hi hn (by omega) u hu hu'),
      window_eq_one (BlueLogEdges.left X (i-h) n hi' hn h₁ u hu hu')]
    simp [show ¬ i-h < n by omega]
  by_cases h₂ : n ≤ i
  · rw [window_eq_one (BlueLogEdges.left X i n hi hn h₂ u hu hu'),
        window_eq_zero (delta_pos hX) (BlueLogEdges.right X (i-h) n hi' (by omega) u hu hu')]
    simp [h₂,show i-h<n by omega]
  · rw [window_eq_zero (delta_pos hX) (BlueLogEdges.right X i n hi (by omega) u hu hu'),
        window_eq_zero (delta_pos hX) (BlueLogEdges.right X (i-h) n hi' (by omega) u hu hu')]
    simp [h₂]

lemma arith (X i h : ℕ) (hi : i < 2*X) (u : ℝ) (hu : 1/4 ≤ u) (hu' : u ≤ 3/4) :
    mangoldtSum principal (cut X i h u) =
     ((Chebyshev.psi i - Chebyshev.psi ((i-h:ℕ):ℝ) : ℝ) : ℂ) := by
  have he : Chebyshev.psi i - Chebyshev.psi ((i-h:ℕ):ℝ) =
      ∑ n ∈ Ioc (i-h) i, ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast,Nat.floor_natCast]
    have hd : Disjoint (Ioc 0 (i-h)) (Ioc (i-h) i) := by
      apply disjoint_left.mpr
      intro n ha hb
      exact (not_lt_of_ge (mem_Ioc.mp ha).2) (mem_Ioc.mp hb).1
    have hh : Ioc 0 i = Ioc 0 (i-h) ∪ Ioc (i-h) i := by
      ext n; simp only [mem_union,mem_Ioc]; omega
    rw [hh,sum_union hd]; ring
  rw [he,Complex.ofReal_sum,mangoldtSum,tsum_eq_sum (s := Ioc (i-h) i)]
  · apply sum_congr rfl
    intro n hn
    have hn0 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
    simp [value X i h n hi hn0 u hu hu',hn]
  · intro n hn
    rcases n with _|n
    · simp
    · rw [value X i h (n+1) hi (by omega) u hu hu',ite_eq_right hn]; simp

def multiplier (X i h : ℕ) (u : ℝ) (z : ℂ) :=
  (Complex.exp ((Real.log ((i:ℝ)+u) : ℂ)*z) -
   Complex.exp ((Real.log (((i-h:ℕ):ℝ)+u) : ℂ)*z)) * Triangular.mellin (delta X) z / z

lemma transform (X i h : ℕ) (hx : 0 < X) (u : ℝ) (z : ℂ) (hz : z ≠ 0) :
    laplaceTransform (cut X i h u) z = multiplier X i h u z := by
  unfold cut multiplier
  rw [sub_mul]
  exact laplace_difference (delta_pos hx) (delta_pos hx) hz

lemma pole (X i h : ℕ) (hx : 0 < X) (hh : h ≤ i) (u : ℝ) (hu : 1/4 ≤ u) :
    laplaceTransform (cut X i h u) 1 = (h:ℂ) * Triangular.mellin (delta X) 1 := by
  rw [transform X i h hx u 1 one_ne_zero, multiplier, mul_one, mul_one, div_one,
    ← Complex.ofReal_exp,← Complex.ofReal_exp, Real.exp_log (by linarith [Nat.cast_nonneg (α := ℝ) i]),
    Real.exp_log (by linarith [Nat.cast_nonneg (α := ℝ) (i-h)]),Nat.cast_sub hh]
  push_cast
  ring

theorem exact_window (X i h : ℕ) (hi : i < 2*X) (hh : h < i)
    (u : ℝ) (hu : 1/4 ≤ u) (hu' : u ≤ 3/4) :
    ((BlueExactWindow.err i - BlueExactWindow.err ((i-h:ℕ):ℝ) : ℝ) : ℂ) =
      (h:ℂ) * (Triangular.mellin (delta X) 1 - 1) -
      (∑' n : ℕ, laplaceTransform (cut X i h u) (dirichletTrivialZero principal n)) -
      ∑' z : ℂ, dirichletCriticalZeroTerm principal (laplaceTransform (cut X i h u)) z := by
  have hx : 0 < X := by omega
  have hd := delta_pos hx
  let a := Real.log (((i-h:ℕ):ℝ)+u) - delta X
  let b := Real.log ((i:ℝ)+u) + delta X
  have hc : Real.log (((i-h:ℕ):ℝ)+u) ≤ Real.log ((i:ℝ)+u) :=
    Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (i-h)])
      (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le i h)) _)
  have ha : a ≤ min (Real.log ((i:ℝ)+u) - delta X) (Real.log (((i-h:ℕ):ℝ)+u) - delta X) :=
    le_min (by unfold a; linarith) le_rfl
  have hb : max (Real.log ((i:ℝ)+u) + delta X) (Real.log (((i-h:ℕ):ℝ)+u) + delta X) ≤ b :=
    max_le le_rfl (by unfold b; linarith)
  have hp : 0 < a := edge_pos X (i-h) (by omega) (by omega) u hu hu'
  have hcont : Continuous (cut X i h u) := continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := Real.log ((i:ℝ)+u))
      (c₀ := Real.log (((i-h:ℕ):ℝ)+u)) hd hd t).continuousAt
  have hg := mangoldtSum_eq_full_zero_sums_of_cubic primitive hcont
    (difference_tsupport hd hd ha hb) (by unfold a b; linarith)
    (laplace_difference_cubic_decay hd hd ha hb) hp
  rw [arith X i h hi u hu hu',ite_eq_left (by rfl : (1:ℕ)=1),pole X i h hx hh.le u hu] at hg
  unfold BlueExactWindow.err
  rw [show Chebyshev.psi i - (i:ℝ) - (Chebyshev.psi ((i-h:ℕ):ℝ) - ((i-h:ℕ):ℝ)) =
     (Chebyshev.psi i - Chebyshev.psi ((i-h:ℕ):ℝ)) - h by rw [Nat.cast_sub hh.le]; ring,
     Complex.ofReal_sub, hg, Complex.ofReal_natCast]
  ring

end
end BlueGmExact
#print axioms BlueGmExact.exact_window
#print axioms BlueGmExact.transform
