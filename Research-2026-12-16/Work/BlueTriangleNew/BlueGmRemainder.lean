import BlueGmZeta
open GoldbachR581 GoldbachR581.Triangular BlueLogEdges BlueGmExact BlueGmZeta MeasureTheory
namespace BlueGmRemainder
noncomputable section
set_option maxHeartbeats 1200000

lemma smooth_one (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1) :
    ‖Triangular.mellin d 1 - 1‖ ≤ 2*d := by
  let v := (Real.exp (d/2)-Real.exp (-(d/2)))/d
  have hv : |v-1| ≤ d/2 := by
    have h₁ := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=d/2) (abs_le.mpr (by constructor <;> linarith)))
    have h₂ := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=-(d/2)) (abs_le.mpr (by constructor <;> linarith)))
    unfold v
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hd]; nlinarith [h₁.1,h₂.2]
    · rw [sub_le_iff_le_add,div_le_iff₀ hd]; nlinarith [h₁.2,h₂.1]
  have he : Triangular.mellin d 1 - 1 = ((v^2-1:ℝ):ℂ) := by
    unfold Triangular.mellin v
    simp only [mul_one,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one,
      Complex.ofReal_div,Complex.ofReal_exp]
  rw [he,Complex.norm_real,Real.norm_eq_abs,show v^2-1=(v-1)*(v+1) by ring,abs_mul]
  have hu : |v+1| ≤ 3 := abs_le.mpr (by constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2])
  exact (mul_le_mul hv hu (abs_nonneg _) (by positivity)).trans (by linarith)

lemma pole_cost (X i h : ℕ) (hi : i < 2*X) (hh : h < i) :
    ‖(h:ℂ)*(Triangular.mellin (delta X) 1 - 1)‖ ≤ 1/4 := by
  have hx : 0 < X := by omega
  have hr : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hd : delta X ≤ 1 := by unfold delta; rw [div_le_iff₀ (by positivity)]; linarith
  rw [norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (smooth_one _ (delta_pos hx) hd) (Nat.cast_nonneg h)).trans ?_
  have ht : (h:ℝ) < 2*X := by exact_mod_cast (show h < 2*X by omega)
  unfold delta
  field_simp
  linarith

lemma triv_cost (X i h : ℕ) (hi : i < 2*X) (hh : h < i) (u : ℝ) (hu : 1/4 ≤ u)
    (n : ℕ) : ‖triv X i h u n‖ ≤ Real.exp (n * (-(1:ℝ)/4)) := by
  have hx : 0 < X := by omega
  have hr : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hd : delta X ≤ 1/16 := by unfold delta; rw [div_le_iff₀ (by positivity)]; linarith
  have hb (l : ℕ) (hl : 1 ≤ l) : 1/8 ≤ Real.log ((l:ℝ)+u) - delta X := by
    have h₁ : (1:ℝ) ≤ l := by exact_mod_cast hl
    have h₂ := Real.log_le_log (by norm_num : (0:ℝ)< 5/4) (show 5/4 ≤ (l:ℝ)+u by linarith)
    have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)< (5/4)⁻¹)
    rw [Real.log_inv] at h₃
    linarith
  have hcut (t : ℝ) (ht : t ≤ 1/8) : cut X i h u t = 0 := by
    unfold cut difference
    rw [window_eq_one (by linarith [hb i (by omega)]),
      window_eq_one (by linarith [hb (i-h) (by omega)]),sub_self]
  let a := -(2*((n:ℝ)+1))
  have ha : a < 0 := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) n]
  let g := (Set.Ioi (1/8:ℝ)).indicator (fun t => Real.exp (a*t))
  have hg : Integrable g := (integrableOn_exp_mul_Ioi ha _).integrable_indicator measurableSet_Ioi
  rw [← trivial_eq X i h hx u n,laplaceTransform]
  refine (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall ?_)).trans ?_
  · intro t
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    by_cases ht : 1/8 < t
    · rw [show g t = Real.exp (a*t) from Set.indicator_of_mem ht _]
      have hq : (dirichletTrivialZero principal n * (t:ℂ)).re = a*t := by
        simp [a,dirichletTrivialZero, Complex.mul_re]
      rw [hq]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (norm_difference_le_one (delta_pos hx) (delta_pos hx) t)
    · rw [hcut t (le_of_not_gt ht),norm_zero,zero_mul]
      exact le_of_eq (Set.indicator_of_notMem (show t ∉ Set.Ioi (1/8:ℝ) from ht) _).symm
  · unfold g
    rw [integral_indicator measurableSet_Ioi,integral_exp_mul_Ioi ha]
    rw [neg_div,← div_neg]
    refine (div_le_self (Real.exp_pos _).le (by unfold a; linarith [Nat.cast_nonneg (α := ℝ) n])).trans ?_
    exact Real.exp_le_exp.mpr (by unfold a; linarith)

theorem sharp (X i h : ℕ) (hi : i < 2*X) (hh : h < i)
    (u : ℝ) (hu : 1/4 ≤ u) (hu' : u ≤ 3/4) :
    ‖((BlueExactWindow.err i - BlueExactWindow.err ((i-h:ℕ):ℝ) : ℝ) : ℂ) +
      ∑' z : ℂ, term X i h u z‖ ≤ 21/4 := by
  obtain ⟨ht,_,he⟩ := formula X i h hi hh u hu hu'
  rw [he,sub_add_cancel]
  refine (norm_sub_le _ _).trans ((add_le_add (pole_cost X i h hi hh)
    (norm_tsum_le_tsum_norm ht)).trans ?_)
  have hge : Summable (fun n : ℕ => (4/5:ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum := ht.tsum_le_tsum (fun n => (triv_cost X i h hi hh u hu n).trans
    (show Real.exp (n * (-(1:ℝ)/4)) ≤ (4/5:ℝ)^n by
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_pos _).le _ n
      rw [neg_div, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (1/4)])) hge
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)] at hsum
  linarith

end
end BlueGmRemainder
#print axioms BlueGmRemainder.triv_cost
#print axioms BlueGmRemainder.sharp

