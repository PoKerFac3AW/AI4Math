import BlueLorentz
open MeasureTheory Real Finset BlueDyadicAverage BlueDyadicCubic BlueExplicitMatrix
namespace BlueLorentz
noncomputable section
set_option maxHeartbeats 1200000

lemma G_squares (s : Finset ℕ) (x : ℕ → ℝ) (y : ℝ) :
    G s x y = (∑ i ∈ s, Real.cos (y*x i))^2 + (∑ i ∈ s, Real.sin (y*x i))^2 := by
  simp only [G, BlueMicroPairs.form, one_mul, mul_sub, Real.cos_sub,
    sum_add_distrib, sq, sum_mul_sum]

lemma shell_G (s b : Finset ℕ) (hb : Disjoint b s) (x : ℕ → ℝ) (y : ℝ) :
    G s x y ≤ 2*(G (b ∪ s) x y + G b x y) := by
  rw [G_squares,G_squares,G_squares,sum_union hb,sum_union hb]
  nlinarith [sq_nonneg (2*(∑ i ∈ b, Real.cos (y*x i)) + (∑ i ∈ s, Real.cos (y*x i))),
    sq_nonneg (2*(∑ i ∈ b, Real.sin (y*x i)) + (∑ i ∈ s, Real.sin (y*x i)))]

theorem shell_F (s b : Finset ℕ) (hb : Disjoint b s) (x : ℕ → ℝ) (u : ℝ) :
    F s x u ≤ 2*(F (b ∪ s) x u + F b x u) := by
  obtain ⟨hs,es⟩ := repr_energy s x u
  obtain ⟨hl,el⟩ := repr_energy b x u
  obtain ⟨hr,er⟩ := repr_energy (b ∪ s) x u
  rw [← es,← el,← er,← integral_add hr hl,← integral_const_mul]
  apply integral_mono hs ((hr.add hl).const_mul (2:ℝ))
  intro y
  change wt u y * _ ≤ 2 * (wt u y * _ + wt u y * _)
  rw [← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (shell_G s b hb x y) (Real.exp_pos _).le

/-- If cumulative Montgomery bounds have the shape K (U(j+1)+X)
at the two heights U=T and U=2T, the actual matrix component has
exactly the normalization used by BlueLayerCut. -/
theorem component_of_prefix (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (j t : ℕ)
    (ht : t ≤ j) (b : Finset ℕ) (hb : Disjoint b (s t)) (K : ℝ) (hk : 0 ≤ K)
    (hl : F b x ((j:ℝ)*Real.log 2) ≤ K*((2:ℝ)^t*((j:ℝ)+1)+(2:ℝ)^j))
    (hr : F (b ∪ s t) x ((j:ℝ)*Real.log 2) ≤ K*(2*(2:ℝ)^t*((j:ℝ)+1)+(2:ℝ)^j)) :
    component s x j t ≤ (6*Real.exp 4*K)*((j:ℝ)+1+(2:ℝ)^(j-t)) := by
  unfold component
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^t)]
  refine (window_le _ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((shell_F (s t) b hb x _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hr hl) (by norm_num))) (Real.exp_pos _).le).trans ?_
  rw [show (2:ℝ)^j = (2:ℝ)^(j-t)*(2:ℝ)^t by rw [← pow_add,Nat.sub_add_cancel ht]]
  have h : 0 ≤ Real.exp 4*K*(2:ℝ)^(j-t)*(2:ℝ)^t := by positivity
  linarith

#print axioms shell_F
#print axioms component_of_prefix
end
end BlueLorentz

