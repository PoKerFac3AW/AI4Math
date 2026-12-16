import BluePeriod
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def sqAmp (N q : ℕ) : ℝ := ((q:ℝ)*‖trueCoeff N q‖)^2

lemma wave_norm (N q r h A ℓ : ℕ) (hq : 0 < q) (hl : ℓ ≤ q*r) :
    (∑ i ∈ range ℓ, wave N q h (A+i)^2) ≤ 2*(h:ℝ)*r*sqAmp N q := by
  let f := fun i => wave N q h i ^ 2
  have eq : (∑ i ∈ range (q*r), f (A+i)) = ∑ i ∈ range (q*r), f i := by
    have u := sum_range_add f A (q*r)
    rw [Nat.add_comm A,sum_range_add] at u
    have per (i : ℕ) : f (q*r+i) = f i := by
      unfold f
      rw [Nat.add_comm (q*r),wave_period _ _ _ _ _ hq]
    simp_rw [per] at u
    linarith
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f:=fun i => f (A+i))
    (range_mono hl) (fun _ _ _ => sq_nonneg _))
  rw [eq]
  calc
    _ ≤ ∑ i ∈ range (q*r), ‖packet N q h i‖^2 := by
      refine sum_le_sum fun i _ => ?_
      unfold f wave
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    _ ≤ _ := by
      rw [packet_period_power _ _ _ _ hq]
      unfold sqAmp
      convert mul_le_mul_of_nonneg_left (packet_period_sum N q h hq) (Nat.cast_nonneg (α:=ℝ) r) using 1
      ring

lemma stripe_add (f g : ℕ → ℝ) (A B u v : ℕ) :
    stripe f g A B (u+v) = stripe f g A (B+v) u + stripe f g (A+u) B v := by
  unfold stripe
  rw [sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [show B+(u+v-1-i)=B+v+(u-1-i) by have := mem_range.mp hi; omega]
  · refine sum_congr rfl fun i hi => ?_
    rw [show A+(u+i)=A+u+i by omega,show u+v-1-(u+i)=v-1-i by omega]

theorem stripe_bound (N q r h A B ℓ : ℕ) (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r) :
    |stripe (wave N q h) (wave N r h) A B ℓ| ≤
      h * Real.sqrt ((q:ℝ)*r) * (sqAmp N q + sqAmp N r) := by
  induction ℓ using Nat.strong_induction_on generalizing A with
  | ind ℓ ih =>
    by_cases hl : ℓ ≤ q*r
    · have e := sum_mul_sq_le_sq_mul_sq (range ℓ) (fun i => wave N q h (A+i))
        (fun i => wave N r h (B+(ℓ-1-i)))
      have e' := sum_range_reflect (fun j => wave N r h (B+j)^2) ℓ
      rw [e'] at e
      have u := e.trans (mul_le_mul (wave_norm N q r h A ℓ hq hl)
        (wave_norm N r q h B ℓ hr (by rwa [Nat.mul_comm]))
        (by positivity) (by unfold sqAmp; positivity))
      apply le_of_sq_le_sq _ (by unfold sqAmp; positivity)
      rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      unfold stripe
      linarith [mul_nonneg (show 0 ≤ (h:ℝ)^2*q*r by positivity)
        (sq_nonneg (sqAmp N q - sqAmp N r))]
    · have hpos : 0 < q*r := by positivity
      rw [show ℓ=q*r+(ℓ-q*r) by omega,stripe_add,stripe_zero _ _ _ _ _ _ hq hr hne,zero_add]
      exact ih (ℓ-q*r) (by omega) (A+q*r)

theorem clipped_stripe (N X q r h M : ℕ) :
    cv (clippedPacket N X q h) (clippedPacket N X r h) M =
      stripe (wave N q h) (wave N r h) (X+1) (X+1) (M-X-(X+1)) := by
  unfold cv stripe
  have sub : Ico (X+1) (M-X) ⊆ range (M+1) := fun i hi =>
    mem_range.mpr (by have := mem_Ico.mp hi; omega)
  rw [← sum_subset sub (fun i hi ho => by
    simp only [mem_Ico] at ho
    unfold clippedPacket
    split_ifs <;> first | ring1 | omega),sum_Ico_eq_sum_range]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  unfold clippedPacket wave
  rw [ite_eq_left (by omega : X < X+1+i),ite_eq_left (by omega : X < M-(X+1+i)),
    show M-(X+1+i) = X+1+(M-X-(X+1)-1-i) by omega]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.stripe_bound
#print axioms TriangleSpectrum.clipped_stripe
