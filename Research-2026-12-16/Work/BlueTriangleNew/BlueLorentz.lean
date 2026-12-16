import BlueExplicitMatrix
open MeasureTheory Set Real
namespace BlueLorentz
noncomputable section
set_option maxHeartbeats 1200000

def k (d y : ℝ) : ℂ := Complex.exp ((-2 : ℂ) * (|y|:ℝ) + ((d*y:ℝ):ℂ) * Complex.I)

lemma identity (d : ℝ) : Integrable (k d) ∧
    (∫ y : ℝ, k d y) = ((4/(4+d^2):ℝ):ℂ) := by
  let a := (-2 : ℂ) + d*Complex.I
  let b := (2 : ℂ) + d*Complex.I
  have ha : a.re < 0 := by simp [a]
  have hb : 0 < b.re := by simp [b]
  have e1 : EqOn (fun y : ℝ => Complex.exp (a*y)) (k d) (Ioi 0) := by
    intro y hy
    unfold k a
    rw [abs_of_pos (mem_Ioi.mp hy)]
    push_cast; congr 1; ring
  have e2 : EqOn (fun y : ℝ => Complex.exp (b*y)) (k d) (Iic 0) := by
    intro y hy
    unfold k b
    rw [abs_of_nonpos (mem_Iic.mp hy)]
    push_cast; congr 1; ring
  have hi := (integrableOn_exp_mul_complex_Ioi ha 0).congr_fun e1 measurableSet_Ioi
  have hj := (integrableOn_exp_mul_complex_Iic hb 0).congr_fun e2 measurableSet_Iic
  have hk := hj.union hi
  rw [Iic_union_Ioi,integrableOn_univ] at hk
  refine ⟨hk,?_⟩
  rw [← integral_add_compl measurableSet_Ioi hk, compl_Ioi,
    ← setIntegral_congr_fun measurableSet_Ioi e1,← setIntegral_congr_fun measurableSet_Iic e2,
    integral_exp_mul_complex_Ioi ha,integral_exp_mul_complex_Iic hb]
  have ha0 : a ≠ 0 := by intro he; rw [he] at ha; simp at ha
  have hb0 : b ≠ 0 := by intro he; rw [he] at hb; simp at hb
  have h4 : (4:ℂ)+(d:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : (4:ℝ)+d^2 ≠ 0)
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  field_simp
  unfold a b
  ring_nf
  simp [Complex.I_sq]
  ring

def term (u d y : ℝ) := Real.exp (-2*|y|) * Real.cos ((y+u)*d)
lemma term_id (u d : ℝ) : Integrable (term u d) ∧
    (∫ y, term u d y) = 4/(4+d^2)*Real.cos (u*d) := by
  let c := Complex.exp (((u*d:ℝ):ℂ)*Complex.I)
  have hh : term u d = fun y => RCLike.re (k d y*c) := by
    ext y
    unfold term k c
    rw [← Complex.exp_add, RCLike.re_to_complex,Complex.exp_re]
    simp
    <;> ring_nf
  obtain ⟨h1,h2⟩ := identity d
  rw [hh]
  refine ⟨(h1.mul_const c).re,?_⟩
  rw [integral_re (h1.mul_const c),integral_mul_const,h2,RCLike.re_to_complex]
  rw [Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im]
  simp [c,Complex.exp_re]

open BlueDyadicAverage BlueDyadicCubic
def F (s : Finset ℕ) (x : ℕ → ℝ) (u : ℝ) :=
   ∑ i ∈ s, ∑ k ∈ s, 4/(4+(x i-x k)^2)*Real.cos (u*(x i-x k))

def wt (u y : ℝ) := Real.exp (-2*|y-u|)

theorem repr_energy (s : Finset ℕ) (x : ℕ → ℝ) (u : ℝ) :
    Integrable (fun y => wt u y * G s x y) ∧ (∫ y, wt u y * G s x y) = F s x u := by
  let f := fun y => Real.exp (-2*|y|) * G s x (y+u)
  have eq : (fun y => wt u y * G s x y) = fun y => f (y-u) := by
    ext y; simp [f,wt]
  have hf : f = fun y => ∑ i ∈ s, ∑ k ∈ s, term u (x i-x k) y := by
    ext y; simp only [f,G,BlueMicroPairs.form,one_mul,Finset.mul_sum, term]
  have hi : Integrable f := by
    rw [hf]
    exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => (term_id _ _).1
  rw [eq]
  refine ⟨hi.comp_sub_right _, ?_⟩
  rw [integral_sub_right_eq_self f, hf, integral_finsetSum _ (fun _ _ =>
    integrable_finsetSum _ fun _ _ => (term_id _ _).1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun _ _ => (term_id _ _).1)]
  exact Finset.sum_congr rfl fun _ _ => (term_id _ _).2

theorem window_le (s : Finset ℕ) (x : ℕ → ℝ) (j : ℕ) :
    W s x j ≤ Real.exp 4 * F s x ((j:ℝ)*Real.log 2) := by
  let u := (j:ℝ)*Real.log 2
  obtain ⟨hi,hF⟩ := repr_energy s x u
  rw [← hF, ← integral_const_mul]
  have h := hi.const_mul (Real.exp 4)
  refine le_trans ?_ (setIntegral_le_integral (s := window j) h
    (Filter.Eventually.of_forall fun y => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (G_nonneg _ _ _))))
  apply setIntegral_mono_on ((G_cont _ _).integrableOn_Icc) h.integrableOn measurableSet_Icc
  intro y hy
  have ha : |y-u| ≤ 2 := by
    change u-2 ≤ y ∧ y ≤ u+2 at hy
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← mul_assoc,wt,← Real.exp_add]
  exact le_mul_of_one_le_left (G_nonneg _ _ _) (Real.one_le_exp_iff.mpr (by linarith))

#print axioms window_le
end
end BlueLorentz

