import Mathlib
open Finset MeasureTheory Complex
namespace BlueSignedHalf
noncomputable section
set_option maxHeartbeats 900000

def z (g : ℝ) : ℂ := 1/2+(g:ℂ)*I
def phase (N g : ℝ) : ℂ := exp ((Real.log N:ℂ)*(g:ℂ)*I)
def atom (b : ℂ) (N g u : ℝ) : ℂ :=
  phase N g * Gamma (z g) / Gamma (z g + b) * (u:ℂ)^(z g + b - 1)
def kernel (N g h : ℝ) : ℂ :=
  phase N (g+h) * Gamma (z g) * Gamma (z h) / Gamma (1+z g+z h)
def packet (b : ℂ) (N : ℝ) (s : Finset ℕ) (γ : ℕ → ℝ) (u : ℝ) :=
  ∑ n ∈ s, atom b N (γ n) u

lemma formula (b : ℂ) (N g h u : ℝ) :
    atom b N g u * atom (1-b) N h (1-u) =
      ((phase N g * Gamma (z g) / Gamma (z g + b)) *
       (phase N h * Gamma (z h) / Gamma (z h + (1-b)))) *
      ((u:ℂ)^(z g+b-1) * (1-(u:ℂ))^(z h+(1-b)-1)) := by
  unfold atom
  rw [ofReal_sub, ofReal_one]
  ring

lemma conv (b : ℂ) (hb : -(1/2:ℝ) < b.re) (hu : b.re < 3/2) (N g h : ℝ) :
    IntervalIntegrable (fun u => atom b N g u * atom (1-b) N h (1-u)) volume 0 1 := by
  simp_rw [formula]
  exact (betaIntegral_convergent (show 0 < (z g+b).re by norm_num [z];linarith)
    (show 0 < (z h+(1-b)).re by norm_num [z];linarith)).const_mul _

lemma pair (b : ℂ) (hb : -(1/2:ℝ) < b.re) (hu : b.re < 3/2) (N g h : ℝ) :
    (∫ u : ℝ in 0..1, atom b N g u * atom (1-b) N h (1-u)) = kernel N g h := by
  have hg : 0 < (z g+b).re := by norm_num [z]; linarith
  have hh : 0 < (z h+(1-b)).re := by norm_num [z]; linarith
  have hz : 0 < (1+z g+z h).re := by norm_num [z]
  have hp : phase N (g+h) = phase N g * phase N h := by
    unfold phase
    rw [← exp_add,ofReal_add]
    congr 1
    ring
  have he := Gamma_mul_Gamma_eq_betaIntegral hg hh
  rw [show z g + b + (z h + (1-b)) = 1+z g+z h by ring] at he
  have hm := Gamma_ne_zero_of_re_pos hz
  have hbeta := (eq_div_iff hm).mpr (by rw [mul_comm]; exact he.symm :
    betaIntegral (z g+b) (z h+(1-b)) * Gamma (1+z g+z h) =
    Gamma (z g+b) * Gamma (z h+(1-b)))
  simp_rw [formula]
  rw [intervalIntegral.integral_const_mul, ← betaIntegral, hbeta,kernel,hp]
  field_simp [Gamma_ne_zero_of_re_pos hg, Gamma_ne_zero_of_re_pos hh]

theorem dual (b : ℂ) (hb : -(1/2:ℝ) < b.re) (hu : b.re < 3/2) (N : ℝ)
    (s t : Finset ℕ) (γ : ℕ → ℝ) :
    (∫ u : ℝ in 0..1, packet b N s γ u * packet (1-b) N t γ (1-u)) =
      ∑ i ∈ s, ∑ k ∈ t, kernel N (γ i) (γ k) := by
  unfold packet
  simp_rw [sum_mul,mul_sum]
  have hi (i : ℕ) : IntervalIntegrable (fun u => ∑ k ∈ t,
      atom b N (γ i) u * atom (1-b) N (γ k) (1-u)) volume 0 1 := by
    convert IntervalIntegrable.sum t
      (f := fun k u => atom b N (γ i) u * atom (1-b) N (γ k) (1-u))
      (fun k _ => conv b hb hu N (γ i) (γ k)) using 1
    funext u
    erw [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum
    (f := fun k u => atom b N (γ i) u * atom (1-b) N (γ k) (1-u))
    (fun k _ => conv b hb hu N (γ i) (γ k))]
  exact sum_congr rfl (fun k _ => pair b hb hu N (γ i) (γ k))

theorem half (N : ℝ) (s : Finset ℕ) (γ : ℕ → ℝ) :
    (∫ u : ℝ in 0..1, packet (1/2) N s γ u * packet (1/2) N s γ (1-u)) =
      ∑ i ∈ s, ∑ k ∈ s, kernel N (γ i) (γ k) := by
  simpa only [show (1:ℂ)-1/2=1/2 by norm_num] using
    dual (1/2) (by norm_num) (by norm_num) N s s γ
end
end BlueSignedHalf
#print axioms BlueSignedHalf.dual
#print axioms BlueSignedHalf.half
