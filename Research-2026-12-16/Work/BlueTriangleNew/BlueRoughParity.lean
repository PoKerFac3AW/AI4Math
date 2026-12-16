import Mathlib
open Finset
namespace BlueRoughParity
noncomputable section

theorem mask_loss (S : Finset ℕ) (hs : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, (1-1/(p:ℝ))) * (∏ p ∈ S, (1+1/(p:ℝ))) ≤ 1 := by
  rw [← prod_mul_distrib]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp]
    have h : (2:ℝ) ≤ p := by exact_mod_cast hs p (mem_insert_self _ _)
    have he : 1/(p:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith)
    have h0 : 0 ≤ (1-1/(p:ℝ))*(1+1/(p:ℝ)) :=
      mul_nonneg (sub_nonneg.mpr he) (by positivity)
    refine (mul_le_mul_of_nonneg_left (ih (fun q hq => hs q (mem_insert_of_mem hq))) h0).trans ?_
    nlinarith [sq_nonneg (1/(p:ℝ))]

theorem coeff_bound (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (hc : Nat.Coprime q r) (a C : ℝ) (hC : 0 ≤ C)
    (ha : |a| ≤ C / (q * (r.totient:ℝ))) :
    |a| ≤ C / ((q*r).totient : ℝ) := by
  rw [Nat.totient_mul hc, Nat.cast_mul]
  refine ha.trans (div_le_div_of_nonneg_left hC ?_ ?_)
  · have h1 := Nat.totient_pos.mpr hq
    have h2 := Nat.totient_pos.mpr hr
    positivity
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) (by positivity)

theorem local_factor (p : ℝ) (h : 2 ≤ p) :
    (p/(p-1))^2 ≤ 1+6/p := by
  have hp : 0 < p := by linarith
  have hm : 0 < p-1 := by linarith
  field_simp
  nlinarith [sq_nonneg (p-2)]

theorem coprime_square (r a P : ℕ) :
    Nat.Coprime (r^2*a) P ↔ Nat.Coprime r P ∧ Nat.Coprime a P := by
  rw [sq, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
  tauto

def energy {I : Type*} (s : Finset I) (w a : I → ℝ) := ∑ i ∈ s, w i * (a i)^2

theorem mixed {I : Type*} (s : Finset I) (w a b : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i * b i) ^ 2 ≤ energy s w a * energy s w b := by
  let x := fun i => Real.sqrt (w i) * a i
  let y := fun i => Real.sqrt (w i) * b i
  have h := sum_mul_sq_le_sq_mul_sq s x y
  have e (c : I → ℝ) : (∑ i ∈ s, (Real.sqrt (w i)*c i)^2) = energy s w c := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have f : (∑ i ∈ s, x i * y i) = ∑ i ∈ s, w i*a i*b i := by
    apply sum_congr rfl
    intro i hi
    unfold x y
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i hi)]
    ring
  rw [f, e a, e b] at h
  simpa using h

theorem cancellation {I : Type*} (s : Finset I) (w a b : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ((∑ i ∈ s, w i*a i*b i) + energy s w a)^2 ≤
      energy s w a * energy s w (fun i => a i + b i) := by
  have h := mixed s w a (fun i => a i+b i) hw
  have he : (∑ i ∈ s, w i*a i*b i) + energy s w a =
      ∑ i ∈ s, w i*a i*(a i+b i) := by
    unfold energy
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [he]
  simpa using h

#print axioms mask_loss
#print axioms coeff_bound
#print axioms local_factor
#print axioms coprime_square
#print axioms cancellation
end
end BlueRoughParity

