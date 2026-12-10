import PetrowYoungBlueMoment
import Mathlib.Analysis.MeanInequalities

open Finset Function
open scoped Classical
set_option maxHeartbeats 700000
namespace PetrowYoungAmplification
noncomputable section

/-- Collision multiplicity of the residue map on the chosen multiplier-interval pairs. -/
def mult {T X : Type*} [DecidableEq X] (s : Finset T) (φ : T → X) (x : X) : ℕ :=
  (s.filter fun t => φ t = x).card

/-- The precise Hölder/Cauchy inequality of Burgess shifting, with no real-power
exponents, including the endpoint r=1 and empty input. -/
theorem weighted_amplify {T X : Type*} [Fintype X] [DecidableEq X]
    (s : Finset T) (φ : T → X) (F : X → ℝ) (hF : ∀ x, 0 ≤ F x) {r : ℕ} (hr : 0<r) :
    (∑ t ∈ s, F (φ t))^(2*r) ≤
      (s.card:ℝ)^(2*(r-1)) * (∑ x, (mult s φ x : ℝ)^2) * (∑ x, F x^(2*r)) := by
  classical
  have h : (∑ t ∈ s, F (φ t))^r ≤
      (s.card:ℝ)^(r-1) * ∑ t ∈ s, F (φ t)^r := by
    have hp : (1:ℝ) ≤ r := by exact_mod_cast hr
    have h₁ := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s (f:=fun t => F (φ t)) hp
      (fun t _ => hF _)
    rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub (Nat.succ_le_of_lt hr)] at h₁
    simpa only [Real.rpow_natCast] using h₁
  have hfib : (∑ t ∈ s, F (φ t)^r) = ∑ x, (mult s φ x:ℝ)*F x^r := by
    symm
    calc
      _ = ∑ x : X, ∑ t ∈ s, if φ t = x then F x^r else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← Finset.sum_filter]
        simp [mult]
      _ = _ := by rw [sum_comm]; simp
  let S := ∑ t ∈ s, F (φ t)
  have h0 : 0≤S := sum_nonneg fun t _ => hF _
  have hh := pow_le_pow_left₀ (pow_nonneg h0 r) h 2
  rw [hfib,mul_pow] at hh
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun x => (mult s φ x:ℝ)) (fun x => F x^r)
  calc
    S^(2*r) = (S^r)^2 := by rw [← pow_mul,Nat.mul_comm]
    _ ≤ _ := hh
    _ ≤ ((s.card:ℝ)^(r-1))^2 * ((∑ x, (mult s φ x:ℝ)^2) * ∑ x, (F x^r)^2) :=
      mul_le_mul_of_nonneg_left cs (sq_nonneg _)
    _ = _ := by simp_rw [← pow_mul]; rw [Nat.mul_comm (r-1) 2,Nat.mul_comm r 2,mul_assoc]

open PetrowYoungMoment in
/-- Arithmetic amplification of the proved p² moment; no assumption about
spacing, injectivity, distinctness of the chosen multiplier-interval pairs,
or their distribution. Their exact collision energy is retained. -/
theorem prime_square_amplified {T : Type*} {p B r : ℕ} [Fact p.Prime] [NeZero (p^2)]
    (s : Finset T) (a : T → (ZMod (p^2))ˣ) (n : T → ZMod (p^2))
    (hr : 0<r) (hB : B≤p) (χ : DirichletCharacter ℂ (p^2)) (hc : χ.IsPrimitive) :
    ‖∑ t ∈ s, ∑ j : Fin B, χ (n t - (a t:ZMod (p^2))*shift (p:=p) j)‖^(2*r) ≤
       (s.card:ℝ)^(2*(r-1)) *
       (∑ x, (mult s (fun t => (↑((a t)⁻¹): ZMod (p^2)) * n t) x:ℝ)^2) *
       ((B:ℝ)^(2*r)*(4*r*p) + ((r:ℝ)^(2*r)*(B:ℝ)^r)*(p:ℝ)^2) := by
  classical
  let φ (t:T) : ZMod (p^2) := (↑((a t)⁻¹) : ZMod (p^2))*n t
  let F (x:ZMod (p^2)) : ℝ := ‖∑ j : Fin B, χ (x-shift (p:=p) j)‖
  have hF (x) : 0≤ F x := norm_nonneg _
  have hfac (t:T) : (∑ j : Fin B, χ (n t - (a t:ZMod (p^2))*shift (p:=p) j)) =
      χ (a t) * ∑ j : Fin B, χ (φ t-shift (p:=p) j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← map_mul]
    congr 1
    simp [φ,mul_sub,← mul_assoc]
  have hs : ‖∑ t ∈ s, ∑ j : Fin B, χ (n t - (a t:ZMod (p^2))*shift (p:=p) j)‖ ≤
      ∑ t ∈ s, F (φ t) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro t _
    rw [hfac,norm_mul,χ.unit_norm_eq_one,one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hs _).trans <|
    (weighted_amplify s φ F hF hr).trans <| mul_le_mul_of_nonneg_left
      (PetrowYoungMoment.complete_short_shift_moment hr hB χ hc) (by positivity)
end
end PetrowYoungAmplification

#print axioms PetrowYoungAmplification.prime_square_amplified

