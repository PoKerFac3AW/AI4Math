import PetrowYoungBlueArithmeticPoly
open Finset PetrowYoungBlueConductor
open scoped Classical
namespace PetrowYoungDirichletPoly
noncomputable section
set_option maxHeartbeats 600000
/-- The complete character coset sum for any finite Dirichlet polynomial;
coefficients may include a fixed conductor-q character and the t twist.
This is the ordinary large-sieve scale, *not* the exceptional subconvex
fourth moment in the longer, singular-coset range. -/
theorem polynomial_fourth {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ,0<C ∧ ∀ (d X:ℕ) [NeZero d] (s:Finset ℕ) (hs:∀ n∈s, 0 < n ∧ n ≤ X) (a:ℕ→ℂ),
      (∑ ψ:DirichletCharacter ℂ d,‖∑ i∈s,a i*ψ (i:ZMod d)‖^4) ≤
      (d.totient:ℝ)*(X^2/d+1:ℕ)*(C*(X:ℝ)^ε)*(∑ i∈s,‖a i‖^2)^2 := by
  obtain ⟨C,hC,hτ⟩:=card_divisors_le_rpow (ε:=ε/2) (by positivity)
  refine ⟨C,hC,?_⟩
  intro d X _ s hs a
  let D:=⌊C*(X:ℝ)^ε⌋₊
  have hD j (hj:0<j) (hx:j≤X^2): j.divisors.card≤D:=by
    apply Nat.le_floor
    apply (hτ j hj.ne').trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    have h:=Real.rpow_le_rpow (Nat.cast_nonneg j) (show (j:ℝ)≤((X^2:ℕ):ℝ) by exact_mod_cast hx) (by positivity:0≤ε/2)
    rw [Nat.cast_pow,←Real.rpow_two (X:ℝ),←Real.rpow_mul (Nat.cast_nonneg X),show (2:ℝ)*(ε/2)=ε by ring] at h
    exact h
  let S:=s.filter fun i=>i.Coprime d
  have hS i (hi:i∈S) : 0 < i ∧ i ≤ X ∧ i.Coprime d:=
    ⟨(hs i (mem_filter.mp hi).1).1,(hs i (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩
  have h:=arithmetic_fourth S hS hD a
  have he (ψ:DirichletCharacter ℂ d): (∑ i∈S,a i*ψ (i:ZMod d)) = ∑ i∈s,a i*ψ (i:ZMod d) :=by
    apply sum_subset (filter_subset ..);intro i hi hn
    have hnu:¬IsUnit (i:ZMod d):=by
      intro hunit;apply hn;exact mem_filter.mpr ⟨hi,(ZMod.isUnit_iff_coprime ..).mp hunit⟩
    simp [ψ.map_nonunit hnu]
  simp_rw [he] at h
  apply h.trans
  have hcard:(D:ℝ)≤C*(X:ℝ)^ε:=Nat.floor_le (by positivity)
  have hw:(∑ i∈S,‖a i‖^2)≤∑ i∈s,‖a i‖^2:=sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
  rw [Nat.cast_mul,←mul_assoc]
  apply mul_le_mul (mul_le_mul_of_nonneg_left hcard (by positivity))
    (pow_le_pow_left₀ (by positivity) hw _) (by positivity) (by positivity)
end
end PetrowYoungDirichletPoly
#print axioms PetrowYoungDirichletPoly.polynomial_fourth