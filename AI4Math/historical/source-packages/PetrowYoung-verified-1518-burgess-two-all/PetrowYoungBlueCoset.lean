import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
open Finset Complex
open scoped Classical ComplexConjugate
namespace PetrowYoungCoset
noncomputable section
variable {d:ℕ} [NeZero d]

def transform (f:(ZMod d)ˣ→ℂ) (ψ:DirichletCharacter ℂ d) := ∑ u, f u*ψ (u:ZMod d)
def conv (f g:(ZMod d)ˣ→ℂ) (u:(ZMod d)ˣ) := ∑ v, f v*g (v⁻¹*u)

lemma kernel (u v:(ZMod d)ˣ) :
    (∑ ψ:DirichletCharacter ℂ d,ψ (u:ZMod d)*conj (ψ (v:ZMod d))) =
      if u=v then (d.totient:ℂ) else 0 := by
  have hm (ψ:DirichletCharacter ℂ d) :
      ψ (u:ZMod d)*conj (ψ (v:ZMod d))=ψ ((v:ZMod d)⁻¹)*ψ (u:ZMod d) := by
    rw [←Complex.inv_eq_conj (ψ.unit_norm_eq_one v)]
    have he := map_units_inv ψ v
    rw [←he,ZMod.inv_coe_unit,mul_comm]
  rw [sum_congr rfl (fun ψ _=>hm ψ),DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit]
  simp only [Units.val_inj];by_cases h:u=v
  · simp [h]
  · simp [h,Ne.symm h]

theorem parseval_bilinear (f g:(ZMod d)ˣ→ℂ) :
    (∑ ψ:DirichletCharacter ℂ d, transform f ψ * conj (transform g ψ)) =
      (d.totient:ℂ)*∑ u, f u*conj (g u) := by
  have expand (ψ:DirichletCharacter ℂ d) : transform f ψ * conj (transform g ψ) =
      ∑ u, ∑ v, (f u*conj (g v))*(ψ (u:ZMod d)*conj (ψ (v:ZMod d))) := by
    simp only [transform,map_sum,map_mul,sum_mul,mul_sum];rw [sum_comm];apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro v _;ring
  rw [sum_congr rfl (fun ψ _=>expand ψ),sum_comm,mul_sum]
  apply sum_congr rfl;intro u _
  rw [sum_comm]
  simp_rw [←mul_sum,kernel]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq]
  simp [mul_comm]

theorem transform_conv (f g:(ZMod d)ˣ→ℂ) (ψ:DirichletCharacter ℂ d) :
    transform (conv f g) ψ = transform f ψ*transform g ψ := by
  simp only [transform,conv,sum_mul,mul_sum]
  rw [sum_comm];conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro v _
  exact Fintype.sum_equiv (Equiv.mulLeft v⁻¹) _ _ (fun u=>by
    change _=f v * ψ (v:ZMod d) * (g (v⁻¹*u) * ψ ((v⁻¹*u:(ZMod d)ˣ):ZMod d))
    rw [Units.val_mul,map_mul,map_units_inv]
    have hv : ψ (v:ZMod d)≠0 := (v.isUnit.map ψ).ne_zero
    field_simp)

/-- Exact fourth moment on a full coset after absorbing the fixed character
and any cutoff into f: the coefficient is supported on multiplicative
congruences ab=cd among units. No substitution of a single character for the
entire coset, and no unproved estimate for the resulting shifted sums. -/
theorem coset_fourth (f:(ZMod d)ˣ→ℂ) :
    (∑ ψ:DirichletCharacter ℂ d, ‖transform f ψ‖^4)=
      (d.totient:ℝ)*∑ u, ‖conv f f u‖^2 := by
  have h:=parseval_bilinear (conv f f) (conv f f)
  simp_rw [Complex.mul_conj',transform_conv,norm_mul] at h
  apply Complex.ofReal_injective
  push_cast
  convert h using 1
  · apply sum_congr rfl;intro ψ _;push_cast;ring
end
end PetrowYoungCoset
#print axioms PetrowYoungCoset.coset_fourth