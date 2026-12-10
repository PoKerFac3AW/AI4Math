import PetrowYoungBlueCoset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Finset Complex PetrowYoungCoset
open scoped Classical ComplexConjugate
namespace PetrowYoungDirichletPoly
noncomputable section
set_option maxHeartbeats 800000
variable {d:ℕ} [NeZero d] {I:Type*} [DecidableEq I]
def poly (s:Finset I) (u:I→(ZMod d)ˣ) (a:I→ℂ) (ψ:DirichletCharacter ℂ d) := ∑ i∈s,a i*ψ (u i:ZMod d)
def block (s:Finset I) (u:I→(ZMod d)ˣ) (a:I→ℂ) (v:(ZMod d)ˣ) := ∑ i∈s.filter (fun i=>u i=v),a i

theorem fold (s:Finset I) (u:I→(ZMod d)ˣ) (a:I→ℂ) (ψ:DirichletCharacter ℂ d) :
    transform (block s u a) ψ=poly s u a ψ := by
  unfold transform block poly
  calc
    _ = ∑ v:(ZMod d)ˣ,∑ i∈s.filter (fun i=>u i=v),a i*ψ (u i:ZMod d) := by
      apply sum_congr rfl;intro v _;rw [sum_mul];apply sum_congr rfl;intro i hi;rw [(mem_filter.mp hi).2]
    _ = _ := sum_fiberwise _ _ _

theorem second (s:Finset I) (u:I→(ZMod d)ˣ) (a:I→ℂ) :
    (∑ ψ:DirichletCharacter ℂ d,‖poly s u a ψ‖^2)=(d.totient:ℝ)*∑ v,‖block s u a v‖^2 := by
  have h:=parseval_bilinear (block s u a) (block s u a)
  simp_rw [fold,Complex.mul_conj'] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow] using h

theorem second_le (s:Finset I) (u:I→(ZMod d)ˣ) (a:I→ℂ) (K:ℕ)
    (hK:∀ v,(s.filter fun i=>u i=v).card≤K) :
    (∑ ψ:DirichletCharacter ℂ d,‖poly s u a ψ‖^2)≤(d.totient:ℝ)*K*∑ i∈s,‖a i‖^2 := by
  rw [second,mul_assoc];apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hblock (v:(ZMod d)ˣ) : ‖block s u a v‖^2≤(K:ℝ)*∑ i∈s.filter (fun i=>u i=v),‖a i‖^2:=by
    let f:=s.filter (fun i=>u i=v)
    have hn : ‖block s u a v‖≤∑ i∈f,‖a i‖:=norm_sum_le _ _
    have hc:=sum_mul_sq_le_sq_mul_sq f (fun _ : I => (1:ℝ)) (fun i=>‖a i‖)
    apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    calc
      _ ≤ (f.card:ℝ)*∑ i∈f,‖a i‖^2 := by simpa using hc
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hK v) (by positivity)
  apply (sum_le_sum (fun v _=>hblock v)).trans_eq
  rw [←mul_sum,sum_fiberwise]

theorem product_formula (s:Finset I) (u:I→(ZMod d)ˣ) (a:I→ℂ) (ψ:DirichletCharacter ℂ d) :
    poly (s×ˢs) (fun ij=>u ij.1*u ij.2) (fun ij=>a ij.1*a ij.2) ψ=(poly s u a ψ)^2 := by
  simp only [poly,sum_product,Units.val_mul,map_mul]
  rw [sq,sum_mul];apply sum_congr rfl;intro i hi;rw [mul_sum];apply sum_congr rfl;intro j _;ring

theorem fourth_le (s:Finset I) (u:I→(ZMod d)ˣ) (a:I→ℂ) (K:ℕ)
    (hK:∀ v,((s×ˢs).filter fun ij=>u ij.1*u ij.2=v).card≤K) :
    (∑ ψ:DirichletCharacter ℂ d,‖poly s u a ψ‖^4)≤(d.totient:ℝ)*K*(∑ i∈s,‖a i‖^2)^2 := by
  have h:=second_le (s×ˢs) (fun ij=>u ij.1*u ij.2) (fun ij=>a ij.1*a ij.2) K hK
  simp_rw [product_formula,norm_pow,←pow_mul] at h
  have hsum:(∑ z∈s×ˢs,‖a z.1*a z.2‖^2)=(∑ i∈s,‖a i‖^2)^2:=by
    simp only [sum_product,norm_mul,mul_pow,←mul_sum,←sum_mul,←sq]
  rw [hsum] at h;exact h
end
end PetrowYoungDirichletPoly
#print axioms PetrowYoungDirichletPoly.fourth_le