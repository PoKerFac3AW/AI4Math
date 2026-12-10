import PetrowYoungBlueMixedKernel
import PetrowYoungBlueArithmeticPoly
open Finset Complex
open scoped Classical ComplexConjugate
namespace PetrowYoungCurvature
noncomputable section
set_option maxHeartbeats 900000
variable {R:Type*} [CommRing R]
def jet (δ a b x:R):R:=1+δ*a*x+δ^2*b*x^2
/-- The normalized quadratic Taylor jet has constant multiplicative second
difference, with the genuine logarithmic Hessian 2b-a². -/
theorem jet_cocycle (δ a b x h:R) (h₃:δ^3=0) :
    jet δ a b (x+h+1)*jet δ a b x =
      (1+δ^2*h*(2*b-a^2))*jet δ a b (x+h)*jet δ a b (x+1) := by
  have h₄:δ^4=0:=by rw [show 4=3+1 by decide,pow_succ,h₃,zero_mul]
  have h₅:δ^5=0:=by rw [show 5=4+1 by decide,pow_succ,h₄,zero_mul]
  have h₆:δ^6=0:=by rw [show 6=5+1 by decide,pow_succ,h₅,zero_mul]
  unfold jet;ring_nf;simp [h₃,h₄,h₅,h₆]

theorem jet_unit (δ a b x:R) (h₃:δ^3=0) : IsUnit (jet δ a b x) := by
  rw [jet,add_assoc]
  apply IsNilpotent.isUnit_one_add
  refine ⟨3,?_⟩
  rw [show δ*a*x+δ^2*b*x^2=δ*(a*x+δ*b*x^2) by ring,mul_pow,h₃,zero_mul]

variable {G:Type*} [Fintype G] [AddCommGroup G]
def auto (f:G→ℂ) (h:G):ℂ:=∑ x, f (x+h)*conj (f x)
theorem squared (f:G→ℂ) : (∑ h,auto f h) = ((‖∑ x,f x‖^2:ℝ):ℂ) :=by
  rw [Complex.ofReal_pow,←Complex.mul_conj',map_sum]
  unfold auto
  rw [sum_comm,mul_sum]
  apply sum_congr rfl;intro x _
  rw [←sum_mul]
  have e: (∑ h:G,f (x+h))=∑ h:G,f h:=Equiv.sum_comp (Equiv.addLeft x) f
  rw [e]

theorem kill (f:G→ℂ) (h e:G) (z:ℂ) (hz:z≠1)
    (hf:∀x,f (x+e+h)*conj (f (x+e))=z*(f (x+h)*conj (f x))) : auto f h=0 := by
  have hs := Equiv.sum_comp (Equiv.addRight e) (fun x=>f (x+h)*conj (f x))
  change (∑ x:G,f (x+e+h)*conj (f (x+e)))=auto f h at hs
  simp_rw [hf] at hs;rw [←mul_sum] at hs
  have h0:(z-1)*auto f h=0:=by rw [sub_mul,one_mul];exact sub_eq_zero.mpr hs
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hz)

/-- Quantitative quadratic cancellation on a digit fiber: outside the
exceptional subgroup every shift correlation vanishes; no smoothness,
stationary-phase heuristic or completed global spectral estimate assumed. -/
theorem digit_bound (f:G→ℂ) (hn:∀x,‖f x‖≤1) (H:Finset G)
    (hkill:∀ h,h∉H→auto f h=0) :
    ‖∑ x,f x‖^2≤(H.card:ℝ)*(Fintype.card G:ℝ) := by
  classical
  have hsum:(∑ h∈H,auto f h)=∑ h:G,auto f h:=sum_subset (subset_univ _) (fun h _ hh=>hkill h hh)
  have hauto h : ‖auto f h‖≤(Fintype.card G:ℝ):=by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _x:G,(1:ℝ) := by
        apply sum_le_sum;intro x _;rw [norm_mul,Complex.norm_conj]
        exact (mul_le_mul (hn _) (hn _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp
  have hnrm:= congrArg norm (hsum.trans (squared f))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hnrm
  rw [←hnrm]
  calc
    _ ≤ ∑ h∈H,‖auto f h‖:=norm_sum_le _ _
    _ ≤ ∑ _h∈H,(Fintype.card G:ℝ):=sum_le_sum (fun h _=>hauto h)
    _ = _ := by simp
end
end PetrowYoungCurvature
#print axioms PetrowYoungCurvature.jet_cocycle
#print axioms PetrowYoungCurvature.digit_bound