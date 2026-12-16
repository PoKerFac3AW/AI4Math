import Mathlib
open Finset ZMod
namespace TriangleCross
variable {t : ℕ} [NeZero t]

theorem transfer (f w : ZMod t → ℂ) :
    (∑ a, f a * w a) = (t : ℂ)⁻¹ * ∑ b, dft w b * dft f (-b) := by
  have hi (a : ZMod t) : w a = (t : ℂ)⁻¹ * ∑ b, (stdAddChar (b*a) : ℂ) * dft w b := by
    simpa only [LinearEquiv.symm_apply_apply, smul_eq_mul] using
      (invDFT_apply (dft w) a)
  calc
    _ = ∑ a, f a * ((t : ℂ)⁻¹ * ∑ b, (stdAddChar (b*a) : ℂ) * dft w b) :=
      sum_congr rfl fun a _ => congrArg (f a * ·) (hi a)
    _ = _ := by
      simp only [dft_apply f, mul_neg, neg_neg, smul_eq_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      rw [mul_comm b a]
      ring

theorem complete_bound (f w : ZMod t → ℂ) {B D : ℝ}
    (hB : 0 ≤ B) (hf : ∀ b, ‖dft f b‖ ≤ B)
    (hw : (∑ b, ‖dft w b‖) ≤ (t:ℝ)*D) :
    ‖∑ a, f a * w a‖ ≤ D * B := by
  rw [transfer, norm_mul, norm_inv, Complex.norm_natCast]
  have ht : (0:ℝ) < t := by exact_mod_cast NeZero.pos t
  calc
    _ ≤ (t:ℝ)⁻¹ * ∑ b, ‖dft w b * dft f (-b)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (t:ℝ)⁻¹ * ∑ b, ‖dft w b‖ * B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro b _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
    _ ≤ (t:ℝ)⁻¹ * ((t:ℝ)*D*B) := by
      rw [← sum_mul]
      gcongr
    _ = _ := by field_simp


theorem primitive_bound (χ : DirichletCharacter ℂ t) (hχ : χ.IsPrimitive)
    (w : ZMod t → ℂ) {D : ℝ}
    (hw : (∑ b, ‖dft w b‖) ≤ (t:ℝ)*D) :
    ‖∑ a, χ a * w a‖ ≤ D * ‖gaussSum χ stdAddChar‖ := by
  apply complete_bound _ _ (norm_nonneg _) _ hw
  intro b
  rw [hχ.fourierTransform_eq_inv_mul_gaussSum, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ⁻¹.norm_le_one _)

theorem conductor_cost {H t r m G D : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hm : 0 < m) (htm : t = r*m) (hH : 0 ≤ H)
    (hnum : G ≤ D * (m * Real.sqrt r)) :
    H / t * Real.sqrt r * G ≤ H * D := by
  calc
    _ ≤ H / t * Real.sqrt r * (D * (m * Real.sqrt r)) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = H * D := by
      rw [htm]
      field_simp
      rw [Real.sq_sqrt hr.le]


theorem gauss_norm (χ : DirichletCharacter ℂ t) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar‖ = Real.sqrt t := by
  have hi : dft (χ : ZMod t → ℂ) =
      fun k => χ⁻¹ (-k) * gaussSum χ stdAddChar :=
    funext hχ.fourierTransform_eq_inv_mul_gaussSum
  have h := congrFun (dft_dft (χ : ZMod t → ℂ)) 1
  rw [hi, dft_mul_const, dft_comp_neg (⇑(χ⁻¹ : DirichletCharacter ℂ t))] at h
  change dft (⇑(χ⁻¹ : DirichletCharacter ℂ t)) (-1) * gaussSum χ stdAddChar =
    (t:ℂ) * χ (-1) at h
  rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift, neg_neg,
    show stdAddChar.mulShift (1 : ZMod t) = stdAddChar by ext x; simp,
    gaussSum_inv_eq_conj] at h
  have hn := congrArg norm h
  simp only [norm_mul, DirichletCharacter.norm_neg_one, one_mul, mul_one,
    starRingEnd_apply, norm_star, Complex.norm_natCast] at hn
  rw [← hn, ← sq, Real.sqrt_sq (norm_nonneg _)]


theorem shift_exists (ψ : AddChar (ZMod t) ℂ) :
    ∃ b : ZMod t, stdAddChar.mulShift b = ψ := by
  let F : ZMod t → AddChar (ZMod t) ℂ := fun b => stdAddChar.mulShift b
  have hf : Function.Injective F := by
    intro a b h
    have hh := congrArg (fun g : AddChar (ZMod t) ℂ => g 1) h
    apply ZMod.injective_stdAddChar
    simpa [F, AddChar.mulShift_apply] using hh
  have hs := (Fintype.bijective_iff_injective_and_card F).mpr
    ⟨hf, (Fintype.card_congr (AddChar.zmodAddEquiv (n := t)).toEquiv)⟩
  exact hs.2 ψ

theorem arbitrary_gauss (χ : DirichletCharacter ℂ t) (hχ : χ.IsPrimitive)
    (ψ : AddChar (ZMod t) ℂ) : ‖gaussSum χ ψ‖ ≤ Real.sqrt t := by
  obtain ⟨b, rfl⟩ := shift_exists ψ
  have h := hχ.fourierTransform_eq_inv_mul_gaussSum (-b)
  rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift, neg_neg] at h
  rw [h, norm_mul, gauss_norm χ hχ]
  exact mul_le_of_le_one_left (by positivity) (χ⁻¹.norm_le_one _)

variable {m : ℕ} [NeZero m]

theorem product_gauss (χ : DirichletCharacter ℂ t) (hχ : χ.IsPrimitive)
    (g : ZMod m → ℂ) (hg : ∀ b, ‖g b‖ ≤ 1)
    (ψ : AddChar (ZMod t × ZMod m) ℂ) :
    ‖∑ x : ZMod t × ZMod m, ψ x * (χ x.1 * g x.2)‖ ≤ (m:ℝ) * Real.sqrt t := by
  let ι : ZMod t →+ ZMod t × ZMod m := AddMonoidHom.inl _ _
  have ha := arbitrary_gauss χ hχ (ψ.compAddMonoidHom ι)
  rw [Fintype.sum_prod_type, sum_comm]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _b : ZMod m, Real.sqrt t := by
      apply sum_le_sum
      intro b _
      have he : (∑ a : ZMod t, ψ (a,b) * (χ a * g b)) =
          gaussSum χ (ψ.compAddMonoidHom ι) * (ψ (0,b) * g b) := by
        rw [gaussSum, sum_mul]
        apply sum_congr rfl
        intro a _
        have hh : ψ (a,b) = ψ (a,0) * ψ (0,b) := by
          rw [← AddChar.map_add_eq_mul]; simp
        rw [hh]
        change _ = χ a * ψ (a,0) * _
        ring
      rw [he, norm_mul, norm_mul]
      have hu : ‖ψ (0,b)‖ = 1 := by simp
      rw [hu, one_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg b)).trans ha
    _ = _ := by simp [ZMod.card]


theorem crt_completion (hc : t.Coprime m)
    (χ : DirichletCharacter ℂ t) (hχ : χ.IsPrimitive)
    (g : ZMod m → ℂ) (hg : ∀ b, ‖g b‖ ≤ 1)
    (w : ZMod (t*m) → ℂ) {D : ℝ}
    (hw : (∑ b, ‖dft w b‖) ≤ ((t*m:ℕ):ℝ)*D) :
    ‖∑ a, (χ ((chineseRemainder hc) a).1 * g ((chineseRemainder hc) a).2) * w a‖ ≤
      D * ((m:ℝ) * Real.sqrt t) := by
  apply complete_bound _ _ (by positivity) _ hw
  intro b
  let e := chineseRemainder hc
  let ψ := (stdAddChar.mulShift (-b)).compAddMonoidHom e.symm.toAddMonoidHom
  have h := product_gauss χ hχ g hg ψ
  rw [← Equiv.sum_comp e.toEquiv] at h
  rw [dft_apply]
  convert h using 2
  apply sum_congr rfl
  intro a _
  simp [ψ, e, AddChar.mulShift_apply, smul_eq_mul, mul_comm]

#print axioms transfer
#print axioms complete_bound
#print axioms primitive_bound
#print axioms conductor_cost
#print axioms gauss_norm
#print axioms shift_exists
#print axioms arbitrary_gauss
#print axioms product_gauss
#print axioms crt_completion
end TriangleCross

namespace TriangleCross
open scoped ComplexConjugate
variable {t : ℕ} [NeZero t]
noncomputable def corr (v : ZMod t → ℂ) (a : ZMod t) :=
  ∑ y, v (a+y) * conj (v y)

theorem corr_transform (v : ZMod t → ℂ) (k : ZMod t) :
    dft (corr v) k = dft v k * conj (dft v k) := by
  rw [dft_apply, dft_apply, map_sum, mul_sum]
  simp only [corr, smul_eq_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_mul, ← Equiv.sum_comp (Equiv.addRight y) (fun a =>
    stdAddChar (-(a*k)) * v a * conj (stdAddChar (-(y*k)) * v y))]
  apply sum_congr rfl
  intro a _
  simp only [show Equiv.addRight y a = a+y from rfl, map_mul, ← AddChar.map_neg_eq_conj, neg_neg]
  rw [mul_mul_mul_comm (stdAddChar _) (v _) (stdAddChar _) _, ← AddChar.map_add_eq_mul]
  rw [show -((a+y)*k) + y*k = -(a*k) by ring]

theorem corr_l1 (v : ZMod t → ℂ) :
    (∑ k, ‖dft (corr v) k‖) = (t:ℝ) * ∑ a, ‖v a‖^2 := by
  have h := congrFun (dft_dft (corr v)) 0
  rw [dft_apply_zero] at h
  have hr := congrArg Complex.re h
  simp only [neg_zero, smul_eq_mul, corr_transform, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re] at hr
  simp [corr, Complex.mul_conj, Complex.re_sum, Complex.normSq_eq_norm_sq] at hr
  simpa [corr_transform, norm_mul, sq] using hr
theorem shift_modulate (w : ZMod t → ℂ) (c n k : ZMod t) :
    dft (fun a => stdAddChar (-(a*n)) * w (a-c)) k =
      stdAddChar (-(c*(k+n))) * dft w (k+n) := by
  rw [dft_apply, dft_apply, mul_sum, ← Equiv.sum_comp (Equiv.subRight c)
    (fun a => stdAddChar (-(c*(k+n))) * (stdAddChar (-(a*(k+n))) • w a))]
  apply sum_congr rfl
  intro a _
  simp only [show Equiv.subRight c a = a-c from rfl, smul_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul]
  rw [show -(a*k) + -(a*n) = -(c*(k+n)) + -((a-c)*(k+n)) by ring]
end TriangleCross

namespace TriangleCross
variable {t : ℕ} [NeZero t]
theorem shifted_budget (v : ZMod t → ℂ) (c n : ZMod t) :
    (∑ k, ‖dft (fun a => stdAddChar (-(a*n)) * corr v (a-c)) k‖) =
      (t:ℝ) * ∑ a, ‖v a‖^2 := by
  simp only [shift_modulate, norm_mul, AddChar.norm_apply, one_mul]
  rw [← corr_l1]
  exact Equiv.sum_comp (Equiv.addRight n) (fun k => ‖dft (corr v) k‖)

#print axioms shifted_budget
end TriangleCross
namespace TriangleCross
variable {r m : ℕ} [NeZero r] [NeZero m]

theorem packet_sum {ι : Type*} (s : Finset ι) (hc : r.Coprime m)
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (g : ZMod m → ℂ) (hg : ∀ b, ‖g b‖ ≤ 1)
    (v : ι → ZMod (r*m) → ℂ) (c : ι → ZMod (r*m)) (n : ZMod (r*m))
    (u : ι → ℂ) :
    ‖∑ a, (χ ((chineseRemainder hc) a).1 * g ((chineseRemainder hc) a).2) *
       (stdAddChar (-(a*n)) * ∑ j ∈ s, u j * corr (v j) (a - c j))‖ ≤
       (∑ j ∈ s, ‖u j‖ * ∑ a, ‖v j a‖^2) * ((m:ℝ) * Real.sqrt r) := by
  let f := fun a => χ ((chineseRemainder hc) a).1 * g ((chineseRemainder hc) a).2
  let W := fun j a => stdAddChar (-(a*n)) * corr (v j) (a-c j)
  simp only [mul_sum]
  rw [sum_comm, sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  have h := crt_completion hc χ hχ g hg (W j) (shifted_budget (v j) (c j) n).le
  have hi : (∑ a, f a * (stdAddChar (-(a*n)) * (u j * corr (v j) (a-c j)))) =
      u j * ∑ a, f a * W j a := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    unfold W
    ring
  rw [hi, norm_mul, ← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

#print axioms corr_transform
#print axioms corr_l1
#print axioms shift_modulate
#print axioms packet_sum
end TriangleCross

