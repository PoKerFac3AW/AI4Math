import Mathlib
/-
Adapted from Vincent Liu and the grh-lean contributors, commit 72fead102f663d5c7a407964a13dc0cf9d977207. Adaptation: Mathlib-only subset, Lean 4.36 ports, direct analytic proofs instead of global attributes, and the frozen Linnik normalization. Retains the following license.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

noncomputable section
open Complex
local instance (d : Nat.Primes) : Fact d.val.Prime := ⟨d.prop⟩
namespace New

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-! ### Characters and `L`-functions -/

/-- For a prime d, the Legendre symbol (·/d) as an integer-valued Dirichlet character modulo d; for
d ≡ 3 mod 4 it is the character χ_K of K = ℚ(√−d). -/
def chiK : DirichletCharacter ℤ d := quadraticChar (ZMod d)

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by simp [chiK, legendreSym]

/-- The product of `χ`, a character modulo `N`, and the Legendre symbol `(·/d)`, as a character
modulo `N * d`. -/
def quadTwist : DirichletCharacter ℂ (N * d) :=
  χ.changeLevel ⟨d, rfl⟩ * .changeLevel (by simp) ((chiK d).ringHomComp (algebraMap ℤ ℂ))

/-- The entire function equal to L(s, χ) if χ is not principal, and to the continuation of
(s − 1)L(s, χ) if χ is principal. -/
def entireL : ℂ → ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

/-- The real number `γ - Re L'/L(1, χ_K)`, with `γ` Euler's constant. The character is written as
the twist by `(·/d)` of the character modulo `1`, which for `d ≡ 3 mod 4` is `χ_K` at level
`1 * d`. For odd `d` it is not principal, so `New.entireL` of it is its `L`-function. -/
def chowlaSelbergConst : ℝ :=
  Real.eulerMascheroniConstant - (logDeriv (entireL (quadTwist (N := 1) 1 d)) 1).re
end New

section

/-!
# Zeros of L(s, χ) and of L(1 − s, χ⁻¹)

`New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero` shows that a zero `s` of L(·, χ) with
`s.re ≠ 0` and `s ≠ 1` is either a pole of `χ.gammaFactor` or gives the zero `1 - s` of L(·, χ⁻¹),
extending the symmetry given by the functional equation from primitive to all Dirichlet characters.

## Relation to the literature

Known result: the symmetry of the zeros, a consequence of the functional equation for Dirichlet
L-functions. Source: Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Corollaries 10.3
and 10.8.
-/

open Complex DirichletCharacter CharZero Nat.Prime

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in
/-- For a Dirichlet character `χ` and `re s ≠ 0`, the product of the inverse Euler factors
`1 - χ(p) p ^ (-s)` over the primes `p` dividing `M` does not vanish. -/
lemma New.prod_euler_factor_ne_zero {M : ℕ} {s : ℂ} (h_re : s.re ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun p hp_mem h_factor ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  -- A vanishing factor means `χ p = p ^ s`. As `conj (χ p) = (χ p)⁻¹`, comparing norms gives
  -- `re s = -re s`.
  have hχp : χ p = (p : ℂ) ^ s := by
    rwa [sub_eq_zero, cpow_neg, eq_comm, mul_inv_eq_one₀ (by simp [hp.ne_zero])] at h_factor
  have h_conj : star (χ p) = (χ p)⁻¹ := by rw [χ.star_apply', χ.inv_apply_eq_inv']
  have h_norm : ‖χ p‖ = (p : ℝ) ^ s.re := by rw [hχp, norm_natCast_cpow_of_pos hp.pos]
  have h_rpow : (p : ℝ) ^ s.re = (p : ℝ) ^ (-s.re) := by
    rw [Real.rpow_neg p.cast_nonneg, ← h_norm, ← norm_inv, ← h_conj, norm_star]
  have h_neg : s.re = -s.re :=
    (Real.rpow_right_inj (mod_cast hp.pos) (mod_cast hp.ne_one)).1 h_rpow
  exact h_re (self_eq_neg.1 h_neg)

/-- Every complex Dirichlet character χ mod N, with N ≥ 1, is induced by a primitive character ψ
mod M for some divisor M ≥ 1 of N. -/
lemma New.exists_isPrimitive_changeLevel_eq :
    ∃ (M : ℕ) (hM : M ∣ N) (ψ : DirichletCharacter ℂ M),
      NeZero M ∧ IsPrimitive ψ ∧ changeLevel hM ψ = χ :=
  ⟨χ.conductor, χ.conductor_dvd_level, χ.primitiveCharacter, ⟨χ.conductor_ne_zero⟩,
    χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩

/-- A character induced by `ψ` has the parity of `ψ`, hence the same gamma factor. -/
lemma New.gammaFactor_changeLevel {M L : ℕ} (hM : M ∣ L) (ψ : DirichletCharacter ℂ M) (s : ℂ) :
    (changeLevel hM ψ).gammaFactor s = ψ.gammaFactor s := by
  have h_neg_one : changeLevel hM ψ (-1) = ψ (-1) := by
    simpa [hM] using ψ.changeLevel_eq_cast_of_dvd hM (-1)
  rw [gammaFactor, gammaFactor, DirichletCharacter.Even, DirichletCharacter.Even, h_neg_one]

/-- Symmetry of the zeros: if L(s, χ) = 0, re s ≠ 0 and s ≠ 1, then either s is a pole of the gamma
factor of χ (where Mathlib gives it the value 0), or L(1 − s, χ⁻¹) = 0. The character need not be
primitive, and multiplicities are not compared.

This is a consequence of the functional equation for the primitive character inducing χ; it keeps
only the reflection s ↦ 1 − s of zeros from χ to χ⁻¹, not the identity itself or the root number. -/
lemma New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero (s : ℂ) (h_re : s.re ≠ 0)
    (h_ne_one : s ≠ 1) (hs : χ.LFunction s = 0) :
    χ.gammaFactor s = 0 ∨ LFunction χ⁻¹ (1 - s) = 0 := by
  -- Pass to the primitive character `ψ` inducing `χ` and use its functional equation.
  obtain ⟨M, hM, ψ, _, hψ, rfl⟩ := exists_isPrimitive_changeLevel_eq χ
  -- `L(s, χ)` is `L(s, ψ)` times inverse Euler factors, which do not vanish at `s`.
  have hL : LFunction ψ s = 0 := by
    rw [LFunction_changeLevel hM ψ (.inr h_ne_one)] at hs
    exact (mul_eq_zero_iff_right (prod_euler_factor_ne_zero ψ h_re)).1 hs
  refine or_iff_not_imp_left.2 fun gamma_ne ↦ ?_
  rw [gammaFactor_changeLevel] at gamma_ne
  have hs_ne_zero : s ≠ 0 := fun h ↦ h_re (by simp [h])
  have hΛ : completedLFunction ψ s = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor ψ s (.inl hs_ne_zero)] at hL
    exact (div_eq_zero_iff.1 hL).resolve_right gamma_ne
  have hψ_inv : IsPrimitive ψ⁻¹ := by rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
  have hΛ_inv : completedLFunction ψ⁻¹ (1 - s) = 0 := by
    simp [hψ_inv.completedLFunction_one_sub, hΛ]
  have hL_inv : LFunction ψ⁻¹ (1 - s) = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s) (.inl (sub_ne_zero.2 h_ne_one.symm)),
      hΛ_inv, zero_div]
  rw [← map_inv, LFunction_changeLevel hM ψ⁻¹ (.inr (by simpa using hs_ne_zero)), hL_inv, zero_mul]

end

section

/-!
# Gauss sums of primitive characters and the Pólya–Vinogradov bound

The Gauss sum of a primitive Dirichlet character mod `q` has absolute value `√q`. For a
non-principal character mod `q`, every truncated sum of its values is at most `2 √q (1 + log q)` in
absolute value.

* `New.norm_gaussSum_of_isPrimitive`: the modulus of the Gauss sum.
* `New.polya_vinogradov`: the Pólya–Vinogradov inequality.

## Relation to the literature

Known result: the Pólya–Vinogradov inequality for sums of a non-principal Dirichlet character. It is
proved here for initial intervals only, with the explicit bound `2 √q (1 + log q)`. The case of a
general character is reduced to the primitive character that induces it by a Möbius sieve. Source:
Pólya 1918, Vinogradov 1918; Davenport, Multiplicative Number Theory; Montgomery–Vaughan Thm 9.18.
-/

open Complex Finset DirichletCharacter Real ZMod ArithmeticFunction Moebius NeZero Nat

namespace New

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The Gauss sum of a primitive Dirichlet character mod `q`, taken with the standard additive
character `x ↦ exp (2 π i x / q)` of `ZMod q`, has absolute value `√q`. -/
lemma norm_gaussSum_of_isPrimitive (hχ : χ.IsPrimitive) : ‖gaussSum χ stdAddChar‖ = √q := by
  -- Fourier inversion at `-1`: the Gauss sum times its complex conjugate is `q`.
  have h_dft : dft (χ : ZMod q → ℂ) = fun k : ZMod q ↦ χ⁻¹ (-k) * gaussSum χ stdAddChar :=
    funext hχ.fourierTransform_eq_inv_mul_gaussSum
  have h_inversion : dft (dft (χ : ZMod q → ℂ)) (-1) = q := by simp [dft_dft]
  have h_conj : star (gaussSum χ stdAddChar) * gaussSum χ stdAddChar = q := by
    rw [← h_inversion, h_dft, dft_mul_const, dft_comp_neg, star_gaussSum_eq]
    simp [fourierTransform_eq_gaussSum_mulShift, ← AddChar.inv_mulShift]
  have h_sq : ‖gaussSum χ stdAddChar‖ * ‖gaussSum χ stdAddChar‖ = q := by
    simpa using congrArg norm h_conj
  rw [← h_sq, Real.sqrt_mul_self (norm_nonneg _)]

/-- The chord from `1` to the root of unity `stdAddChar k = exp (2 π i x)`, where `x = k / q` lies
in `[0, 1]`, has length at least `4 x (1 - x)`. -/
lemma four_mul_le_norm_stdAddChar_sub_one {k : ZMod q} {x : ℝ} (hx : (k.val : ℝ) = q * x)
    (hx_nonneg : 0 ≤ x) (hx_le : x ≤ 1) : 4 * (x * (1 - x)) ≤ ‖stdAddChar k - 1‖ := by
  -- With `y = π x / 2` the chord has length `2 sin (2 y) = 4 sin y cos y`, where `sin y ≥ x` and
  -- `cos y ≥ 1 - x` by concavity.
  have h_sin : x ≤ Real.sin (π / 2 * x) := le_sin_mul hx_nonneg hx_le
  have h_cos : 1 - x ≤ Real.cos (π / 2 * x) := by
    simpa [field] using
      one_sub_mul_le_cos (by positivity) (mul_le_of_le_one_right pi_div_two_pos.le hx_le)
  have h_angle : 2 * π * (q * x / q) / 2 = 2 * (π / 2 * x) := by field [NeZero.ne]
  calc 4 * (x * (1 - x))
      ≤ 4 * (Real.sin (π / 2 * x) * Real.cos (π / 2 * x)) := by nlinarith
    _ = 2 * Real.sin (2 * (π / 2 * x)) := by linear_combination -2 * Real.sin_two_mul (π / 2 * x)
    _ ≤ ‖stdAddChar k - 1‖ := by
        rw [stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ I, hx,
          norm_exp_I_mul_ofReal_sub_one, h_angle]
        exact le_norm_self _

/-- For `k ≠ 0` in `ZMod q`, the sum of the powers `1, …, X` of the root of unity
`stdAddChar k = exp (2 π i k / q)` has absolute value at most `q / 2 · (1 / k + 1 / (q - k))`,
where `k` is read as its representative `k.val` in `[1, q - 1]`. -/
lemma norm_sum_stdAddChar_pow_le {k : ZMod q} (hk : k ≠ 0) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, stdAddChar k ^ v‖ ≤
      q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
  have hq_pos : (0 : ℝ) < q := mod_cast NeZero.pos q
  let x : ℝ := k.val / q
  have hx : (k.val : ℝ) = q * x := (mul_div_cancel₀ _ hq_pos.ne').symm
  have hx_pos : 0 < x := div_pos (mod_cast val_pos.mpr hk) hq_pos
  have hx_lt : x < 1 := (div_lt_one hq_pos).mpr (mod_cast k.val_lt)
  have h_sub_pos : 0 < 1 - x := sub_pos.mpr hx_lt
  have h_ne : stdAddChar k ≠ 1 := by simpa using injective_stdAddChar.ne hk
  calc ‖∑ v ∈ Ioc 0 X, stdAddChar k ^ v‖
      = ‖stdAddChar k ^ (X + 1) - stdAddChar k ^ 1‖ / ‖stdAddChar k - 1‖ := by
        rw [← Ico_add_one_add_one_eq_Ioc, zero_add, geom_sum_Ico h_ne (Nat.le_add_left 1 X),
          norm_div]
    _ ≤ (1 + 1) / (4 * (x * (1 - x))) := by
        grw [norm_sub_le, ← four_mul_le_norm_stdAddChar_sub_one hx hx_pos.le hx_lt.le]
        simp [norm_pow, AddChar.norm_apply]
    _ = q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
        rw [Nat.cast_sub (val_le k), hx]
        field_simp
        ring

/-- The Pólya–Vinogradov inequality for a primitive Dirichlet character `χ` of modulus `q ≠ 1`:
`|∑_{1 ≤ v ≤ X} χ v| ≤ √q (1 + log q)` for all `X`. -/
lemma norm_sum_le_of_isPrimitive (hχ : χ.IsPrimitive) (hq : q ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ √q * (1 + Real.log q) := by
  -- Fourier inversion; the Fourier coefficients of `χ` are `χ⁻¹ (-k)` times the Gauss sum.
  have h_expand : ∑ v ∈ Ioc 0 X, χ v = (q : ℂ)⁻¹ * ∑ k : ZMod q,
      (∑ v ∈ Ioc 0 X, stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ stdAddChar) := by
    conv_lhs => rw [← dft.symm_apply_apply χ]
    simp_rw [invDFT_apply, ← nsmul_eq_mul', AddChar.map_nsmul_eq_pow, ← smul_sum,
      sum_comm (s := Ioc 0 X), ← sum_smul, hχ.fourierTransform_eq_inv_mul_gaussSum, smul_eq_mul]
  -- The term `k = 0` vanishes, and the bounds `f k` of the others add up to twice a harmonic sum
  -- (the terms `0⁻¹ = 0` do no harm).
  let f (n : ℕ) : ℝ := √q * q / 2 * ((n : ℝ)⁻¹ + ((q - n : ℕ) : ℝ)⁻¹)
  have h_term (k : ZMod q) (hk : k ∈ univ.erase 0) :
      ‖(∑ v ∈ Ioc 0 X, stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ stdAddChar)‖ ≤ f k.val := by
    grw [norm_mul, norm_mul, norm_le_one, norm_gaussSum_of_isPrimitive hχ,
      norm_sum_stdAddChar_pow_le (ne_of_mem_erase hk)]
    exact le_of_eq (by ring)
  have h_subset : ((univ : Finset (ZMod q)).erase 0).image ZMod.val ⊆ range (q + 1) :=
    image_subset_iff.mpr fun k _ ↦ mem_range.mpr (Nat.lt_succ_of_lt k.val_lt)
  have h_harmonic : ∑ n ∈ range (q + 1), (n : ℝ)⁻¹ = harmonic q := by
    simp [harmonic, sum_range_succ']
  calc ‖∑ v ∈ Ioc 0 X, χ v‖
      ≤ (q : ℝ)⁻¹ * ∑ k ∈ (univ : Finset (ZMod q)).erase 0, f k.val := by
        grw [h_expand, ← sum_erase _ (a := 0) (by simp [map_zero' χ⁻¹ hq]), norm_mul,
          norm_sum_le_of_le _ h_term]
        simp
    _ ≤ (q : ℝ)⁻¹ * ∑ n ∈ range (q + 1), f n := by
        rw [← sum_image (val_injective q).injOn]
        gcongr
    _ = √q * harmonic q := by
        rw [← mul_sum, sum_add_distrib, sum_flip fun n : ℕ ↦ (n : ℝ)⁻¹, h_harmonic]
        field [NeZero.ne]
    _ ≤ √q * (1 + Real.log q) := by grw [harmonic_le_one_add_log]

/-- A natural number `r` has at most `2 √r` divisors. -/
lemma card_divisors_le_two_mul_sqrt (r : ℕ) : (#r.divisors : ℝ) ≤ 2 * √r := by
  -- Of two complementary divisors one is at most `√r`.
  have h_sub : r.divisors ⊆ Ioc 0 r.sqrt ∪ (Ioc 0 r.sqrt).image fun d : ℕ ↦ r / d := by
    intro d hd
    obtain ⟨⟨e, rfl⟩, hr⟩ : d ∣ r ∧ r ≠ 0 := mem_divisors.mp hd
    obtain ⟨hd_pos, he_pos⟩ : 0 < d ∧ 0 < e := by simpa [Nat.pos_iff_ne_zero] using hr
    rcases le_sqrt_of_eq_mul (rfl : d * e = d * e) with hd_le | he_le
    · simp [hd_pos, hd_le]
    · exact mem_union_right _
        (mem_image.mpr ⟨e, mem_Ioc.mpr ⟨he_pos, he_le⟩, Nat.mul_div_cancel d he_pos⟩)
  grw [card_le_card h_sub, card_union_le, Finset.card_image_le, ← nat_sqrt_le_real_sqrt]
  simp [two_mul]

omit [NeZero q] in
/-- Möbius sieve: if `χ` mod `q = M * r` is induced by `ψ` mod `M`, then `χ v` is the sum of
`μ d • ψ v` over the common divisors `d` of `v` and `r`. -/
lemma apply_eq_sum_moebius_smul_of_changeLevel_eq {M r : ℕ} {ψ : DirichletCharacter ℂ M}
    (hr : q = M * r) (h_ind : changeLevel ⟨r, hr⟩ ψ = χ) (v : ℕ) :
    χ v = ∑ d ∈ (v.gcd r).divisors, μ d • ψ v := by
  -- The sum of `μ` over the divisors of `n` is `1` for `n = 1` and `0` otherwise.
  rw [← sum_smul, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  show χ v = (if v.gcd r = 1 then 1 else 0 : ℤ) • ψ v
  have h_coprime : IsCoprime (v : ℤ) q ↔ IsCoprime (v : ℤ) M ∧ v.gcd r = 1 := by
    simp only [isCoprime_iff_coprime, hr, coprime_mul_iff_right, ← coprime_iff_gcd_eq_one]
  by_cases hv : IsCoprime (v : ℤ) q
  · have h_eq : χ v = ψ v := by simpa [h_ind] using ψ.changeLevel_eq_cast_of_dvd' ⟨r, hr⟩ hv
    simp [h_eq, (h_coprime.mp hv).2]
  · have hχ_zero : χ v = 0 := by simpa using (χ.apply_eq_zero_iff v).mpr hv
    split_ifs with h_gcd
    · simpa [hχ_zero] using
        ((ψ.apply_eq_zero_iff v).mpr fun h ↦ hv (h_coprime.mpr ⟨h, h_gcd⟩)).symm
    · rw [hχ_zero, zero_smul]

/-- The multiples of `d > 0` in `[1, X]` are the numbers `d * e` with `1 ≤ e ≤ X / d`. -/
lemma filter_dvd_Ioc_eq_image_mul {d : ℕ} (hd : 0 < d) (X : ℕ) :
    {v ∈ Ioc 0 X | d ∣ v} = (Ioc 0 (X / d)).image fun e : ℕ ↦ d * e := by
  ext v
  simp only [mem_filter, mem_image, mem_Ioc, le_div_iff_mul_le hd, mul_comm _ d, dvd_def]
  aesop

/-- If `χ` mod `q = M * r` is induced by `ψ` mod `M`, then a truncated sum of `χ` is a combination of
truncated sums of `ψ`, indexed by the divisors `d` of `r`, with coefficients `μ d * ψ d`. -/
lemma sum_eq_sum_divisors_of_changeLevel_eq {M r : ℕ} {ψ : DirichletCharacter ℂ M}
    (hr : q = M * r) (h_ind : changeLevel ⟨r, hr⟩ ψ = χ) (X : ℕ) :
    ∑ v ∈ Ioc 0 X, χ v = ∑ d ∈ r.divisors, μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v := by
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr.symm.trans_ne (NeZero.ne q))
  -- Swap the sums and write `v = d * e` with `1 ≤ e ≤ X / d`.
  have h_gcd (v : ℕ) : (v.gcd r).divisors = {d ∈ r.divisors | d ∣ v} := by
    grind [Nat.dvd_gcd_iff]
  calc ∑ v ∈ Ioc 0 X, χ v
      = ∑ v ∈ Ioc 0 X, ∑ d ∈ r.divisors with d ∣ v, μ d • ψ v := by
        simp only [apply_eq_sum_moebius_smul_of_changeLevel_eq hr h_ind, h_gcd]
    _ = ∑ d ∈ r.divisors, ∑ v ∈ Ioc 0 X with d ∣ v, μ d • ψ v := by
        simp only [sum_filter, sum_comm (s := Ioc 0 X)]
    _ = ∑ d ∈ r.divisors, μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v := by
        refine sum_congr rfl fun d hd ↦ ?_
        rw [filter_dvd_Ioc_eq_image_mul (pos_of_mem_divisors hd)]
        simp [mul_sum, mul_assoc, (pos_of_mem_divisors hd).ne']

/-- The **Pólya–Vinogradov inequality** for initial intervals: for a non-principal Dirichlet
character `χ` mod `q` one has `|∑_{1 ≤ v ≤ X} χ v| ≤ 2 √q (1 + log q)` for all `X`. -/
theorem polya_vinogradov (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ 2 * √q * (1 + Real.log q) := by
  -- Apply the bound for the primitive `ψ` mod `M` that induces `χ`, once for each divisor of
  -- `r = q / M`.
  obtain ⟨M, hMq, ψ, _, hψ, h_ind⟩ := exists_isPrimitive_changeLevel_eq χ
  obtain ⟨r, hr⟩ := exists_eq_mul_right_of_dvd hMq
  have hM : M ≠ 1 := fun h ↦ hχ (by rw [← h_ind, ψ.level_one' h, map_one])
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hM_le : (M : ℝ) ≤ q := mod_cast le_of_dvd (NeZero.pos q) hMq
  have h_term (d : ℕ) : ‖μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v‖ ≤ √M * (1 + Real.log q) := by
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by simpa using mod_cast abs_moebius_le_one (n := d)
    grw [norm_mul, norm_mul, hμ, ψ.norm_le_one, norm_sum_le_of_isPrimitive hψ hM, one_mul,
      one_mul, Real.log_le_log hM_pos hM_le]
  calc ‖∑ v ∈ Ioc 0 X, χ v‖
      ≤ #r.divisors • (√M * (1 + Real.log q)) := by
        grw [sum_eq_sum_divisors_of_changeLevel_eq hr h_ind, norm_sum_le]
        exact sum_le_card_nsmul _ _ _ fun (d : ℕ) _ ↦ h_term d
    _ ≤ 2 * √r * (√M * (1 + Real.log q)) := by
        grw [nsmul_eq_mul, card_divisors_le_two_mul_sqrt]
    _ = 2 * √q * (1 + Real.log q) := by
        rw [hr, Nat.cast_mul, Real.sqrt_mul hM_pos.le]
        ring

end New

end

section

/-!
# Theta series of Dirichlet characters, Poisson summation, and `L(s, χ)` as a Mellin transform

For a parity `j ∈ {0, 1}`, the weight `w(z) = z ^ j e^(-π z²)` and coefficients `c(n)`, this file
studies the theta series `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`. It bounds `θ` and expresses its
Mellin transform through the Dirichlet series of `c`. For a Dirichlet character `χ ≠ 1` of parity
`j`, Poisson summation bounds the series near `0` and so gives the formula for `L(s, χ)` in
`re s > 0` (`hasMellin_thetaSeries_char`); if `χ` is also primitive, it gives the transformation
formula of `|θ|` (`norm_thetaSeries_inv`).

## Relation to the literature

Known result: the transformation formula and the Mellin transform of the theta series of a Dirichlet
character. Sources: Davenport, Multiplicative Number Theory; Montgomery–Vaughan, Multiplicative
Number Theory I, ch. 10. Form here: the transformation is proved in absolute value only, so no root
number appears.
-/

noncomputable section

open Complex MeasureTheory Set Real ZMod HurwitzZeta Filter ArithmeticFunction Moebius

namespace New

/-- The weight `w(z) = z ^ j e^(-π z²)` of parity `j ∈ {0, 1}`. -/
def gaussianMonomial (j : Fin 2) (z : ℝ) : ℝ := z ^ j.val * rexp (-π * z ^ 2)

/-- The series `∑_{n ≥ 1} c(n) w(n u)`. -/
def gaussianTheta (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑' n : ℕ+, c n * gaussianMonomial j (n * u)

/-- The theta series `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`. -/
def thetaSeries (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) : ℂ := √u * gaussianTheta j c u

/-- The Mellin transform `Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z` of the weight `w`. -/
def gaussianMellin (j : Fin 2) : ℂ → ℂ := mellin (gaussianMonomial j ·)

variable {j : Fin 2} {c : ℕ → ℂ} {q : ℕ} {t : ℝ} {s : ℂ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma measurable_gaussianTheta : Measurable (gaussianTheta j c) := by
  fun_prop [gaussianTheta, gaussianMonomial]

lemma measurable_thetaSeries : Measurable (thetaSeries j c) :=
  (measurable_ofReal.comp continuous_sqrt.measurable).mul measurable_gaussianTheta

/-- If a measurable function `f` satisfies `‖f(t)‖ ≤ D e^(-t)` for `t > 0`, then at every `s` with
`re s > 0` the Mellin integral of `f` converges absolutely and `mellin f` is differentiable at
`s`. -/
lemma mellinConvergent_and_differentiableAt {D : ℝ} {f : ℝ → ℂ}
    (h_bound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ D * rexp (-t)) (h_meas : Measurable f) (hs : 0 < s.re) :
    MellinConvergent f s ∧ DifferentiableAt ℂ (mellin f) s := by
  -- `f` decays exponentially at `∞` and is bounded on `(0, ∞)`.
  have h_bdd (x : ℝ) : ∀ᶠ t in nhdsWithin x (Ioi 0), ‖f t‖ ≤ |D| :=
    eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      grw [h_bound t ht, le_abs_self D, exp_le_one_iff.2 (neg_nonpos.2 ht.le), mul_one]
  have h_top : f =O[atTop] fun t ↦ rexp (-1 * t) :=
    .of_bound D ((eventually_gt_atTop 0).mono fun t ht ↦ by simpa using h_bound t ht)
  have h_zero : f =O[nhdsWithin 0 (Ioi 0)] fun t ↦ t ^ (-0 : ℝ) :=
    .of_bound |D| (by simpa using h_bdd 0)
  have h_loc : LocallyIntegrableOn f (Ioi 0) := fun x _ ↦ (volume.finiteAt_nhdsWithin x _)
    |>.integrableAtFilter h_meas.stronglyMeasurable.stronglyMeasurableAtFilter ⟨|D|, h_bdd x⟩
  exact ⟨mellinConvergent_of_isBigO_rpow_exp one_pos h_loc h_top h_zero hs,
    mellin_differentiableAt_of_isBigO_rpow_exp one_pos h_loc h_top h_zero hs⟩

/-- If a measurable function `f` satisfies `‖f(t)‖ ≤ D e^(-t)` for `t > 0`, then its Mellin
transform is holomorphic in `re s > 0` and bounded on `1/2 ≤ re s ≤ 2`. -/
lemma mellin_differentiableOn_and_bounded {D : ℝ} {f : ℝ → ℂ}
    (h_bound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ D * rexp (-t)) (h_meas : Measurable f) :
    DifferentiableOn ℂ (mellin f) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Icc 2⁻¹ 2 → ‖mellin f z‖ ≤ G := by
  -- In the strip the integrand is at most the sum of those at `z = 1/2` (which serves for
  -- `t ≤ 1`) and at `z = 2` (for `t ≥ 1`).
  obtain ⟨h_half, -⟩ := mellinConvergent_and_differentiableAt (s := 2⁻¹) h_bound h_meas (by simp)
  obtain ⟨h_two, -⟩ := mellinConvergent_and_differentiableAt (s := 2) h_bound h_meas (by simp)
  have h_integrand (z : ℂ) (hz : z.re ∈ Icc (2⁻¹ : ℝ) 2) (t : ℝ) (ht : 0 < t) :
      ‖(t : ℂ) ^ (z - 1) • f t‖ ≤
        ‖(t : ℂ) ^ ((2⁻¹ : ℂ) - 1) • f t‖ + ‖(t : ℂ) ^ ((2 : ℂ) - 1) • f t‖ := by
    have h_pow : t ^ (z.re - 1) ≤ t ^ ((2⁻¹ : ℝ) - 1) + t ^ ((2 : ℝ) - 1) := by
      obtain h | h := le_total t 1
      · exact le_add_of_le_of_nonneg
          (rpow_le_rpow_of_exponent_ge ht h (by linarith [hz.1])) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (rpow_le_rpow_of_exponent_le h (by linarith [hz.2]))
    simpa [norm_cpow_eq_rpow_re_of_pos ht, ← add_mul] using
      mul_le_mul_of_nonneg_right h_pow (norm_nonneg (f t))
  exact ⟨fun z hz ↦
      (mellinConvergent_and_differentiableAt h_bound h_meas hz).2.differentiableWithinAt,
    _, fun z hz ↦ norm_integral_le_of_norm_le (h_half.norm.add h_two.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioi (h_integrand z hz))⟩

/-- For `t ≥ 0` the weight `w(t) = t ^ j e^(-π t²)` satisfies `|w(t)| ≤ 3 e^(-2t)`. -/
lemma norm_gaussianMonomial_le (ht : 0 ≤ t) : ‖gaussianMonomial j t‖ ≤ 3 * rexp (-t) ^ 2 := by
  have h_pow : t ^ j.val ≤ rexp t :=
    calc t ^ j.val ≤ t + 1 := by fin_cases j <;> simp [ht]
      _ ≤ rexp t := add_one_le_exp t
  -- As `π > 3`, this follows from `3 t² - 3 t + 1 = 3 (t - 1/2)² + 1/4 ≥ 0`.
  have h_exp : t + -π * t ^ 2 ≤ 1 + (-t + -t) := by
    nlinarith [pi_gt_three, sq_nonneg (t - 2⁻¹), sq_nonneg t]
  calc ‖gaussianMonomial j t‖ = t ^ j.val * rexp (-π * t ^ 2) := by
        simp [gaussianMonomial, abs_of_nonneg ht]
    _ ≤ rexp t * rexp (-π * t ^ 2) := by gcongr
    _ ≤ rexp (1 + (-t + -t)) := by grw [← Real.exp_add, h_exp]
    _ = rexp 1 * rexp (-t) ^ 2 := by rw [Real.exp_add, Real.exp_add, sq]
    _ ≤ 3 * rexp (-t) ^ 2 := by grw [exp_one_lt_three]

/-- If `|c(n)| ≤ 1` and `t > 0`, the series `∑_{n ≥ 1} c(n) w(n t)`, with
`w(z) = z ^ j e^(-π z²)`, converges and is at most `3 e^(-t) / t` in absolute value. -/
lemma summable_and_norm_gaussianTheta_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (ht : 0 < t) :
    (Summable fun n : ℕ+ ↦ c n * gaussianMonomial j (n * t)) ∧
      ‖gaussianTheta j c t‖ ≤ 3 * rexp (-t) / t := by
  -- By `norm_gaussianMonomial_le` the terms are bounded by those of the geometric series
  -- `∑ 3 r ^ n`, `r = e^(-2t)`.
  let r : ℝ := rexp (-t) ^ 2
  have hr : |r| < 1 := by simpa [r] using ht
  have h_geom : HasSum (fun n : ℕ+ ↦ 3 * r ^ (n : ℕ)) (3 * (1 - r)⁻¹ - 3) :=
    (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ 3 * r ^ n)).2 <| by
      simpa using (hasSum_nat_add_iff' 1).2 ((hasSum_geometric_of_abs_lt_one hr).mul_left 3)
  have h_term (n : ℕ+) : ‖c n * gaussianMonomial j (n * t)‖ ≤ 3 * r ^ (n : ℕ) := by
    grw [norm_mul, hc, norm_real, norm_gaussianMonomial_le (by positivity)]
    simp [r, ← Real.exp_nat_mul, field]
  -- As `t + 1 ≤ e^t`, we have `(t + e^(-t)) e^(-t) ≤ 1`.
  have h_mul_exp_le : t * rexp (-t) ≤ 1 - r := by
    nlinarith [add_one_le_exp t, exp_pos (-t), exp_le_one_iff.2 (neg_nonpos.2 ht.le),
      show rexp t * rexp (-t) = 1 by simp [← Real.exp_add]]
  have h_sum : 3 * (1 - r)⁻¹ - 3 ≤ 3 * rexp (-t) / t := by
    have h_one_sub : 0 < 1 - r := (mul_pos ht (exp_pos _)).trans_le h_mul_exp_le
    calc 3 * (1 - r)⁻¹ - 3 = 3 * r / (1 - r) := by field
      _ ≤ 3 * r / (t * rexp (-t)) := by gcongr
      _ = 3 * rexp (-t) / t := by simp [r, field]
  exact ⟨h_geom.summable.of_norm_bounded h_term, (tsum_of_norm_bounded h_geom h_term).trans h_sum⟩

/-- The absolute value of `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)` is `u ^ (1/2)` times that of
the sum. -/
lemma norm_thetaSeries (u : ℝ) : ‖thetaSeries j c u‖ = √u * ‖gaussianTheta j c u‖ := by
  rw [thetaSeries, norm_mul, norm_real, norm_of_nonneg (sqrt_nonneg u)]

/-- The trivial bound: if `|c(n)| ≤ 1` and `t > 0`, then the theta series
`θ(t) = t ^ (1/2) ∑_{n ≥ 1} c(n) w(n t)` is at most `3 t ^ (-1/2) e^(-t)` in absolute value. -/
lemma norm_thetaSeries_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (ht : 0 < t) :
    ‖thetaSeries j c t‖ ≤ 3 * rexp (-t) / √t :=
  calc ‖thetaSeries j c t‖ ≤ √t * (3 * rexp (-t) / t) := by
        grw [norm_thetaSeries, (summable_and_norm_gaussianTheta_le hc ht).2]
    _ = 3 * rexp (-t) * (√t / t) := by ring
    _ = 3 * rexp (-t) / √t := by rw [sqrt_div_self', mul_one_div]

/-- For `|c(n)| ≤ 1` and `r > 0` the integral `∫_r^∞ |θ(u)| du / u` converges, by the trivial bound
on `θ`. -/
lemma integrableOn_norm_thetaSeries_div (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ ‖thetaSeries j c u‖ / u) (Ioi r) := by
  have h_majorant : IntegrableOn (fun u : ℝ ↦ 3 * rexp (-u) / √r / r) (Ioi r) :=
    (((integrableOn_exp_neg_Ioi r).const_mul 3).div_const √r).div_const r
  have h_le (u : ℝ) (hu : r < u) : ‖‖thetaSeries j c u‖ / u‖ ≤ 3 * rexp (-u) / √r / r := by
    have hu_pos : 0 < u := hr.trans hu
    grw [norm_of_nonneg (by positivity), norm_thetaSeries_le hc hu_pos]
    gcongr
  exact h_majorant.mono' (measurable_thetaSeries.norm.div measurable_id).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi h_le)

/-- For `t > 0` we have `t ^ (s - 1/2 - 1) θ(t) = t ^ (s - 1) ∑_{n ≥ 1} c(n) w(n t)`: the
integrands of the Mellin transforms of `θ` at `s - 1/2` and of the series at `s` agree. -/
lemma cpow_smul_thetaSeries (s : ℂ) (ht : 0 < t) :
    (t : ℂ) ^ (s - 2⁻¹ - 1) • thetaSeries j c t = (t : ℂ) ^ (s - 1) • gaussianTheta j c t := by
  have h_sqrt : (√t : ℂ) = t ^ (2⁻¹ : ℂ) := by simp [sqrt_eq_rpow, ofReal_cpow ht.le]
  rw [thetaSeries, h_sqrt, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← cpow_add _ _ (ofReal_ne_zero.2 ht.ne')]
  ring_nf

/-- The Mellin transform of `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)` at `s - 1/2` is that of the sum
at `s`. -/
lemma mellin_thetaSeries_sub_half (s : ℂ) :
    mellin (thetaSeries j c) (s - 2⁻¹) = mellin (gaussianTheta j c) s :=
  setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ cpow_smul_thetaSeries s ht

/-- By the substitution `u = t²`, the Mellin transform of `t ^ k F(t²)` at `s` is half that of
`F` at `(s + k) / 2`. -/
lemma mellin_pow_mul_comp_sq (F : ℝ → ℂ) (k : ℕ) (s : ℂ) :
    mellin (fun t : ℝ ↦ t ^ k * F (t ^ 2)) s = mellin F ((s + k) / 2) / 2 := by
  trans mellin (fun t : ℝ ↦ F (t ^ 2)) (s + k)
  · simpa using mellin_cpow_smul (fun t : ℝ ↦ F (t ^ 2)) s k
  · simpa [field] using mellin_comp_rpow F (s + k) 2

/-- For `re s > 0` the Mellin transform `Γ_j` of `w(z) = z ^ j e^(-π z²)` is
`Γ_j(s) = π ^ (-(s + j) / 2) Γ((s + j) / 2) / 2`. -/
lemma gaussianMellin_eq (hs : 0 < s.re) : gaussianMellin j s = Gammaℝ (s + j.val) / 2 := by
  -- `w(t) = t ^ j F(t²)` with `F(u) = e^(-π u)`, a series of Gaussians with a single term.
  let F (u : ℝ) : ℂ := rexp (-π * u)
  have h_re : 0 < (s + j.val).re := by simpa using hs.trans_le (by simp)
  have h_single : HasSum (fun _ : Unit ↦ Gammaℝ (s + j.val)) (mellin F ((s + j.val) / 2)) := by
    simpa using hasSum_mellin_pi_mul_sq (a := 1) (r := 1) (F := F) h_re (by simp [F]) .of_finite
  rw [(hasSum_unique _).unique h_single, ← mellin_pow_mul_comp_sq]
  simp [gaussianMellin, gaussianMonomial, F]

/-- Integration term by term: if `|c(n)| ≤ 1` and `re s > 1`, the Mellin transform of
`∑_{n ≥ 1} c(n) w(n u)` at `s` is `Γ_j(s) L(s, c)`, where `Γ_j` is the Mellin transform of the
weight `w(z) = z ^ j e^(-π z²)`. -/
lemma mellin_gaussianTheta (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hs : 1 < s.re) :
    mellin (gaussianTheta j c) s = gaussianMellin j s * LSeries c s := by
  -- `gaussianTheta j c t = t ^ j F(t²)` with `F(u) = ∑ a(n) e^(-π n² u)`, `a(n) = c(n) n ^ j`, and
  -- the Mellin transform of `F` may be taken term by term.
  let a (n : ℕ+) : ℂ := c n * n ^ j.val
  let F (u : ℝ) : ℂ := ∑' n : ℕ+, a n * rexp (-π * n ^ 2 * u)
  have h_theta : gaussianTheta j c = fun t : ℝ ↦ t ^ j.val * F (t ^ 2) := funext fun t ↦ by
    simp [gaussianTheta, gaussianMonomial, F, a, ← tsum_mul_left, mul_pow, mul_assoc, mul_left_comm]
  have h_series (u : ℝ) (hu : 0 < u) : Summable fun n : ℕ+ ↦ a n * rexp (-π * n ^ 2 * u) :=
    ((summable_and_norm_gaussianTheta_le (j := j) hc (sqrt_pos.2 hu)).1.div_const
      (√u ^ j.val)).congr fun n ↦ by
        have h_sqrt : (√u : ℂ) ≠ 0 := ofReal_ne_zero.2 (sqrt_pos.2 hu).ne'
        simp [a, gaussianMonomial, mul_pow, mul_assoc, hu.le, field]
  have h_coeff : Summable fun n : ℕ+ ↦ ‖a n‖ / |(n : ℝ)| ^ (s + j.val).re :=
    (summable_pnat_iff_summable_nat.2 (summable_nat_rpow_inv.2 hs)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ by simp [a, rpow_add, field, hc]
  have h_re : 0 < (s + j.val).re := by simpa using (one_pos.trans hs).trans_le (by simp)
  have h_mellin : HasSum (fun n : ℕ+ ↦ Gammaℝ (s + j.val) * a n / |(n : ℝ)| ^ (s + j.val))
      (mellin F ((s + j.val) / 2)) :=
    hasSum_mellin_pi_mul_sq h_re (fun u hu ↦ by simpa [F] using (h_series u hu).hasSum) h_coeff
  have h_term (n : ℕ+) : Gammaℝ (s + j.val) * a n / |(n : ℝ)| ^ (s + j.val) / 2 =
      gaussianMellin j s * LSeries.term c s n := by
    simp [gaussianMellin_eq (one_pos.trans hs), a, cpow_add, field]
  calc mellin (gaussianTheta j c) s = mellin F ((s + j.val) / 2) / 2 := by
        rw [h_theta, mellin_pow_mul_comp_sq]
    _ = ∑' n : ℕ+, gaussianMellin j s * LSeries.term c s n := by
        rw [← h_mellin.tsum_eq, ← tsum_div_const, tsum_congr h_term]
    _ = gaussianMellin j s * LSeries c s := by
        rw [tsum_mul_left, tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero c s), LSeries]

/-- Riemann's formula `∫_0^∞ θ(u) u ^ (s - 1/2) du / u = Γ_j(s) L(s, c)` for `re s > 1` and
`|c(n)| ≤ 1`, where `θ` is the theta series of `c` and `Γ_j` the Mellin transform of its weight
`w(z) = z ^ j e^(-π z²)`. -/
lemma mellin_thetaSeries (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hs : 1 < s.re) :
    mellin (thetaSeries j c) (s - 2⁻¹) = gaussianMellin j s * LSeries c s := by
  rw [mellin_thetaSeries_sub_half, mellin_gaussianTheta hc hs]

/-- If `|c(n)| ≤ 1` for all `n`, then also `|c(n) μ(n)| ≤ 1`, where `μ` is the Möbius function. -/
lemma norm_mul_moebius_le_one (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (n : ℕ) : ‖c n * μ n‖ ≤ 1 := by
  grw [norm_mul, hc, one_mul, Complex.norm_intCast, ← Int.cast_abs, abs_moebius_le_one,
    Int.cast_one]

/-- Riemann's formula for `1 / L`: if `re s > 1`, then the theta series `θ` with coefficients
`χ(n) μ(n)` satisfies `∫_0^∞ θ(u) u ^ (s - 1/2) du / u = Γ_j(s) / L(s, χ)`, where `Γ_j` is the
Mellin transform of the weight `w(z) = z ^ j e^(-π z²)`. -/
lemma mellin_thetaSeries_moebius (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    mellin (thetaSeries j fun n : ℕ ↦ χ n * μ n) (s - 2⁻¹) =
      gaussianMellin j s / χ.LFunction s := by
  have h_inv : χ.LFunction s * LSeries (fun n : ℕ ↦ χ n * μ n) s = 1 := by
    rw [χ.LFunction_eq_LSeries hs]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [mellin_thetaSeries (norm_mul_moebius_le_one fun n ↦ χ.norm_le_one n) hs,
    eq_inv_of_mul_eq_one_right h_inv, div_eq_mul_inv]

omit [NeZero q] in
/-- If `Φ : ZMod q → ℂ` has parity `j` and vanishes at `0`, then the sum of `Φ(n) w(n t)` over `ℤ`,
where `w(z) = z ^ j e^(-π z²)`, is twice the sum over `n ≥ 1` that defines `gaussianTheta`. -/
lemma two_mul_gaussianTheta (t : ℝ) {Φ : ZMod q → ℂ} {S : ℂ}
    (h_parity : ∀ x : ZMod q, Φ (-x) = (-1) ^ j.val * Φ x) (h_zero : Φ 0 = 0)
    (h_sum : HasSum (fun n : ℤ ↦ Φ n * gaussianMonomial j (n * t)) S) :
    2 * gaussianTheta j (fun n : ℕ ↦ Φ n) t = S := by
  -- The terms are even in `n` and the one at `n = 0` vanishes.
  have h_even : Function.Even fun n : ℤ ↦ Φ n * gaussianMonomial j (n * t) := by
    fin_cases j <;> simp [Function.Even, gaussianMonomial, h_parity]
  rw [← h_sum.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat h_even h_sum.summable]
  simp [gaussianTheta, h_zero]

/-- Poisson summation for `w(z) = z ^ j e^(-π z²)`: for `t > 0` and real `a`,
`∑_{n ∈ ℤ} e^(2πi a n) w(n / t) = i ^ j t ∑_{n ∈ ℤ} w((n + a) t)`, both series being convergent. -/
lemma poisson_summation_gaussianMonomial (a : ℝ) (ht : 0 < t) : ∃ S : ℝ,
    HasSum (fun n : ℤ ↦ gaussianMonomial j ((n + a) * t)) S ∧
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * a * n) * gaussianMonomial j (n * t⁻¹))
      (I ^ j.val * t * S) := by
  -- Up to a factor when `j = 1`, the two sums are the theta kernels of Mathlib at `t²` and
  -- `1 / t²`, and the functional equations of these kernels compare them.
  have h_sq : 0 < t ^ 2 := by positivity
  fin_cases j
  · have h_fe : (cosKernel a (t ^ 2)⁻¹ : ℂ) = t * evenKernel a (t ^ 2) := by
      simp [evenKernel_functional_equation, ← rpow_natCast_mul ht.le, ht.ne']
    refine ⟨evenKernel a (t ^ 2), (hasSum_int_evenKernel a h_sq).congr_fun fun n ↦ ?_, ?_⟩
    · simp [gaussianMonomial, mul_pow, mul_assoc]
    · simpa [gaussianMonomial, mul_pow, mul_assoc, h_fe] using
        hasSum_int_cosKernel a (inv_pos.2 h_sq)
  · have h_fe : I / t * sinKernel a (t ^ 2)⁻¹ = I * t * (t * oddKernel a (t ^ 2)) := by
      simp [oddKernel_functional_equation, ← rpow_natCast_mul ht.le, field, mul_div_cancel₀]
    refine ⟨t * oddKernel a (t ^ 2),
      ((hasSum_int_oddKernel a h_sq).mul_left t).congr_fun fun n ↦ ?_, ?_⟩
    · simp [gaussianMonomial, mul_pow, field]
    · -- Termwise `(I / t) (-I n) = n / t`, the factor in front of the Gaussian in `w(n / t)`.
      have h_dual := (hasSum_int_sinKernel a (inv_pos.2 h_sq)).mul_left (I / t)
      rw [h_fe] at h_dual
      simpa using h_dual.congr_fun fun n ↦ by simp [gaussianMonomial, mul_pow, mul_assoc, field]

/-- The Mellin transform `Γ_j` of the weight `w(z) = z ^ j e^(-π z²)` is holomorphic in
`re s > 0` and bounded on `1/2 ≤ re s ≤ 2`. -/
lemma gaussianMellin_differentiableOn_and_bdd :
    DifferentiableOn ℂ (gaussianMellin j) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Icc 2⁻¹ 2 → ‖gaussianMellin j z‖ ≤ G := by
  have h_bound (t : ℝ) (ht : 0 < t) : ‖(gaussianMonomial j t : ℂ)‖ ≤ 3 * rexp (-t) := by
    grw [norm_real, norm_gaussianMonomial_le ht.le,
      pow_le_of_le_one (exp_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 ht.le)) two_ne_zero]
  exact mellin_differentiableOn_and_bounded h_bound (by fun_prop [gaussianMonomial])

/-- On a compact subset `K` of the half plane `re s > 0` the Mellin transform `Γ_j` of
`w(z) = z ^ j e^(-π z²)` is bounded away from zero in absolute value. -/
lemma exists_pos_le_norm_gaussianMellin {K : Set ℂ} (hK : IsCompact K)
    (h_re : ∀ s ∈ K, 0 < s.re) : ∃ c > (0 : ℝ), ∀ s ∈ K, c ≤ ‖gaussianMellin j s‖ := by
  -- `Γ_j` is continuous, and has no zero as `Gammaℝ` has none.
  refine hK.exists_forall_le'
    (gaussianMellin_differentiableOn_and_bdd.1.continuousOn.mono h_re).norm fun s hs ↦ ?_
  have h_re_add : 0 < (s + j.val).re := by simpa using (h_re s hs).trans_le (by simp)
  simp [gaussianMellin_eq (h_re s hs), Gammaℝ_ne_zero_of_re_pos h_re_add]

/-- A sum over `ℤ` may be taken class by class modulo `q`: if `∑_m w((m + a / q) q t) = S a` for
every class `a`, where `w` is `gaussianMonomial j`, then `∑_n Φ(n) w(n t) = ∑_a Φ(a) S a`. -/
lemma hasSum_mul_gaussianMonomial_of_classes (Φ : ZMod q → ℂ) {S : ZMod q → ℝ}
    (h_class : ∀ a : ZMod q,
      HasSum (fun m : ℤ ↦ gaussianMonomial j ((m + a.val / q) * (q * t))) (S a)) :
    HasSum (fun n : ℤ ↦ Φ n * gaussianMonomial j (n * t)) (∑ a : ZMod q, Φ a * S a) := by
  have h_range (a : ZMod q) : HasSum
      (fun n : ℤ ↦ if n = a then Φ n * gaussianMonomial j (n * t) else 0) (Φ a * S a) := by
    -- The class of `a` is the range of `m ↦ a + q m`.
    have h_inj : (fun m : ℤ ↦ ZMod.cast a + q * m).Injective := fun _ _ ↦ by simp [NeZero.ne q]
    have h_outside (n : ℤ) (hn : n ∉ range fun m : ℤ ↦ ZMod.cast a + q * m) :
        (if n = a then Φ n * gaussianMonomial j (n * t) else 0 : ℂ) = 0 := by
      simp_all [intCast_eq_iff, ne_comm]
    refine (h_inj.hasSum_iff h_outside).1
      (((hasSum_ofReal.2 (h_class a)).mul_left (Φ a)).congr_fun fun m ↦ ?_)
    have h_mod : ((ZMod.cast a + q * m : ℤ) : ZMod q) = a := by simp
    have h_arg : ((ZMod.cast a + q * m : ℤ) : ℝ) * t = (m + a.val / q) * (q * t) := by
      have hq : (q : ℝ) ≠ 0 := NeZero.ne _
      simp [field]; ring
    rw [Function.comp_apply, ite_eq_left h_mod, h_mod, h_arg]
  simpa using hasSum_sum fun (a : ZMod q) (_ : a ∈ Finset.univ) ↦ h_range a

/-- If `∑_n e^(2πi a n / q) w(n / (q t)) = i ^ j q t S a` for every class `a` modulo `q`, where `w`
is `gaussianMonomial j`, then `∑_n 𝓕⁻ Φ(n) w(n / (q t)) = i ^ j t ∑_a Φ(a) S a`, as
`𝓕⁻ Φ(n) = q⁻¹ ∑_a Φ(a) e^(2πi a n / q)`. Here `n` runs over `ℤ` and `a` over `ZMod q`. -/
lemma hasSum_invDFT_mul_gaussianMonomial (Φ : ZMod q → ℂ) {S : ZMod q → ℝ}
    (h_dual : ∀ a : ZMod q,
      HasSum (fun n : ℤ ↦
          cexp (2 * π * I * (a.val / q : ℝ) * n) * gaussianMonomial j (n * (q * t)⁻¹))
        (I ^ j.val * (q * t : ℝ) * S a)) :
    HasSum (fun n : ℤ ↦ 𝓕⁻ Φ n * gaussianMonomial j (n * (q * t)⁻¹))
      (I ^ j.val * t * ∑ a : ZMod q, Φ a * S a) := by
  have h_char (a : ZMod q) (n : ℤ) :
      stdAddChar (a * (n : ZMod q)) = cexp (2 * π * I * (a.val / q : ℝ) * n) := by
    rw [← zsmul_eq_mul', AddChar.map_zsmul_eq_zpow, stdAddChar_apply, toCircle_apply, ← exp_int_mul]
    push_cast
    ring_nf
  have h_value : (∑ a : ZMod q, Φ a * (I ^ j.val * (q * t : ℝ) * S a)) / q =
      I ^ j.val * t * ∑ a : ZMod q, Φ a * S a := by
    have hq : (q : ℂ) ≠ 0 := NeZero.ne _
    simp [mul_left_comm (Φ _), ← Finset.mul_sum, field]
  rw [← h_value]
  refine ((hasSum_sum fun a _ ↦ (h_dual a).mul_left (Φ a)).div_const q).congr_fun fun n ↦ ?_
  simp only [invDFT_apply, h_char, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- For a Dirichlet character `χ ≠ 1` modulo `q` of parity `j ∈ {0, 1}`, primitive or not, Poisson
summation in the classes modulo `q` gives `t |∑ χ(n) w(n t)| = |∑ 𝓕⁻ χ(n) w(n / (q t))|` for
`t > 0`, where `w(z) = z ^ j e^(-π z²)`, the sums are over `n ≥ 1` (`gaussianTheta`) and
`𝓕⁻ χ(n) = q⁻¹ ∑_a χ(a) e^(2πi a n / q)`. -/
lemma gaussianTheta_poisson_summation (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (ht : 0 < t) :
    t * ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ =
      ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹‖ := by
  -- Apply `poisson_summation_gaussianMonomial` to each class `a` mod `q`, with shift `a / q` and
  -- scale `q t`, multiply by `χ(a)` and add up over `a`. The first sums give
  -- `∑_{n ∈ ℤ} χ(n) w(n t)`, the second `q ∑_{n ∈ ℤ} 𝓕⁻ χ(n) w(n / (q t))`.
  have h_parity (x : ZMod q) : χ (-x) = (-1) ^ j.val * χ x := by
    rw [← hχ_parity, ← map_mul, neg_one_mul]
  have h_poisson (a : ZMod q) : ∃ S : ℝ,
      HasSum (fun n : ℤ ↦ gaussianMonomial j ((n + a.val / q) * (q * t))) S ∧
      HasSum (fun n : ℤ ↦
          cexp (2 * π * I * (a.val / q : ℝ) * n) * gaussianMonomial j (n * (q * t)⁻¹))
        (I ^ j.val * (q * t : ℝ) * S) :=
    poisson_summation_gaussianMonomial (a.val / q) (mul_pos (Nat.cast_pos.2 (NeZero.pos q)) ht)
  choose S h_class h_dual using h_poisson
  -- Both `χ` and `𝓕⁻ χ` have parity `j` and vanish at `0`.
  have h_parity_dual (n : ZMod q) : 𝓕⁻ χ (-n) = (-1) ^ j.val * 𝓕⁻ χ n := by
    simp_rw [invDFT_apply', ← congrFun (dft_comp_neg χ) (-n), h_parity, dft_const_mul]
    ring
  have h_zero_dual : 𝓕⁻ χ 0 = 0 := by simp [invDFT_apply, χ.sum_eq_zero_of_ne_one hχ_ne]
  have h_sum : 2 * gaussianTheta j (fun n : ℕ ↦ χ n) t = ∑ a : ZMod q, χ a * S a :=
    two_mul_gaussianTheta t h_parity (χ.map_zero' (hχ_ne ∘ χ.level_one'))
      (hasSum_mul_gaussianMonomial_of_classes χ h_class)
  have h_sum_dual : 2 * gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹ =
      I ^ j.val * t * ∑ a : ZMod q, χ a * S a :=
    two_mul_gaussianTheta _ h_parity_dual h_zero_dual
      (hasSum_invDFT_mul_gaussianMonomial χ h_dual)
  have h_eq : gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹ =
      I ^ j.val * t * gaussianTheta j (fun n : ℕ ↦ χ n) t := by
    linear_combination h_sum_dual / 2 - I ^ j.val * t / 2 * h_sum
  rw [h_eq]
  simp [abs_of_pos ht]

/-- **Symmetry.** For primitive `χ ≠ 1` of conductor `q` with `χ(-1) = (-1) ^ j` and `t > 0` we have
`|θ_χ(t)| = |θ_χ(1 / (q t))|`, where `θ_χ(u) = u ^ (1/2) ∑_{n ≥ 1} χ(n) (n u) ^ j e^(-π n² u²)` is
`thetaSeries`. This is the functional equation of the theta series of a primitive character, in
absolute value. -/
theorem norm_thetaSeries_inv (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hχ : χ.IsPrimitive) (ht : 0 < t) :
    ‖thetaSeries j (fun n : ℕ ↦ χ n) (q * t)⁻¹‖ = ‖thetaSeries j (fun n : ℕ ↦ χ n) t‖ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  -- `q 𝓕⁻ χ` is a Gauss sum, of modulus `√q`, times the conjugate of `χ`, and `w` is real.
  have h_dual (u : ℝ) : √q * ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) u‖ =
      ‖gaussianTheta j (fun n : ℕ ↦ χ n) u‖ := by
    have h_coeff (n : ZMod q) : 𝓕⁻ χ n = (q : ℂ)⁻¹ * gaussSum χ stdAddChar * star (χ n) := by
      rw [invDFT_apply', hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg, smul_eq_mul,
        χ.star_apply', mul_comm (χ⁻¹ n), mul_assoc]
    have h_theta : gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) u =
        (q : ℂ)⁻¹ * gaussSum χ stdAddChar * star (gaussianTheta j (fun n : ℕ ↦ χ n) u) := by
      simp [gaussianTheta, tsum_star, h_coeff, mul_assoc, ← tsum_mul_left]
    simp [h_theta, norm_gaussSum_of_isPrimitive hχ, field]
  rw [norm_thetaSeries, norm_thetaSeries, ← h_dual,
    ← gaussianTheta_poisson_summation hχ_ne hχ_parity ht, sqrt_inv, sqrt_mul hq.le]
  simp [field, sq_sqrt ht.le]

/-- For `χ ≠ 1` of parity `j ∈ {0, 1}` modulo `q` and `t > 0` the sum `∑_{n ≥ 1} χ(n) w(n t)`, with
`w(z) = z ^ j e^(-π z²)`, has absolute value at most `3 e q e^(-t)`: trivially for `t ≥ 1`, by
Poisson summation for `t ≤ 1`. The character need not be primitive. -/
lemma norm_gaussianTheta_char_le (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (ht : 0 < t) : ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ ≤ 3 * q * rexp 1 * rexp (-t) := by
  obtain h | h := le_total 1 t
  · calc ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ ≤ 3 * rexp (-t) / t :=
        (summable_and_norm_gaussianTheta_le (fun n ↦ χ.norm_le_one n) ht).2
      _ ≤ 3 * q * rexp 1 * rexp (-t) := by
        grw [div_le_self (by positivity) h, ← NeZero.one_le (n := q)]
        bound
  -- For `t ≤ 1` pass to `𝓕⁻ χ`, an average of numbers of modulus at most `1`.
  have h_dft (n : ℕ) : ‖𝓕⁻ χ n‖ ≤ 1 := by
    grw [invDFT_apply, norm_smul,
      norm_sum_le_of_le (n := fun _ ↦ (1 : ℝ)) _ fun a _ ↦ by simp [χ.norm_le_one]]
    simp [NeZero.ne q]
  have h_pos : 0 < (q * t)⁻¹ := inv_pos.2 (mul_pos (Nat.cast_pos.2 (NeZero.pos q)) ht)
  refine le_of_mul_le_mul_left ?_ ht
  calc t * ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖
    _ = ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹‖ :=
      gaussianTheta_poisson_summation hχ_ne hχ_parity ht
    _ ≤ 3 * rexp (-(q * t)⁻¹) / (q * t)⁻¹ := (summable_and_norm_gaussianTheta_le h_dft h_pos).2
    _ ≤ 3 * rexp (1 - t) / (q * t)⁻¹ := by gcongr; linarith
    _ = t * (3 * q * rexp 1 * rexp (-t)) := by simp [sub_eq_add_neg, Real.exp_add, field]

/-- For `χ ≠ 1` of parity `j` and `re s > 0`, the Mellin transform of `∑_{n ≥ 1} χ(n) w(n u)` at `s`
is `Γ_j(s) L(s, χ)`, where `Γ_j` is the Mellin transform of `w(z) = z ^ j e^(-π z²)`. This extends
`mellin_gaussianTheta` by analytic continuation. -/
lemma mellin_gaussianTheta_char (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hs : 0 < s.re) :
    mellin (gaussianTheta j fun n : ℕ ↦ χ n) s = gaussianMellin j s * χ.LFunction s := by
  -- Both sides are holomorphic for `re s > 0` and agree for `re s > 1` by `mellin_gaussianTheta`.
  let f : ℂ → ℂ := mellin (gaussianTheta j fun n : ℕ ↦ χ n)
  let g (z : ℂ) : ℂ := gaussianMellin j z * χ.LFunction z
  have hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re} :=
    (mellin_differentiableOn_and_bounded
      (fun _ ↦ norm_gaussianTheta_char_le hχ_ne hχ_parity) measurable_gaussianTheta).1
  have hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} :=
    gaussianMellin_differentiableOn_and_bdd.1.mul (by fun_prop)
  have h_near_two : f =ᶠ[nhds 2] g := .mono ((isOpen_re_gt 1).mem_nhds (by simp)) fun z hz ↦ by
    simp only [f, g, mellin_gaussianTheta (fun n ↦ χ.norm_le_one n) hz, χ.LFunction_eq_LSeries hz]
  exact (hf.analyticOnNhd (isOpen_re_gt 0)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (isOpen_re_gt 0)) (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) h_near_two hs

/-- **Riemann's formula.** For `χ ≠ 1` with `χ(-1) = (-1) ^ j` and `re s > 0` the
identity `∫_0^∞ θ_χ(u) u ^ (s - 1/2) du / u = Γ_j(s) L(s, χ)` holds with absolute convergence
(`HasMellin`), where `θ_χ` is `thetaSeries` and `Γ_j` the Mellin transform of
`z ^ j e^(-π z²)`. -/
theorem hasMellin_thetaSeries_char (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hs : 0 < s.re) :
    HasMellin (thetaSeries j fun n : ℕ ↦ χ n) (s - 2⁻¹)
      (gaussianMellin j s * χ.LFunction s) := by
  have h_conv : MellinConvergent (gaussianTheta j fun n : ℕ ↦ χ n) s :=
    (mellinConvergent_and_differentiableAt (fun _ ↦ norm_gaussianTheta_char_le hχ_ne hχ_parity)
      measurable_gaussianTheta hs).1
  refine ⟨h_conv.congr_fun (fun _ ht ↦ (cpow_smul_thetaSeries s ht).symm) measurableSet_Ioi, ?_⟩
  rw [mellin_thetaSeries_sub_half, mellin_gaussianTheta_char hχ_ne hχ_parity hs]

/-- For `b, r > 0` with `1 / (b r) = r`, the map `u ↦ 1 / (b u)` takes the interval `(0, r)` onto
`(r, ∞)`. -/
lemma image_inv_const_mul_Ioo {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (h_fix : (b * r)⁻¹ = r) :
    (fun u : ℝ ↦ (b * u)⁻¹) '' Ioo 0 r = Ioi r := by
  ext v
  refine ⟨?_, fun (hv : r < v) ↦ ?_⟩
  · rintro ⟨u, ⟨hu, hur⟩, rfl⟩
    exact h_fix.ge.trans_lt (inv_strictAnti₀ (mul_pos hb hu) (mul_lt_mul_of_pos_left hur hb))
  have hv_pos : 0 < v := hr.trans hv
  exact ⟨(b * v)⁻¹, ⟨by positivity, (inv_strictAnti₀ (by positivity) (by gcongr)).trans_eq h_fix⟩,
    by field⟩

/-- The fold: for primitive `χ ≠ 1` of conductor `q` with `χ(-1) = (-1) ^ j`,
`∫_0^∞ |θ_χ(u)| du / u = 2 ∫_{q ^ (-1/2)}^∞ |θ_χ(u)| du / u`, where
`θ_χ(u) = u ^ (1/2) ∑_{n ≥ 1} χ(n) (n u) ^ j e^(-π n² u²)` is `thetaSeries`. -/
lemma integral_norm_thetaSeries_div (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hχ : χ.IsPrimitive) :
    ∫ u : ℝ in Ioi 0, ‖thetaSeries j (fun n : ℕ ↦ χ n) u‖ / u =
      2 * ∫ u : ℝ in Ioi (√q)⁻¹, ‖thetaSeries j (fun n : ℕ ↦ χ n) u‖ / u := by
  -- The map `u ↦ 1 / (q u)` has the fixed point `r = q ^ (-1/2)` and preserves `du / u` and
  -- `|θ_χ|`.
  let f (u : ℝ) : ℝ := ‖thetaSeries j (fun n : ℕ ↦ χ n) u‖ / u
  let r : ℝ := (√q)⁻¹
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hr : 0 < r := by positivity
  have h_fix : (q * r)⁻¹ = r := by rw [← div_eq_mul_inv, div_sqrt]
  have h_int : IntegrableOn f (Ioi 0) := by
    refine (hasMellin_thetaSeries_char hχ_ne hχ_parity (s := 2⁻¹) (by simp)).1.norm.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
    simp [f, cpow_neg_one, abs_of_pos hu, div_eq_inv_mul]
  have h_deriv (u : ℝ) (hu : u ∈ Ioo 0 r) :
      HasDerivWithinAt (fun u : ℝ ↦ (q * u)⁻¹) (-q / (q * u) ^ 2) (Ioo 0 r) u :=
    (hasDerivAt_const_mul _).hasDerivWithinAt.fun_inv (mul_pos hq hu.1).ne'
  have h_inj : InjOn (fun u : ℝ ↦ (q * u)⁻¹) (Ioo 0 r) := fun u _ v _ h ↦ by simp_all [hq.ne']
  have h_invariant (u : ℝ) (hu : u ∈ Ioo 0 r) : |-q / (q * u) ^ 2| • f (q * u)⁻¹ = f u := by
    have hu_pos : 0 < u := hu.1
    simp only [f, norm_thetaSeries_inv hχ_ne hχ_parity hχ hu_pos, neg_div, abs_neg, smul_eq_mul]
    rw [abs_of_pos (by positivity)]
    field
  have h_fold : ∫ u : ℝ in Ioi r, f u = ∫ u : ℝ in Ioc 0 r, f u := by
    rw [← image_inv_const_mul_Ioo hq hr h_fix,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo h_deriv h_inj,
      setIntegral_congr_fun measurableSet_Ioo h_invariant, integral_Ioc_eq_integral_Ioo]
  calc ∫ u : ℝ in Ioi 0, f u = (∫ u : ℝ in Ioc 0 r, f u) + ∫ u : ℝ in Ioi r, f u := by
        rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (h_int.mono_set Ioc_subset_Ioi_self) (h_int.mono_set (Ioi_subset_Ioi hr.le)),
          Ioc_union_Ioi_eq_Ioi hr.le]
    _ = 2 * ∫ u : ℝ in Ioi r, f u := by rw [← h_fold, two_mul]

end New

end

end

section

/-!
# Quadratic twists, polar functions and logarithmic derivatives of Dirichlet L-functions

This part shows that the twist of a Dirichlet character by the Legendre symbol of an odd prime not
dividing the modulus is not principal. It defines `New.IsPolar`, the condition that a Laplace-type
transform of an error term continues meromorphically with at most simple poles in the right
half-plane. It also expresses `∑ χ(n) Λ(n) n^{-s}` through the logarithmic derivative of
`New.entireL χ` and identifies the residues of that logarithmic derivative with the orders of the
zeros of `New.entireL χ`.

## Main definitions and results

* `New.quadTwist_ne_one`: the twist of a character modulo `N` by the Legendre symbol `(·/d)`, for an
  odd prime `d` prime to `N`, is not principal.
* `New.IsPolar`: `E` is measurable, `|E v| ≤ C e^v` for `v ≥ 0`, and `∫₀^∞ E(v) e^{(1-s)v} dv`
  continues to a meromorphic function of `s` with at most simple poles of residue `r ρ` in
  `re ρ > 0`.
* `New.LSeriesHasSum_mul_vonMangoldt`: `∑ χ(n) Λ(n) n^{-s}` in terms of the logarithmic derivative
  of `New.entireL χ`.
* `New.tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt`: the residues of that logarithmic
  derivative are the orders of the zeros of `New.entireL χ`.

Notions from other files:
* `New.entireL`: The entire function equal to L(s, χ) if χ is not principal, and to the continuation
  of (s − 1)L(s, χ) if χ is principal.

## Relation to the literature

Known; see `Lib.Analytic.Landau` for sources.
-/

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

namespace New

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-! ### The quadratic twist of a character -/

/-- The twist of `χ` by the Legendre symbol takes the value `χ(n) (n/d)` at an integer `n`. -/
lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n := by
  -- Both sides vanish unless `n` is prime to `N` and to `d`; then the change of level keeps values.
  rw [show (legendreSym d n : ℂ) = (chiK d).ringHomComp (algebraMap ℤ ℂ) n from rfl]
  by_cases h_cop : IsCoprime n (N * d : ℕ)
  · rw [quadTwist, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h_cop,
      changeLevel_eq_cast_of_dvd' _ _ h_cop]
  · rw [(apply_eq_zero_iff (quadTwist χ d) n).2 h_cop, zero_eq_mul, apply_eq_zero_iff,
      apply_eq_zero_iff]
    rwa [Nat.cast_mul, IsCoprime.mul_right_iff, not_and_or] at h_cop

/-- For a Dirichlet character `χ` mod `N` and an odd prime `d` coprime to `N`, the twist of `χ` by
the Legendre symbol `(·/d)`, a character mod `N * d`, is not principal. -/
lemma quadTwist_ne_one (hd : d ≠ 2) (hN : N.Coprime d) : quadTwist χ d ≠ 1 := by
  -- Take a non-residue `a` mod `d`, and `n` with `n ≡ 1` mod `N` and `n ≡ a` mod `d`. The twist is
  -- `-1` at `n`, while a value `x` of the trivial character satisfies `x * x = x`.
  intro h_one
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, (hn_N : n ≡ 1 [MOD N]), (hn_d : n ≡ a.val [MOD d])⟩ := chineseRemainder hN 1 a.val
  have hn_one : (n : ZMod N) = 1 := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_N
  have hn_a : (n : ZMod d) = a := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_d
  have h_val : quadTwist χ d n = -1 := by
    simpa [hn_one, legendreSym, hn_a, ha] using quadTwist_apply χ d n
  have h_sq : quadTwist χ d n * quadTwist χ d n = quadTwist χ d n := by
    simp [← MulChar.mul_apply, h_one]
  norm_num [h_val] at h_sq

/-! ### Polar functions and Laplace integrals -/

/-- `E` is measurable, `|E v| ≤ C e^v` for all `v ≥ 0`, and its transform
`∫₀^∞ E(v) e^{(1-s)v} dv` continues from `re s > 2` to a meromorphic function on `ℂ` whose poles in
`re s > 0` are at most simple; for `re ρ > 0`, `r ρ` is the residue at `ρ`, and `0` where there is
no pole. For `E(v) = R(e^v)` the transform is `∫₁^∞ R(y) y^{-s} dy`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧
  ∃ (C : ℝ) (Φ : ℂ → ℂ),
    Meromorphic Φ ∧
    -- (a) exponential growth
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    -- (b) `Φ` is the transform of `E` far to the right
    (∀ s : ℂ, 2 < re s → Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    -- (c) at most simple poles in `re ρ > 0`, with residues `r ρ`
    ∀ ρ : ℂ, 0 < re ρ → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-- If `E` is measurable and `|E v| ≤ C e^v` for `v ≥ 0`, the transform
`∫₀^∞ E(v) e^{(1-s)v} dv` converges for `re s > 2`. -/
lemma integrableOn_laplace_of_abs_le {C : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ E v * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  -- The integrand is bounded by `C * exp ((2 - re s) * v)`, whose exponent is negative.
  refine ((integrableOn_exp_mul_Ioi (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  calc
    ‖E v * cexp ((1 - s) * v)‖ = |E v| * ((1 - s.re) * v).exp := by simp [norm_exp]
    _ ≤ C * v.exp * ((1 - s.re) * v).exp := by grw [hE_growth v hv.le]
    _ = C * ((2 - s.re) * v).exp := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- For `re s > 0`, the Laplace transform of `t ^ k` at `s` is `k! / s ^ (k + 1)`. -/
lemma laplace_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  -- Differentiate `∫₀^∞ exp (z t) dt = -1 / z` (for `re z < 0`) `k` times under the integral sign,
  -- reading the integral as a moment generating function, and put `z = -s`.
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hs_neg : (-s).re < 0 := neg_neg_of_pos hs
  have h_int : (-s).re ∈ interior (integrableExpSet id μ) :=
    interior_maximal (fun a ha ↦ integrableOn_exp_mul_Ioi ha 0) isOpen_Iio hs_neg
  have h_eq : EqOn (complexMGF id μ) (fun z ↦ -z⁻¹) {z | z.re < 0} :=
    fun z hz ↦ (integral_exp_mul_complex_Ioi hz 0).trans (by simp [neg_div])
  rw [show ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = iteratedDeriv k (complexMGF id μ) (-s)
      from (iteratedDeriv_complexMGF h_int k).symm,
    h_eq.iteratedDeriv_of_isOpen (isOpen_re_lt 0) k hs_neg]
  simp [iteratedDeriv_eq_iterate, zpow_sub₀ (neg_ne_zero.2 (ne_zero_of_re_pos hs)), neg_pow s,
    field, pow_succ]

/-! ### The logarithmic derivative of a Dirichlet L-function -/

lemma analyticAt_entireL (s : ℂ) : AnalyticAt ℂ (entireL χ) s := by
  refine Differentiable.analyticAt ?_ s
  rw [entireL]
  split_ifs with hχ
  exacts [differentiable_LFunctionTrivChar₁ N, differentiable_LFunction hχ]

/-- `entireL χ` has no zero in `re s ≥ 1`. -/
lemma entireL_ne_zero (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]
  split_ifs with hχ
  · obtain rfl | hs_ne := eq_or_ne s 1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne hs_ne]
      exact mul_ne_zero (sub_ne_zero.2 hs_ne) (LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne) hs)
  · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- For `re s > 1`, the series `∑ χ(n) Λ(n) n^{-s}` has the sum `-L'/L(s, χ)`, written through
`entireL χ`, which is `L(s, χ)`, or `(s - 1) L(s, χ)` for principal `χ`. The term `1 / (s - 1)` is
present only for `χ = 1`. -/
lemma LSeriesHasSum_mul_vonMangoldt (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * Λ n) s
      ((if χ = 1 then 1 else 0) / (s - 1) - logDeriv (entireL χ) s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  -- The series is `-L' / L`; for `χ = 1` the factor `s - 1` of `entireL` adds `1 / (s - 1)` to the
  -- logarithmic derivative.
  have hs_ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  have h_series : LSeries (fun n : ℕ ↦ χ n * Λ n) s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  have hL_ne : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inr hs_ne) hs.le
  rw [h_series, entireL, logDeriv_apply]
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [ite_eq_left rfl, ite_eq_left rfl, deriv_LFunctionTrivChar₁_apply_of_ne_one N hs_ne,
      LFunctionTrivChar₁, Function.update_of_ne hs_ne, LFunctionTrivChar]
    field_simp [sub_ne_zero.2 hs_ne]
    ring
  · simp [hχ, neg_div]

/-- A function continuous at `s` has residue zero there. -/
lemma tendsto_sub_mul_of_continuousAt {f : ℂ → ℂ} (hf : ContinuousAt f s) :
    Tendsto (fun z : ℂ ↦ (z - s) * f z) (𝓝[≠] s) (𝓝 0) := by
  simpa using ((tendsto_id.sub_const s).mul hf).mono_left nhdsWithin_le_nhds

lemma analyticOrderAt_entireL_ne_top (s : ℂ) : analyticOrderAt (entireL χ) s ≠ ⊤ := by
  -- An entire function of infinite order at a point is zero, but `entireL χ 1 ≠ 0`.
  exact fun h_top ↦ entireL_ne_zero χ le_rfl
    (congrFun ((analyticOrderAt_eq_top_iff_eq_zero s (fun z => analyticAt_entireL χ z)).1 h_top) 1)

lemma analyticOrderNatAt_entireL_eq_zero_iff (s : ℂ) :
    analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0 := by
  rw [← (analyticAt_entireL χ s).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_entireL_ne_top χ s), Nat.cast_eq_zero]

/-- The logarithmic derivative of `entireL χ`, which is `L(s, χ)`, or `(s - 1) L(s, χ)` for
principal `χ`, has at most a simple pole at `s`. Its residue is the order of vanishing of
`entireL χ` at `s`. -/
lemma tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt (s : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt (entireL χ) s : ℂ)) := by
  -- Near `s` the function `entireL χ` is `(z - s) ^ n • g z` with `g s ≠ 0`.
  set n : ℕ := analyticOrderNatAt (entireL χ) s
  obtain ⟨g, hg, hg_ne, h_eq⟩ :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧ entireL χ =ᶠ[𝓝 s] fun z ↦ (z - s) ^ n • g z :=
    (analyticAt_entireL χ s).analyticOrderAt_ne_top.1 (analyticOrderAt_entireL_ne_top χ s)
  -- The logarithmic derivative is `n / (z - s) + g' / g`, and `g' / g` is continuous at `s`.
  have h_lim : Tendsto (fun z : ℂ ↦ n + (z - s) * logDeriv g z) (𝓝[≠] s) (𝓝 (n : ℂ)) := by
    have h_cont : ContinuousAt (logDeriv g) s := (hg.deriv.div hg hg_ne).continuousAt
    simpa using (tendsto_sub_mul_of_continuousAt h_cont).const_add (n : ℂ)
  refine h_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds h_eq.deriv, nhdsWithin_le_nhds h_eq,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg_ne),
    nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin]
    with z hz_deriv hz hgz hg_an (hzs : z ≠ s)
  symm
  calc
    (z - s) * logDeriv (entireL χ) z = (z - s) * logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z := by
      simp only [logDeriv_apply, hz, hz_deriv, smul_eq_mul]
    _ = (z - s) * (n / (z - s) + logDeriv g z) := by
      have h_mul : logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z =
          logDeriv (fun w : ℂ ↦ (w - s) ^ n) z + logDeriv g z :=
        logDeriv_mul z (pow_ne_zero n (sub_ne_zero.2 hzs)) hgz (by fun_prop) hg_an.differentiableAt
      rw [h_mul, logDeriv_fun_pow (by fun_prop)]
      simp [logDeriv_apply, div_eq_mul_inv]
    _ = n + (z - s) * logDeriv g z := by field_simp [sub_ne_zero.2 hzs]

end New

end

section

/-!
# Landau's lemma

This part proves Landau's lemma: the moment generating function of a measure is not analytic at
its abscissa of convergence. It applies the lemma to transforms satisfying `New.IsPolar`. Assume
a one-sided bound on the error term `E`, and assume that the residues `r x` at real `x > β` have
non-negative real part. Then the part concludes that there is no pole to the right of `β`.
Together with `Lib.Analytic.EntireLFunction`, these are the analytic tools for passing from a
one-sided bound on an error term to the absence of zeros of L-functions.

## Main definitions and results

* `New.exists_Ioi_subset_integrableExpSet_of_analyticAt`: Landau's lemma; the Laplace transform of
  a measure is not analytic at its abscissa of convergence.
* `New.IsPolar.landau`: let `β > 0`. If `E v ≤ e^{(β-1)v}` for all large `v` and `re (r x) ≥ 0`
  for real `x > β`, then `r ρ = 0` for `re ρ > β`.

Notions from other files:
* `New.IsPolar` (from `Lib.Analytic.EntireLFunction`): `E` is measurable, `|E v| ≤ C e^v` for
  `v ≥ 0`, and `∫₀^∞ E(v) e^{(1-s)v} dv` continues meromorphically with at most simple poles of
  residue `r ρ` in `re ρ > 0`.

## Relation to the literature

Known result: Landau's lemma on Dirichlet integrals of one sign. It is applied to transforms with
simple poles whose residues at real points have non-negative real part: no pole lies to the right
of the abscissa given by the one-sided bound. Source: Montgomery and Vaughan, Multiplicative
Number Theory I, 2007, Lemma 15.1 (Widder, The Laplace Transform, 1941, II Thm 5b).
-/

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

namespace New

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-! ### Landau's lemma -/

/-- Let `X ≤ 0` be measurable and let `g` be equal near a real `z` to the moment generating function
`s ↦ ∫ exp (s X) ∂μ`, which converges near `z`. If the Taylor series of `g` at `z` converges at a
real `σ ≤ z`, then the moment generating function converges at `σ`. -/
lemma mem_integrableExpSet_of_summable_taylor {μ : Measure ℝ} {X : ℝ → ℝ} (hX : Measurable X)
    (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {z σ : ℝ} (hz : z ∈ interior (integrableExpSet X μ)) {g : ℂ → ℂ}
    (hg_eq : g =ᶠ[𝓝 (z : ℂ)] complexMGF X μ) (hσ_le : σ ≤ z)
    (hg : Summable fun k : ℕ ↦ (k ! : ℂ)⁻¹ • (σ - z : ℂ) ^ k • iteratedDeriv k g z) :
    σ ∈ integrableExpSet X μ := by
  -- Expand `exp (σ X) = exp ((σ - z) X) exp (z X)` in the exponential series of the first factor.
  let term (k : ℕ) (y : ℝ) : ℝ := ((σ - z) * X y) ^ k / k ! * (z * X y).exp
  have term_nonneg (k : ℕ) (y : ℝ) : 0 ≤ term k y := by
    positivity [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hσ_le) (hX_nonpos y)]
  have tsum_term (y : ℝ) : ∑' k : ℕ, term k y = Real.exp (σ * X y) := by
    simp [term, tsum_mul_right, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,
      ← Real.exp_eq_exp_ℝ, sub_mul, Real.exp_sub]
  -- The integral of the `k`-th term is the `k`-th term of the Taylor series of `g` at `z`.
  let taylor (k : ℕ) : ℝ := ((k ! : ℂ)⁻¹ • (σ - z : ℂ) ^ k • iteratedDeriv k g z).re
  have lintegral_term (k : ℕ) : ∫⁻ y : ℝ, ‖term k y‖ₑ ∂μ = ENNReal.ofReal (taylor k) := by
    have term_eq : term k =
        fun y : ℝ ↦ (k ! : ℝ)⁻¹ * ((σ - z) ^ k * (X y ^ k * Real.exp (z * X y))) :=
      funext fun y ↦ by simp [term, mul_pow, field]
    have integrable : Integrable (term k) μ := by
      simpa only [term_eq] using
        ((integrable_pow_mul_exp_of_mem_interior_integrableExpSet hz k).const_mul _).const_mul _
    have taylor_eq : taylor k = ∫ y : ℝ, term k y ∂μ := by
      simp_rw [taylor, hg_eq.iteratedDeriv_eq, iteratedDeriv_complexMGF (z := z) hz, term_eq,
        integral_const_mul, smul_eq_mul, ← ofReal_natCast]
      norm_cast
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm integrable,
      Real.norm_of_nonneg (term_nonneg _ _), taylor_eq]
  change Integrable (fun y : ℝ ↦ (σ * X y).exp) μ
  refine ⟨by fun_prop, ?_⟩
  calc
    ∫⁻ y, ‖(σ * X y).exp‖ₑ ∂μ = ∫⁻ y, ‖∑' k, term k y‖ₑ ∂μ := by simp only [tsum_term]
    _ ≤ ∫⁻ y, ∑' k, ‖term k y‖ₑ ∂μ := lintegral_mono fun y ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' k, .ofReal (taylor k) := by rw [lintegral_tsum (by fun_prop), tsum_congr lintegral_term]
    _ < ⊤ := (hasSum_re hg.hasSum).summable.tsum_ofReal_lt_top

/-- Let `E` satisfy `|E v| ≤ C e^v` for `v ≥ 0`, and let `β > 0`. If `E v ≤ e^{(β-1)v}` for large
`v`, then `E(v) e^v ≤ K e^{βv}` for some `K` and all `v > 0`. -/
lemma exists_mul_exp_le {C β : ℝ} (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hβ : 0 < β)
    (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v)) :
    ∃ K : ℝ, ∀ v : ℝ, 0 < v → E v * Real.exp v ≤ K * Real.exp (β * v) := by
  obtain ⟨Y, hY⟩ := hE_le.exists_forall_of_atTop
  -- `K ≥ 1` serves for `v ≥ Y`, and `K ≥ |C| e^{2Y}` for `v ≤ Y`.
  refine ⟨max 1 (|C| * Y.exp ^ 2), fun v hv ↦ ?_⟩
  obtain hYv | hvY := le_total Y v
  · calc
      E v * v.exp ≤ Real.exp ((β - 1) * v) * v.exp := by grw [hY v hYv]
      _ = Real.exp (β * v) := by rw [← Real.exp_add, sub_one_mul, sub_add_cancel]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · calc
      E v * v.exp ≤ |C| * v.exp * v.exp := by
        grw [le_abs_self (E v), hE_growth v hv.le, le_abs_self C]
      _ ≤ max 1 (|C| * Y.exp ^ 2) := by grw [mul_assoc, ← sq, hvY, ← le_max_right]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

/-- Let `E` be measurable with `|E v| ≤ C e^v` for `v ≥ 0`, and let `β > 0`. If `E v ≤ e^{(β-1)v}`
for large `v`, then there are a measure `μ` and a real `K` such that, for `re s > β + 2`, the
integral `∫ e^{-s|v|} ∂μ` converges to `K / (s - β) - ∫₀^∞ E(v) e^{(1-s)v} dv`. -/
lemma exists_measure_laplace_eq {C β : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hβ : 0 < β)
    (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v)) :
    ∃ (μ : Measure ℝ) (K : ℝ), ∀ s : ℂ, β + 2 < s.re →
      s.re ∈ integrableExpSet (fun v : ℝ ↦ -|v|) μ ∧
      complexMGF (fun v : ℝ ↦ -|v|) μ s =
        K / (s - β) - ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v) := by
  -- The measure has the density `K e^{βv} - E(v) e^v ≥ 0` on `v > 0`.
  obtain ⟨K, hK⟩ := exists_mul_exp_le hE_growth hβ hE_le
  let density (v : ℝ) : ℝ := K * Real.exp (β * v) - E v * Real.exp v
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (density v).toNNReal
  refine ⟨μ, K, fun s hs ↦ ?_⟩
  have hsβ : (β - s).re < 0 := by grind [sub_re, ofReal_re]
  have int_exp : Integrable (fun v : ℝ ↦ K * cexp ((β - s) * v)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_complex_Ioi hsβ 0).const_mul K
  have int_E := integrableOn_laplace_of_abs_le hE hE_growth (s := s) (by linarith)
  have integrand_eq :
      (fun v : ℝ ↦ K * cexp ((β - s) * v) - E v * cexp ((1 - s) * v)) =ᵐ[volume.restrict (Ioi 0)]
        fun v : ℝ ↦ (density v).toNNReal • cexp (s * (-|v| : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [NNReal.smul_def, Real.coe_toNNReal (density v) (sub_nonneg.2 (hK v hv))]
    simp [density, abs_of_pos hv, sub_mul, Complex.exp_sub, Complex.exp_neg, field]
  have int_μ : Integrable (fun v : ℝ ↦ cexp (s * (-|v| : ℝ))) μ :=
    (integrable_withDensity_iff_integrable_smul (by fun_prop)).2
      ((int_exp.sub int_E).congr integrand_eq)
  refine ⟨int_μ.norm.congr (by simp [norm_exp]), ?_⟩
  calc
    complexMGF (fun v : ℝ ↦ -|v|) μ s
        = ∫ v : ℝ in Ioi 0, (density v).toNNReal • cexp (s * (-|v| : ℝ)) :=
      integral_withDensity_eq_integral_smul (by fun_prop) _
    _ = ∫ v : ℝ in Ioi 0, (K * cexp ((β - s) * v) - E v * cexp ((1 - s) * v)) :=
      (integral_congr_ae integrand_eq).symm
    _ = _ := by
      rw [integral_sub int_exp int_E, integral_const_mul, integral_exp_mul_complex_Ioi hsβ,
        ← neg_sub s, neg_div_neg_eq]
      simp [div_eq_mul_inv]

/-- Identity theorem: two functions meromorphic on `re z > a` that agree far to the right agree
on a punctured neighbourhood of every point of the half-plane. -/
lemma eventuallyEq_of_eq_far_right {f g : ℂ → ℂ} {a b : ℝ} (hf : MeromorphicOn f {z : ℂ | a < z.re})
    (hg : MeromorphicOn g {z : ℂ | a < z.re}) (hfg : ∀ z : ℂ, b < z.re → f z = g z) {ρ : ℂ}
    (hρ : a < ρ.re) :
    f =ᶠ[𝓝[≠] ρ] g := by
  -- `f - g` has infinite order at a point `s₀` to the right of `a` and `b`, hence at `ρ`.
  obtain ⟨s₀, has₀, hbs₀⟩ : ∃ s₀ : ℝ, a < s₀ ∧ b < s₀ := by simpa using exists_gt (max a b)
  have order_s₀ : meromorphicOrderAt (f - g) s₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr <| eventually_nhdsWithin_of_eventually_nhds <|
      mem_of_superset ((isOpen_re_gt b).mem_nhds hbs₀) fun z hz ↦ sub_eq_zero.mpr (hfg z hz)
  exact eventuallyEq_iff_sub.mpr <| meromorphicOrderAt_eq_top_iff.mp <| by_contra fun hne ↦
    (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt a).isPreconnected hρ has₀ hne order_s₀

/-- **Landau's lemma.** Let `X ≤ 0` be measurable and let the moment generating function
`s ↦ ∫ exp (s X) ∂μ` converge to the right of `a`. If it agrees near the real points `x > a` close
to `a` with a function `g` that is analytic at `a`, then it converges on a larger half-line. So it
is not analytic at its abscissa of convergence. -/
lemma exists_Ioi_subset_integrableExpSet_of_analyticAt {μ : Measure ℝ} {X : ℝ → ℝ}
    (hX : Measurable X) (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {a : ℝ}
    (ha : Ioi a ⊆ interior (integrableExpSet X μ)) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g a)
    (hg_eq : ∀ᶠ x : ℝ in 𝓝[>] a, g =ᶠ[𝓝 (x : ℂ)] complexMGF X μ) :
    ∃ b : ℝ, b < a ∧ Ioi b ⊆ integrableExpSet X μ := by
  obtain ⟨ε, hε, hg_ball⟩ := hg.exists_ball_analyticOnNhd
  -- The Taylor series at a real `z ∈ (a, a + ε / 2)` converges at every `σ ∈ (z - ε / 2, a]`.
  obtain ⟨z, hgz, haz, hz⟩ :=
    (hg_eq.and (Ioo_mem_nhdsGT (by linarith : a < a + ε / 2))).exists
  refine ⟨z - ε / 2, by linarith, fun σ (hσ : z - ε / 2 < σ) ↦ ?_⟩
  obtain hσa | haσ := le_or_gt σ a
  · have hza : dist (z : ℂ) a < ε / 2 := by grind [isometry_ofReal.dist_eq, Real.dist_eq]
    have hσz : dist (σ : ℂ) z < ε / 2 := by grind [isometry_ofReal.dist_eq, Real.dist_eq]
    exact mem_integrableExpSet_of_summable_taylor hX hX_nonpos (ha haz) hgz (hσa.trans haz.le)
      (hasSum_taylorSeries_on_ball (hg_ball.mono (ball_half_subset _ hza)).differentiableOn
        (mem_ball.2 hσz)).summable
  · exact interior_subset (ha haσ)

/-- Let `X ≤ 0` be measurable and let the moment generating function `s ↦ ∫ exp (s X) ∂μ` converge
to the right of `a`. Let `Ψ` be meromorphic at `a`, equal to it on a punctured neighbourhood of
every real `x > a`, and with at most a simple pole at `a`: `(z - a) Ψ z → c` with `re c ≤ 0`. Then
the moment generating function converges on a larger half-line. -/
lemma exists_Ioi_subset_integrableExpSet {μ : Measure ℝ} {X : ℝ → ℝ} (hX : Measurable X)
    (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {a : ℝ} (ha : Ioi a ⊆ interior (integrableExpSet X μ))
    {Ψ : ℂ → ℂ} (hΨ : MeromorphicAt Ψ a)
    (hΨ_eq : ∀ x : ℝ, a < x → Ψ =ᶠ[𝓝[≠] (x : ℂ)] complexMGF X μ) {c : ℂ} (hc : c.re ≤ 0)
    (hΨ_res : Tendsto (fun z : ℂ ↦ (z - a) * Ψ z) (𝓝[≠] a) (𝓝 c)) :
    ∃ b : ℝ, b < a ∧ Ioi b ⊆ integrableExpSet X μ := by
  have tendsto_real : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] a) (𝓝[≠] a) :=
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  have eq_near : ∀ᶠ x : ℝ in 𝓝[>] a, Ψ =ᶠ[𝓝 (x : ℂ)] complexMGF X μ := by
    filter_upwards [tendsto_real.eventually hΨ.eventually_analyticAt, self_mem_nhdsWithin]
      with x hΨx hx using (hΨx.frequently_eq_iff_eventually_eq (analyticAt_complexMGF (ha hx))).mp
        (hΨ_eq x hx).frequently
  -- A residue of negative real part would make `Ψ(x) ≥ 0` tend to `-∞`: as `(x - a) Ψ(x) ≥ 0` for
  -- real `x > a` near `a`, we have `c ≥ 0`, and with `hc` this gives `c = 0`.
  have c_nonneg : 0 ≤ c := by
    refine ge_of_tendsto (hΨ_res.comp tendsto_real) ?_
    filter_upwards [eq_near, self_mem_nhdsWithin] with x hΨx (hx : a < x)
    simp [hΨx.self_of_nhds, complexMGF_ofReal, mul_nonneg, hx.le, mgf_nonneg]
  obtain rfl : c = 0 := Complex.ext (le_antisymm hc c_nonneg.1) c_nonneg.2.symm
  -- So there is no pole: `G(z) = (z - a) Ψ(z)` is analytic at `a`, and so is `g = G / (z - a)`,
  -- which is `Ψ` off `a`. Landau's lemma applies to `g`.
  let G (z : ℂ) : ℂ := (z - a) * Ψ z
  obtain ⟨p, hp⟩ : AnalyticAt ℂ G a :=
    MeromorphicAt.analyticAt (by fun_prop) (by simpa [continuousAt_iff_punctured_nhds, G])
  refine exists_Ioi_subset_integrableExpSet_of_analyticAt hX hX_nonpos ha
    hp.dslope_fslope.analyticAt ?_
  filter_upwards [eq_near, self_mem_nhdsWithin] with x hΨx (hx : a < x) using
    ((eqOn_dslope_sub_smul Ψ a).eventuallyEq_of_mem
      (isOpen_ne.mem_nhds (ofReal_injective.ne hx.ne'))).trans hΨx

/-- **No pole to the right of `β`**, by Landau's lemma and the sign of the residues at real points.
Suppose `IsPolar E r`: `|E v| ≤ C e^v` for `v ≥ 0` and the transform
`∫₀^∞ E(v) e^{(1-s)v} dv` has a meromorphic continuation with at most simple poles of residue `r ρ`
in `re ρ > 0`. Let `β > 0`. If `E(v) ≤ e^{(β-1)v}` for all large `v` and the residues at real points
right of `β` have real part `≥ 0`, then there is no pole in `re s > β`, that is, `r ρ = 0`. -/
lemma IsPolar.landau {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re) (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : β < ρ.re) :
    r ρ = 0 := by
  -- `Ψ(s) = K / (s - β) - Φ(s)` continues the Laplace transform `F` of a measure. Let `a` be the
  -- larger of `β` and the abscissa of convergence of `F`; `Ψ` has no pole in `re s > a`. If
  -- `β < a`, the sign of the residue at `a` makes `F` converge to the left of `a`, which is absurd.
  obtain ⟨hE, C, Φ, hΦ, hE_growth, Φ_eq, Φ_res⟩ := h
  obtain ⟨μ, K, hμ⟩ : ∃ (μ : Measure ℝ) (K : ℝ), ∀ s : ℂ, β + 2 < s.re →
      s.re ∈ integrableExpSet (fun v : ℝ ↦ -|v|) μ ∧ complexMGF (fun v : ℝ ↦ -|v|) μ s =
        K / (s - β) - ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v) :=
    exists_measure_laplace_eq hE hE_growth hβ hE_le
  -- `S` is the set of real points where `F` converges.
  let S : Set ℝ := integrableExpSet (fun v ↦ -|v|) μ
  let F : ℂ → ℂ := complexMGF (fun v ↦ -|v|) μ
  let Ψ (s : ℂ) : ℂ := K / (s - β) - Φ s
  have far_right (s : ℂ) (hs : β + 2 < s.re) : Ψ s = F s := by
    simp [Ψ, F, hμ s hs, Φ_eq s (by linarith)]
  have Ψ_res (ρ : ℂ) (hρ : β < ρ.re) : Tendsto (fun z ↦ (z - ρ) * Ψ z) (𝓝[≠] ρ) (𝓝 (-r ρ)) := by
    have hK : ContinuousAt (fun s : ℂ ↦ K / (s - β)) ρ := by
      fun_prop (disch := exact sub_ne_zero.2 fun h_eq ↦ by simp [h_eq] at hρ)
    simpa [Ψ, mul_sub] using (tendsto_sub_mul_of_continuousAt hK).sub (Φ_res ρ (hβ.trans hρ))
  have bdd : BddAbove Sᶜ := ⟨β + 2, fun x hx ↦ le_of_not_gt fun hlt ↦ hx (hμ x hlt).1⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, IsLUB (insert β Sᶜ) a := Real.exists_isLUB (by simp) (bdd.insert β)
  have Ioi_subset : Ioi a ⊆ interior S := interior_maximal
    (fun x hx ↦ of_not_not fun hxS ↦ hx.not_ge (ha.1 (mem_insert_of_mem β hxS))) isOpen_Ioi
  have F_analytic {ρ : ℂ} (hρ : a < ρ.re) : AnalyticAt ℂ F ρ :=
    analyticAt_complexMGF (Ioi_subset hρ)
  have Ψ_eq {ρ : ℂ} (hρ : a < ρ.re) : Ψ =ᶠ[𝓝[≠] ρ] F := eventuallyEq_of_eq_far_right
    (fun z _ ↦ by fun_prop) (fun z hz ↦ (F_analytic hz).meromorphicAt) far_right hρ
  obtain rfl | hβa : β = a ∨ β < a := (ha.1 (mem_insert β Sᶜ)).eq_or_lt
  · -- The residue `-r ρ` of `Ψ` is that of the analytic function `F`.
    simpa using tendsto_nhds_unique ((Ψ_res ρ hρ).congr' (Ψ_eq hρ).mul_left)
      (tendsto_sub_mul_of_continuousAt (F_analytic hρ).continuousAt)
  · have res_nonpos : (-r a).re ≤ 0 := by simpa using hr a hβa
    obtain ⟨b, hba, hb⟩ : ∃ b : ℝ, b < a ∧ Ioi b ⊆ S :=
      exists_Ioi_subset_integrableExpSet (by fun_prop) (by simp) Ioi_subset (Ψ := Ψ) (by fun_prop)
        (fun x hx ↦ Ψ_eq hx) res_nonpos (Ψ_res a hβa)
    -- By the choice of `a`, some `σ ∉ S` lies to the right of `β` and `b`.
    obtain ⟨σ, hσ, hσ_gt, -⟩ : ∃ σ ∈ insert β Sᶜ, max β b < σ ∧ σ ≤ a :=
      ha.exists_between (max_lt hβa hba)
    obtain ⟨hβσ, hbσ⟩ : β < σ ∧ b < σ := max_lt_iff.mp hσ_gt
    exact absurd (hb hbσ) (hσ.resolve_left hβσ.ne')

end New

end

section

/-!
# A prime `d` in a class whose quadratic twists have no zero in a box

Fix a class modulo `N` whose primes are `≡ 7` modulo `8` and prime to `N`, and a box
`re s ≥ β = 1/2 + 9 δ`, `|im s| ≤ H`. A prime `d` of the class is bad (`IsBadPrime`) if some
`L(s, ξ (·/d))`, with `ξ` modulo `N`, has a zero in the box. The main estimate is the count
`zero_density_quadTwist`: there are `O(X ^ (1 - δ / 2))` bad primes up to `X`. Such a count also
follows from the large sieve inequality for real characters; the proof here needs only the
Pólya–Vinogradov inequality, because theta series keep all sums short.

1. For a primitive character `χ ≠ 1` of conductor `q ≤ T²` let `J(χ, T)` be the integral over
   `u ≥ 1 / T` of `|θ_χ(u)| + |θ_{μχ}(u)|` against `du / u` (`thetaTailIntegral`). If `χ` has parity
   `j`, the Mellin transform of `θ_χ` at `s - 1/2` is `Γ_j L`, and by the functional equation the
   integral of `|θ_χ(u)| du / u` over `u < q ^ (-1/2)` equals that over `u > q ^ (-1/2)`. The
   truncated transform `𝓜` of `θ_{μχ}` (`mollifier`) approximates `Γ_j / L` on `re s = 2`.
2. For large `T` a zero in the box forces `J(χ, T) > T ^ (2 δ)`
   (`eventually_rpow_lt_thetaTailIntegral`). Otherwise `Γ_j L 𝓜 - Γ_j²` is `≪ T ^ (4 δ)` on
   `re s = 1/2` and `≪ 1 / T` on `re s = 2`, so it is small at the zero by the three-lines theorem,
   while it equals `-Γ_j²` there.
3. In the mean over `v ≤ T²` the theta series with coefficients `αₙ (-v/n°)`, where `n°` is the odd
   part of `n`, are small (`sum_sq_thetaSeries_jacobiSym_le`): expand the square, bound the pairs
   with `(n n')°` a square trivially and the others by Pólya–Vinogradov. So the sum of the `J` is
   `≪ T ^ (2 + δ)`.
4. By reciprocity `(n/d) = (-d/n°)`, so 2 and 3 give the count, with `T² = N X`, after passing from
   `ξ` to the primitive character that induces it.
5. If all primes of an invertible class were bad, the sum of `log p / p` over the class would
   converge; it diverges, so some prime of the class is not bad
   (`exists_entireL_quadTwist_ne_zero`).

Notions from other files:
* `gaussianMonomial j` is the weight `w(z) = z ^ j e^(-π z²)` of parity `j`, and `gaussianMellin j`
  is its Mellin transform `Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z`.
* `thetaSeries j c u` is `θ_c(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`.
* `quadTwist χ d` is the character `χ (·/d)` modulo `N d`, for `χ` modulo `N` and a prime `d`.

## Relation to the literature

Known result: zero density for quadratic twists by mean values over real characters. Sources:
Jutila, On mean values of Dirichlet polynomials with real characters, Acta Arith. 27 (1975);
Heath-Brown, A mean value estimate for real character sums, Acta Arith. 72 (1995). Form here: a weak
density bound for the twists of the characters of a fixed modulus, by a smoothed mean square of
Jacobi symbol sums.
-/

open ArithmeticFunction DirichletCharacter Complex Moebius Finset Real ZMod vonMangoldt LSeries
  Filter jacobiSym legendreSym MeasureTheory Nat NumberTheorySymbols

namespace New

variable {N : ℕ} [NeZero N] (j : Fin 2) {δ : ℝ}

section ThreeLines

open Set HadamardThreeLines

/-- The measure of cancellation `J(c, T) = ∫_{1/T}^∞ (|θ_c(u)| + |θ_{μc}(u)|) du / u` of a sequence
`c`, where `θ_c` is its theta series of parity `j`. -/
noncomputable def thetaTailIntegral (c : ℕ → ℂ) (T : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi T⁻¹, (‖thetaSeries j c u‖ + ‖thetaSeries j (fun n : ℕ ↦ c n * μ n) u‖) / u

/-- The mollifier `𝓜(s) = ∫_{1/T}^∞ θ_{μc}(u) u ^ (s - 1/2) du / u`, where `θ_{μc}` is the theta
series with the coefficients `c(n) μ(n)`. For a character `c = χ` it is the truncated integral for
`Γ_j / L`. -/
noncomputable def mollifier (c : ℕ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi T⁻¹, (u : ℂ) ^ (s - 2⁻¹ - 1) • thetaSeries j (fun n : ℕ ↦ c n * μ n) u

variable {j} {c : ℕ → ℂ} {T : ℝ} {z : ℂ}

/-- For `|c(n)| ≤ 1` and `T > 0` the tail integral `J(c, T)` (`thetaTailIntegral`) is the sum of
the tail integrals of `|θ_c(u)| / u` and `|θ_{μc}(u)| / u`. -/
lemma thetaTailIntegral_eq_add (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) :
    thetaTailIntegral j c T = (∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j c u‖ / u) +
      ∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ ↦ c n * μ n) u‖ / u := by
  simp_rw [thetaTailIntegral, add_div]
  exact integral_add (integrableOn_norm_thetaSeries_div hc (inv_pos.2 hT))
    (integrableOn_norm_thetaSeries_div (norm_mul_moebius_le_one hc) (inv_pos.2 hT))

lemma integral_norm_thetaSeries_div_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ∫ u : ℝ in Ioi r, ‖thetaSeries j c u‖ / u :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ div_nonneg (norm_nonneg _) (hr.trans hu.out.le)

/-- For `|c(n)| ≤ 1` and `T > 0` the mollifier `𝓜` of `c`, the transform of the theta series of
`c μ` cut to `u > 1 / T`, is holomorphic in `re s > 0` and bounded on `1/2 ≤ re s ≤ 2`. -/
lemma mollifier_differentiableOn_and_bounded (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) :
    DifferentiableOn ℂ (mollifier j c T) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 2⁻¹ 2 → ‖mollifier j c T z‖ ≤ G := by
  -- It is the Mellin transform of the series cut to `u > 1 / T`, which is `≪ e^(-u)`.
  let f : ℝ → ℂ := (Ioi T⁻¹).indicator (gaussianTheta j fun n : ℕ ↦ c n * μ n)
  have h_sub : Ioi T⁻¹ ⊆ Ioi 0 := Ioi_subset_Ioi (inv_pos.2 hT).le
  have h_mellin : mollifier j c T = mellin f := by
    ext s
    rw [mellin, ← indicator_smul, setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 h_sub]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ cpow_smul_thetaSeries s (h_sub hu)
  have hf (u : ℝ) (hu : 0 < u) : ‖f u‖ ≤ 3 * T * rexp (-u) := by
    by_cases h_cut : u ∈ Ioi T⁻¹
    · calc ‖f u‖ ≤ 3 * rexp (-u) / u := by
            simpa only [f, indicator_of_mem h_cut] using
              (summable_and_norm_gaussianTheta_le (norm_mul_moebius_le_one hc) hu).2
        _ ≤ 3 * rexp (-u) / T⁻¹ := by gcongr; exact h_cut.out.le
        _ = 3 * T * rexp (-u) := by field
    · simpa [f, h_cut] using by positivity
  simpa only [h_mellin] using mellin_differentiableOn_and_bounded hf
    (measurable_gaussianTheta.indicator measurableSet_Ioi)

/-- On `re z = 1/2` we have `|∫_r^∞ θ(u) u ^ (z - 1/2) du / u| ≤ ∫_r^∞ |θ(u)| du / u` for `r ≥ 0`,
as `u ^ (z - 1/2)` has modulus `1`; here `θ` is the theta series of `c`. -/
lemma norm_integral_cpow_smul_thetaSeries_le (hz : z.re = 2⁻¹) {r : ℝ} (hr : 0 ≤ r) :
    ‖∫ u : ℝ in Ioi r, (u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j c u‖ ≤
      ∫ u : ℝ in Ioi r, ‖thetaSeries j c u‖ / u := by
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun u (hu : r < u) ↦ ?_)
  simp [norm_cpow_eq_rpow_re_of_pos (hr.trans_lt hu), hz, rpow_neg_one, div_eq_inv_mul]

/-- For `|c(n)| ≤ 1` and `T > 0`, on `re z = 1/2` the mollifier `𝓜` is at most the tail integral
`J(c, T)` in absolute value. -/
lemma norm_mollifier_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) (hz : z.re = 2⁻¹) :
    ‖mollifier j c T z‖ ≤ thetaTailIntegral j c T := by
  rw [thetaTailIntegral_eq_add hc hT]
  exact le_add_of_nonneg_of_le (integral_norm_thetaSeries_div_nonneg (inv_pos.2 hT).le)
    (norm_integral_cpow_smul_thetaSeries_le hz (inv_pos.2 hT).le)

/-- For `|c(n)| ≤ 1`, `re z = 2` and `u > 0`, the trivial bound on the theta series `θ` of `c`
gives `|u ^ (z - 1/2) θ(u) / u| ≤ 3 e^(-u)`. -/
lemma norm_cpow_smul_thetaSeries_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hz : z.re = 2) {u : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j c u‖ ≤ 3 * rexp (-u) := by
  have h_pow : ‖(u : ℂ) ^ (z - 2⁻¹ - 1)‖ = √u := by
    norm_num [norm_cpow_eq_rpow_re_of_pos hu, sqrt_eq_rpow, hz]
  grw [norm_smul, h_pow, norm_thetaSeries_le hc hu, mul_div_cancel₀ _ (sqrt_pos.2 hu).ne']

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- For a Dirichlet character `χ`, `T > 0` and `re z = 2` we have
`|Γ_j(z) L(z, χ) 𝓜(z) - Γ_j(z)²| ≤ 9 / T`. Here `Γ_j(s) = ∫_0^∞ w(x) x ^ s dx / x` is
`gaussianMellin`, the Mellin transform of the weight `w` of index `j`.
`𝓜(s) = ∫_{1/T}^∞ θ(u) u ^ (s - 1/2) du / u` is `mollifier`, with
`θ(u) = u ^ (1/2) ∑_{n ≥ 1} χ(n) μ(n) w(n u)`; it is the truncation at `1/T` of an integral for
`Γ_j / L`. -/
lemma norm_mul_mollifier_sub_le (hT : 0 < T) (hz : z.re = 2) :
    ‖gaussianMellin j z * χ.LFunction z * mollifier j (χ ·) T z - gaussianMellin j z ^ 2‖ ≤
      9 / T := by
  -- The difference `Γ_j / L - 𝓜` is the integral over `u ≤ 1 / T`.
  have hz_one : 1 < z.re := by norm_num [hz]
  have hχ (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have h_exp : IntegrableOn (fun u : ℝ ↦ 3 * rexp (-u)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul 3
  let F (u : ℝ) : ℂ := (u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j (fun n : ℕ ↦ χ n * μ n) u
  have hF (u : ℝ) (hu : 0 < u) : ‖F u‖ ≤ 3 * rexp (-u) :=
    norm_cpow_smul_thetaSeries_le (norm_mul_moebius_le_one hχ) hz hu
  have hF_int : IntegrableOn F (Ioi 0) := h_exp.mono'
    ((measurable_ofReal.pow_const _).smul measurable_thetaSeries).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi hF)
  have h_head : gaussianMellin j z / χ.LFunction z - mollifier j (χ ·) T z =
      ∫ u : ℝ in Ioc 0 T⁻¹, F u := by
    rw [← mellin_thetaSeries_moebius χ hz_one, mellin, mollifier, ← Ioi_sdiff_Ioi,
      setIntegral_sdiff measurableSet_Ioi hF_int (Ioi_subset_Ioi (inv_pos.2 hT).le)]
  have h_head_le : ‖∫ u : ℝ in Ioc 0 T⁻¹, F u‖ ≤ 3 * T⁻¹ := by
    refine (norm_setIntegral_le_of_norm_le_const (C := 3) measure_Ioc_lt_top fun u hu ↦ ?_).trans_eq
      (by simp [hT.le])
    grw [hF u hu.1, exp_le_one_iff.2 (neg_nonpos.2 hu.1.le), mul_one]
  -- By Riemann's formula and the trivial bound, `|Γ_j L| ≤ ∫_0^∞ 3 e^(-u) du = 3`.
  have h_prod : ‖gaussianMellin j z * χ.LFunction z‖ ≤ 3 :=
    calc _ = ‖mellin (thetaSeries j (χ ·)) (z - 2⁻¹)‖ := by
          rw [χ.LFunction_eq_LSeries hz_one, mellin_thetaSeries hχ hz_one]
      _ ≤ ∫ u : ℝ in Ioi 0, 3 * rexp (-u) := norm_integral_le_of_norm_le h_exp
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_cpow_smul_thetaSeries_le hχ hz)
      _ = 3 := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hL : χ.LFunction z ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inr (ne_of_apply_ne re hz_one.ne')) hz_one.le
  calc _ = ‖gaussianMellin j z * χ.LFunction z *
        (mollifier j (χ ·) T z - gaussianMellin j z / χ.LFunction z)‖ := congrArg norm (by field)
    _ ≤ 3 * (3 * T⁻¹) := by grw [norm_mul, norm_sub_rev, h_head, h_prod, h_head_le]
    _ = 9 / T := by ring

/-- Let `χ ≠ 1` be primitive of parity `j` and conductor `q ≤ T²`. On `re z = 1/2` we have
`|Γ_j L| ≤ 2 J` for `T > 0`, where `Γ_j` is `gaussianMellin` and `J` is `thetaTailIntegral`: the
integral of `|θ_χ(u)| / u` over `u > 0` folds at `q ^ (-1/2) ≥ 1 / T`. -/
lemma norm_gaussianMellin_mul_LFunction_le (hχ : χ.IsPrimitive) (hχ_ne : χ ≠ 1)
    (h_parity : χ (-1) = (-1) ^ j.val) (hT : 0 < T) (hq : q ≤ T ^ 2) (hz : z.re = 2⁻¹) :
    ‖gaussianMellin j z * χ.LFunction z‖ ≤ 2 * thetaTailIntegral j (χ ·) T := by
  have hχ_le (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have h_fix : T⁻¹ ≤ (√q)⁻¹ := inv_anti₀ (by simp [NeZero.pos]) (sqrt_le_iff.2 ⟨hT.le, hq⟩)
  calc ‖gaussianMellin j z * χ.LFunction z‖ ≤ ∫ u : ℝ in Ioi 0, ‖thetaSeries j (χ ·) u‖ / u := by
        rw [← (hasMellin_thetaSeries_char hχ_ne h_parity (by norm_num [hz])).2]
        exact norm_integral_cpow_smul_thetaSeries_le hz le_rfl
    _ = 2 * ∫ u : ℝ in Ioi (√q)⁻¹, ‖thetaSeries j (χ ·) u‖ / u :=
      integral_norm_thetaSeries_div hχ_ne h_parity hχ
    _ ≤ 2 * ∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j (χ ·) u‖ / u := by
      gcongr
      exacts [ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ div_nonneg (norm_nonneg _)
        ((inv_pos.2 hT).trans hu).le, integrableOn_norm_thetaSeries_div hχ_le (inv_pos.2 hT)]
    _ ≤ 2 * thetaTailIntegral j (χ ·) T := by
      grw [thetaTailIntegral_eq_add hχ_le hT,
        ← le_add_of_nonneg_right (integral_norm_thetaSeries_div_nonneg (inv_pos.2 hT).le)]

variable (j) in
/-- For each parity `j` there is a constant `C` with the following property. Let `δ, T > 0`, and let
`χ ≠ 1` be a primitive character of conductor `q ≤ T²` with `χ(-1) = (-1)^j` and
`J(χ, T) ≤ T ^ (2 δ)`, where `J(χ, T) = ∫_{1/T}^∞ (|θ_χ(u)| + |θ_{μχ}(u)|) du / u`
(`thetaTailIntegral`) and `θ_c` is the parity-`j` theta series of `c`. Then every zero `s` of
`L(s, χ)` with `1/2 + 9 δ ≤ re s ≤ 1` satisfies `|Γ_j(s)|² ≤ C T ^ (-2 δ)`, where
`Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z` (`gaussianMellin`) is the Mellin transform of the parity-`j`
weight `w`. -/
theorem three_lines_bound_of_LFunction_eq_zero :
    ∃ C : ℝ, ∀ {δ T : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}, 0 < δ →
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ j.val → 0 < T → q ≤ T ^ 2 →
      thetaTailIntegral j (χ ·) T ≤ T ^ (2 * δ) →
      χ.LFunction s = 0 → 1 / 2 + 9 * δ ≤ s.re → s.re ≤ 1 →
      ‖gaussianMellin j s‖ ^ 2 ≤ C * T ^ (-(2 * δ)) := by
  -- Apply the three-lines theorem on `1/2 ≤ re z ≤ 2` to `Ψ = Γ_j L 𝓜 - Γ_j²`, which is `-Γ_j²`
  -- at the zero, `≪ T ^ (4 δ)` on the left line and `≪ 1 / T` on the right line.
  obtain ⟨hΓ_diff, G, hG⟩ : DifferentiableOn ℂ (gaussianMellin j) {z : ℂ | 0 < z.re} ∧
      ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 2⁻¹ 2 → ‖gaussianMellin j z‖ ≤ G :=
    gaussianMellin_differentiableOn_and_bdd
  set C : ℝ := 9 + G ^ 2
  refine ⟨C, fun {δ T q} _ {χ s} hδ hχ hχ_ne h_parity hT hq hJ h_zero h_re h_re_le ↦ ?_⟩
  have hT_one : 1 ≤ T := (one_le_sq_iff₀ hT.le).1 (hq.trans' (Nat.one_le_cast.2 NeZero.one_le))
  have hχ_le (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  let Ψ (z : ℂ) : ℂ :=
    gaussianMellin j z * χ.LFunction z * mollifier j (χ ·) T z - gaussianMellin j z ^ 2
  have h_left (z : ℂ) (hz : z.re = 2⁻¹) : ‖Ψ z‖ ≤ C * T ^ (4 * δ) := by
    have h_sq : T ^ (2 * δ) * T ^ (2 * δ) = T ^ (4 * δ) := by rw [← rpow_add hT]; ring_nf
    have h_prod : ‖gaussianMellin j z * χ.LFunction z‖ ≤ 2 * T ^ (2 * δ) := by
      grw [norm_gaussianMellin_mul_LFunction_le hχ hχ_ne h_parity hT hq hz, hJ]
    have h𝓜 : ‖mollifier j (χ ·) T z‖ ≤ T ^ (2 * δ) := (norm_mollifier_le hχ_le hT hz).trans hJ
    calc ‖Ψ z‖
      _ ≤ 2 * T ^ (2 * δ) * T ^ (2 * δ) + G ^ 2 := by
        grw [norm_sub_le, norm_mul, norm_pow, hG z (by norm_num [hz]), h_prod, h𝓜]
      _ ≤ C * T ^ (4 * δ) := by
        nlinarith [sq_nonneg G, one_le_rpow hT_one (by positivity : 0 ≤ 4 * δ)]
  have h_right (z : ℂ) (hz : z.re = 2) : ‖Ψ z‖ ≤ C * T ^ (-1 : ℝ) := by
    grw [norm_mul_mollifier_sub_le hT hz, rpow_neg_one, div_eq_mul_inv,
      show 9 ≤ C from le_add_of_nonneg_right (sq_nonneg G)]
  -- `Γ_j`, `Γ_j L` and `𝓜` are holomorphic and bounded in the strip.
  obtain ⟨h𝓜_diff, G₂, hG₂⟩ := mollifier_differentiableOn_and_bounded (j := j) hχ_le hT
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : ℝ, ∀ z : ℂ,
      z.re ∈ Set.Icc 2⁻¹ 2 → ‖mellin (gaussianTheta j (χ ·)) z‖ ≤ G₁ :=
    (mellin_differentiableOn_and_bounded (fun _ ↦ norm_gaussianTheta_char_le hχ_ne h_parity)
      measurable_gaussianTheta).2
  have h_pos {x : ℝ} (hx : x ∈ Set.Icc 2⁻¹ 2) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have h_diff : DifferentiableOn ℂ Ψ (closure (verticalStrip 2⁻¹ 2)) := by
    have hL_diff : Differentiable ℂ χ.LFunction := differentiable_LFunction hχ_ne
    have hΨ : DifferentiableOn ℂ Ψ {z : ℂ | 0 < z.re} := by fun_prop
    rw [verticalStrip, closure_preimage_re, closure_Ioo (by norm_num)]
    exact hΨ.mono fun z hz ↦ h_pos hz
  have h_bdd : BddAbove (norm ∘ Ψ '' verticalClosedStrip 2⁻¹ 2) := by
    refine ⟨G₁ * G₂ + G ^ 2, forall_mem_image.2 fun z hz ↦ ?_⟩
    change ‖Ψ z‖ ≤ G₁ * G₂ + G ^ 2
    have hG₁_nonneg : 0 ≤ G₁ := (norm_nonneg _).trans (hG₁ z hz)
    grw [norm_sub_le, norm_mul, norm_pow, ← mellin_gaussianTheta_char hχ_ne h_parity (h_pos hz),
      hG z hz, hG₁ z hz, hG₂ z hz]
  -- The line `re z = 2` has the weight `(re s - 1/2) / (3/2) ≥ 6 δ`.
  let weight : ℝ := (s.re - 2⁻¹) / (2 - 2⁻¹)
  have h_weight : 6 * δ ≤ weight := (le_div_iff₀ (by norm_num)).2 (by linarith)
  calc ‖gaussianMellin j s‖ ^ 2 = ‖Ψ s‖ := by simp [Ψ, h_zero]
    _ ≤ (C * T ^ (4 * δ)) ^ (1 - weight) * (C * T ^ (-1 : ℝ)) ^ weight :=
      norm_le_interp_of_mem_verticalClosedStrip' (by norm_num) ⟨by linarith, by linarith⟩
        h_diff.diffContOnCl h_bdd h_left h_right
    _ = C ^ (1 - weight + weight) * T ^ (4 * δ * (1 - weight) + -1 * weight) := by
      simp (disch := positivity) only [mul_rpow, rpow_add, rpow_mul]
      ring
    _ ≤ C * T ^ (-(2 * δ)) := by
      -- The exponent is `4 δ - weight (1 + 4 δ) ≤ 4 δ - 6 δ`.
      have h_exponent : 4 * δ * (1 - weight) + -1 * weight ≤ -(2 * δ) := by nlinarith [h_weight, hδ]
      rw [sub_add_cancel, rpow_one]
      gcongr

variable (j) in
/-- **Three lines.** Let `δ > 0`, let `T` be large in terms of `δ` and the height `H`, and let
`χ ≠ 1` be primitive of conductor `q ≤ T²`, with `χ(-1) = (-1) ^ j`. If `L(s, χ)` has a zero in the
box `re s ≥ 1/2 + 9 δ`, `|im s| ≤ H`, then the integral `J(χ, T)` of `(|θ_χ(u)| + |θ_{μχ}(u)|) / u`
over `u > 1 / T` (`thetaTailIntegral`) exceeds `T ^ (2 δ)`. -/
theorem eventually_rpow_lt_thetaTailIntegral (hδ : 0 < δ) (H : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ},
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ j.val → q ≤ T ^ 2 →
      1 / 2 + 9 * δ ≤ s.re → |s.im| ≤ H → χ.LFunction s = 0 →
      T ^ (2 * δ) < thetaTailIntegral j (χ ·) T := by
  obtain ⟨C, hC⟩ := three_lines_bound_of_LFunction_eq_zero j -- `|Γ_j(s)|² ≤ C T ^ (-2 δ)`
  -- `|Γ_j|` has a positive lower bound on the rectangle `1/2 ≤ re s ≤ 1`, `|im s| ≤ H`.
  obtain ⟨c, hc_pos, hc⟩ :
      ∃ c > 0, ∀ s ∈ Set.Icc 2⁻¹ 1 ×ℂ Set.Icc (-H) H, c ≤ ‖gaussianMellin j s‖ :=
    exists_pos_le_norm_gaussianMellin (isCompact_Icc.reProdIm isCompact_Icc)
      fun s hs ↦ lt_of_lt_of_le (by norm_num) (mem_reProdIm.1 hs).1.1
  have h_lim : Tendsto (fun T : ℝ ↦ C * T ^ (-(2 * δ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * δ)).const_mul C
  filter_upwards [h_lim.eventually_lt_const (pow_pos hc_pos 2), eventually_gt_atTop 0]
    with T h_small hT q _ χ s hχ hχ_ne h_parity hq h_re h_im h_zero
  have h_re_le : s.re ≤ 1 :=
    le_of_not_ge fun hs ↦ χ.LFunction_ne_zero_of_one_le_re (.inl hχ_ne) hs h_zero
  by_contra! hJ
  refine h_small.not_ge ?_
  calc c ^ 2
    _ ≤ ‖gaussianMellin j s‖ ^ 2 := by grw [hc s ⟨⟨by linarith, h_re_le⟩, abs_le.1 h_im⟩]
    _ ≤ C * T ^ (-(2 * δ)) := hC hδ hχ hχ_ne h_parity hT hq hJ h_zero h_re h_re_le

end ThreeLines

lemma norm_jacobiSym_le_one (v : ℤ) (m : ℕ) : ‖(J(v | m) : ℂ)‖ ≤ 1 := by
  obtain h | h | h := trichotomy v m <;> simp [h]

lemma norm_mul_jacobiSym_le_one {α : ℕ → ℂ} (hα : ∀ n : ℕ, ‖α n‖ ≤ 1) (v n : ℕ) :
    ‖α n * J(-v | ordCompl[2] n)‖ ≤ 1 := by
  grw [norm_mul, hα, norm_jacobiSym_le_one, mul_one]

/-- For `b ≠ 0` the Jacobi symbol `(·/b)` is a Dirichlet character modulo `b`: it is built by
twisting with one Legendre symbol at a time. -/
lemma exists_dirichletCharacter_eq_jacobiSym (b : ℕ) :
    ∃ ψ : DirichletCharacter ℂ b, b ≠ 0 → ∀ v : ℤ, ψ v = J(v | b) := by
  induction b using induction_on_primes with
  | zero => simp
  | one => exact ⟨1, fun _ v ↦ by simp [Subsingleton.elim (v : ZMod 1) 1]⟩
  | prime_mul p b hp ih =>
    obtain ⟨ψ, hψ⟩ := ih
    have : Fact p.Prime := ⟨hp⟩
    rw [mul_comm p]
    refine ⟨quadTwist ψ p, fun hbp v ↦ ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul hbp
    rw [quadTwist_apply, hψ hb, to_jacobiSym, mul_right' _ hb hp.ne_zero, Int.cast_mul]

/-- If the odd number `m` is not a square, a character modulo `m` whose values are the Jacobi
symbols `(·/m)` is not principal. -/
lemma dirichletCharacter_jacobiSym_ne_one {m : ℕ} (h_odd : Odd m) (h_not_sq : ¬IsSquare m)
    {ψ : DirichletCharacter ℂ m} (hψ : ∀ v : ℤ, ψ v = J(v | m)) : ψ ≠ 1 := by
  have hm : m ≠ 0 := h_odd.pos.ne'
  have : NeZero m := ⟨hm⟩
  rintro rfl
  -- Write `m = c² a` with `a` squarefree. As `a ≠ 1`, it has a prime factor `p`, which is odd.
  obtain ⟨a, c, -, -, rfl, ha⟩ := Nat.sq_mul_squarefree_of_pos h_odd.pos
  have ha_ne : a ≠ 1 := fun h_eq ↦ h_not_sq ⟨c, by rw [h_eq, mul_one, sq]⟩
  obtain ⟨p, hp, b, rfl⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ a := exists_prime_and_dvd ha_ne
  have : Fact p.Prime := ⟨hp⟩
  have hp_two : p ≠ 2 := h_odd.of_mul_right.of_mul_left.ne_two_of_dvd_nat dvd_rfl
  have h_coprime : b.Coprime p := (coprime_of_squarefree_mul ha).symm
  obtain ⟨hc, -, hb⟩ : c ≠ 0 ∧ p ≠ 0 ∧ b ≠ 0 := by simpa using hm
  obtain ⟨ψb, hψb⟩ := exists_dirichletCharacter_eq_jacobiSym b
  -- On units mod `m` we have `(u/c)² = 1`, so the twist of `(·/b)` by `p` would be principal.
  have h_dvd : b * p ∣ c ^ 2 * (p * b) := by simp [mul_comm]
  refine quadTwist_ne_one ψb p hp_two h_coprime ?_
  refine (changeLevel_eq_one_iff h_dvd).1 (MulChar.ext fun u ↦ ?_)
  let v : ℤ := u.1.cast
  have h_symbol : J(v | c) ^ 2 * (J(v | p) * J(v | b)) = 1 := by
    have h_unit : (J(v | c ^ 2 * (p * b)) : ℂ) = 1 := by simp [← hψ, v]
    rw [mul_right' _ (by simpa) (by simp [hb, hp.ne_zero]), mul_right' _ hp.ne_zero hb,
      jacobiSym.pow_right] at h_unit
    exact_mod_cast h_unit
  have h_sq : J(v | c) ^ 2 = 1 := by
    obtain h_c | h_c | h_c := trichotomy v c <;> simp [h_c] at h_symbol ⊢
  have h_twist : quadTwist ψb p v = 1 := by
    rw [h_sq, one_mul, mul_comm] at h_symbol
    rw [quadTwist_apply, hψb hb, to_jacobiSym]
    exact_mod_cast h_symbol
  rwa [changeLevel_eq_cast_of_dvd, ← intCast_cast, MulChar.one_apply_coe]

/-- If the odd number `m` is not a square, the symbol `(·/m)` is a non-principal character, so the
Pólya–Vinogradov inequality gives `|∑_{v ≤ X} (-v/m)| ≤ 2 √m (1 + log m)`. -/
lemma norm_sum_jacobiSym_le {m : ℕ} (h_odd : Odd m) (h_not_sq : ¬IsSquare m) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, (J(-v | m) : ℂ)‖ ≤ 2 * √m * (1 + Real.log m) := by
  have hm : m ≠ 0 := h_odd.pos.ne'
  have : NeZero m := ⟨hm⟩
  obtain ⟨ψ, hψ⟩ := exists_dirichletCharacter_eq_jacobiSym m
  -- We have `(-v/m) = (-1/m) (v/m)`, so a sign comes out of the sum.
  have h_neg (v : ℕ) : (J(-v | m) : ℂ) = ψ (-1) * ψ v := by simp [← hψ hm, ← map_mul]
  calc _ = ‖ψ (-1)‖ * ‖∑ v ∈ Ioc 0 X, ψ v‖ := by simp_rw [h_neg, ← mul_sum, norm_mul]
    _ ≤ 2 * √m * (1 + Real.log m) := by
      grw [ψ.norm_le_one, one_mul,
        polya_vinogradov (dirichletCharacter_jacobiSym_ne_one h_odd h_not_sq (hψ hm)) X]

/-- If the odd part `n°` of `n ≠ 0` is not a square, then, for `δ > 0`, the sums of `(-v/n°)` over
`v ≤ X` are at most `2 (1 + 2 / δ) n ^ (1/2 + δ/2)` in absolute value. -/
lemma norm_sum_jacobiSym_ordCompl_le (hδ : 0 < δ) {n : ℕ} (hn : n ≠ 0)
    (h_not_sq : ¬IsSquare (ordCompl[2] n)) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, (J(-v | ordCompl[2] n) : ℂ)‖ ≤ 2 * (1 + 2 / δ) * (n : ℝ) ^ (1 / 2 + δ / 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h_odd := coprime_two_left.1 (coprime_ordCompl prime_two hn)
  have h_log : 1 + Real.log n ≤ (1 + 2 / δ) * (n : ℝ) ^ (δ / 2) := by
    have h_one : 1 ≤ (n : ℝ) ^ (δ / 2) := one_le_rpow (mod_cast hn.bot_lt) (half_pos hδ).le
    have h_le : Real.log n ≤ (n : ℝ) ^ (δ / 2) / (δ / 2) := log_le_rpow_div hn_pos.le (half_pos hδ)
    exact (add_le_add h_one h_le).trans_eq (by field)
  have h_pos : 0 < ordCompl[2] n := h_odd.pos
  have h_le : ordCompl[2] n ≤ n := ordCompl_le n 2
  calc _ ≤ 2 * √n * (1 + Real.log n) := (norm_sum_jacobiSym_le h_odd h_not_sq X).trans (by gcongr)
    _ ≤ 2 * √n * ((1 + 2 / δ) * (n : ℝ) ^ (δ / 2)) := by grw [h_log]
    _ = _ := by rw [rpow_add hn_pos, sqrt_eq_rpow]; ring

/-- For every `A > 0` the weight `w(x) = x ^ j e^(-π x²)` (`gaussianMonomial`) is `≪_A x ^ (-A)`
for `x > 0`. -/
lemma exists_abs_gaussianMonomial_le_rpow {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), |gaussianMonomial j x| ≤ C * x ^ (-A) := by
  refine ⟨3 * A ^ A, by positivity, fun x hx ↦ (norm_gaussianMonomial_le hx.le).trans ?_⟩
  -- From `x / A ≤ e^(x / A)` we get `(x / A) ^ A ≤ e^x`.
  have h_pow : (x / A) ^ A ≤ rexp x := by
    grw [le_exp_of_log_le (log_le_self (div_pos hx hA).le), ← Real.exp_mul,
      div_mul_cancel₀ x hA.ne']
  calc 3 * rexp (-x) ^ 2 ≤ 3 * ((x / A) ^ A)⁻¹ := by
        grw [pow_le_of_le_one (exp_nonneg _) (by simp [hx.le]) two_ne_zero, Real.exp_neg, ← h_pow]
    _ = 3 * A ^ A * x ^ (-A) := by
      rw [div_rpow hx.le hA.le, inv_div, rpow_neg hx.le, div_eq_mul_inv, mul_assoc]

/-- For `A > 0`, `u > 0` and positive integers `n`, `m` we have
`u |w(n u)| |w(m u)| ≪_A u ^ (1 - 2 A) (n m) ^ (-A)`, with `w = gaussianMonomial j` the weight
`x ^ j e^(-π x²)`. -/
lemma exists_mul_abs_gaussianMonomial_mul_le {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ u > (0 : ℝ), ∀ n m : ℕ+,
      u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)| ≤
        C * u ^ (1 - 2 * A) * (n * m : ℝ) ^ (-A) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_gaussianMonomial_le_rpow j hA
  refine ⟨C ^ 2, by positivity, fun u hu n m ↦ ?_⟩
  calc u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)|
    _ ≤ u * (C * (n * u) ^ (-A)) * (C * (m * u) ^ (-A)) := by
      grw [hC _ (by positivity), hC _ (by positivity)]
    _ = C ^ 2 * u ^ (1 - 2 * A) * (n * m : ℝ) ^ (-A) := by
      simp (disch := positivity) only [show 1 - 2 * A = 1 + -A + -A by ring, rpow_add, rpow_one,
        mul_rpow]
      ring

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For `σ > 1/2` and a positive integer `k`, the terms `(k n m) ^ (-σ)` of the pairs `(n, m)` of
positive integers with `k n m` a square have a nonnegative summable majorant. -/
lemma exists_summable_ge_of_isSquare {σ : ℝ} (hσ : 1 / 2 < σ) (k : ℕ+) :
    ∃ W : ℕ+ × ℕ+ → ℝ, Summable W ∧ (∀ p : ℕ+ × ℕ+, 0 ≤ W p) ∧
      ∀ n m : ℕ+, IsSquare (k * (n * m) : ℕ) → (k * (n * m) : ℝ) ^ (-σ) ≤ W (n, m) := by
  -- Such a pair has `k n = a b²`, `m = a c²`, so `k n m = (a b c)²`. Let `W (n, m)` be the sum of
  -- `(a b c) ^ (-2 σ)` over the triples that give `(n, m)`.
  have h_zeta : Summable fun a : ℕ ↦ ‖(a : ℝ) ^ (2 * -σ)‖ :=
    (summable_nat_rpow.mpr (by linarith)).norm
  let f (x : ℕ × ℕ × ℕ) : ℝ := x.1 ^ (2 * -σ) * (x.2.1 ^ (2 * -σ) * x.2.2 ^ (2 * -σ))
  have hf : Summable f := summable_mul_of_summable_norm h_zeta (h_zeta.mul_norm h_zeta)
  have hf_nonneg (x : ℕ × ℕ × ℕ) : 0 ≤ f x := by positivity
  let pair (x : ℕ × ℕ × ℕ) : ℕ+ × ℕ+ := ((x.1 * x.2.1 ^ 2 / k).toPNat', (x.1 * x.2.2 ^ 2).toPNat')
  refine ⟨fun p ↦ ∑' x : pair ⁻¹' {p}, f x, (hf.hasSum.tsum_fiberwise pair).summable,
    fun p ↦ tsum_nonneg fun _ ↦ hf_nonneg _, fun n m ⟨r, hr⟩ ↦ ?_⟩
  obtain ⟨a, b, c, hn, hm⟩ : ∃ a b c : ℕ, k * n = a * b ^ 2 ∧ m = a * c ^ 2 := by
    -- With `g = gcd(k n, r)`, `k n = b g` and `r = c g` we get `b m = c² g`, so `b ∣ g`.
    obtain ⟨g, b, c, hg, h_cop, hn, rfl⟩ :
        ∃ g b c : ℕ, 0 < g ∧ b.Coprime c ∧ k * n = b * g ∧ r = c * g :=
      exists_coprime' (by simp : 0 < gcd (k * n) r)
    have h_bm : b * m = c ^ 2 * g := Nat.mul_left_cancel hg (by grind)
    obtain ⟨a, rfl⟩ : b ∣ g := (h_cop.pow_right 2).dvd_mul_left.mp ⟨m, h_bm.symm⟩
    exact ⟨a, b, c, by grind, Nat.mul_left_cancel (Nat.pos_of_mul_pos_right hg) (by grind)⟩
  have h_eq : (k * (n * m) : ℝ) ^ (-σ) = f (a, b, c) := by
    rify at hn hm
    have h_sq : (k * (n * m) : ℝ) = (a * (b * c)) ^ 2 := by grind
    simp (disch := positivity) only [f, h_sq, ← mul_rpow, ← rpow_two, ← rpow_mul]
  exact h_eq.trans_le
    ((hf.subtype _).le_tsum ⟨(a, b, c), by simp [pair, ← hn, ← hm]⟩ fun x _ ↦ hf_nonneg x)

/-- For `σ > 1/2`, the terms `(n m) ^ (-σ)` of the pairs `(n, m)` of positive integers for which
the odd part `ordCompl[2] (n m)` is a square, that is `n m = l²` or `2 l²`, have a nonnegative
summable majorant. -/
lemma exists_summable_ge_of_isSquare_ordCompl {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ W : ℕ+ × ℕ+ → ℝ, Summable W ∧ (∀ p : ℕ+ × ℕ+, 0 ≤ W p) ∧
      ∀ n m : ℕ+, IsSquare (ordCompl[2] (n * m : ℕ)) → (n * m : ℝ) ^ (-σ) ≤ W (n, m) := by
  choose W hW hW_nonneg hW_ge using exists_summable_ge_of_isSquare hσ
  refine ⟨fun p ↦ W 1 p + 2 ^ σ * W 2 p, (hW 1).add ((hW 2).mul_left _),
    fun p ↦ add_nonneg (hW_nonneg 1 p) (mul_nonneg (by positivity) (hW_nonneg 2 p)),
    fun n m ⟨l, hl⟩ ↦ ?_⟩
  have h_eq : 2 ^ (n * m : ℕ).factorization 2 * (l * l) = n * m := by
    simp only [← hl, ordProj_mul_ordCompl_eq_self]
  -- According to the parity of the exponent of `2`, `n m` or `2 n m` is a square.
  obtain ⟨e, he | he⟩ := ((n * m : ℕ).factorization 2).even_or_odd'
  · rw [he, pow_mul'] at h_eq
    have h_sq : IsSquare ((1 : ℕ+) * (n * m) : ℕ) :=
      ⟨2 ^ e * l, by simp [← h_eq, sq, mul_mul_mul_comm]⟩
    exact le_add_of_le_of_nonneg (by simpa using hW_ge 1 n m h_sq)
      (mul_nonneg (by positivity) (hW_nonneg 2 _))
  · rw [he, pow_succ, pow_mul'] at h_eq
    have h_sq : IsSquare ((2 : ℕ+) * (n * m) : ℕ) :=
      ⟨2 ^ (e + 1) * l, by simp [← h_eq, pow_succ, mul_assoc, mul_left_comm]⟩
    have h_two : (2 ^ (-σ) * (n * m : ℝ) ^ (-σ)) ≤ W 2 (n, m) := by
      simpa [mul_rpow] using hW_ge 2 n m h_sq
    rw [rpow_neg zero_le_two, inv_mul_le_iff₀ (by positivity)] at h_two
    exact le_add_of_nonneg_of_le (hW_nonneg 1 _) h_two

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `w = gaussianMonomial j` be the weight `z ^ j e^(-π z²)` and `n°` the odd part of `n`. For
`δ > 0` there is a summable `M`, depending only on `δ` and `j`, such that for `T > 0` and
`u ≥ 1 / T` we have `u |w(n u)| |w(m u)| |∑_{v ≤ T²} (-v/(n m)°)| ≤ M (n, m) T² u ^ (-2 δ)`. This
bounds the term of the pair `(n, m)` in the expanded mean square. -/
lemma exists_summable_mul_norm_sum_jacobiSym_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ+ × ℕ+ → ℝ, Summable M ∧ ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ n m : ℕ+,
      u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)| *
          ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ ≤
        M (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_mul_abs_gaussianMonomial_mul_le j (A := 1 / 2 + δ) (by positivity)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_mul_abs_gaussianMonomial_mul_le j (A := 3 / 2 + δ) (by positivity)
  obtain ⟨W, hW, hW_nonneg, hW_ge⟩ :=
    exists_summable_ge_of_isSquare_ordCompl (σ := 1 / 2 + δ) (by linarith)
  have h_zeta : Summable fun n : ℕ+ ↦ ‖(n : ℝ) ^ (-1 - δ / 2)‖ :=
    summable_pnat_iff_summable_nat.2 (summable_nat_rpow.2 (by linarith)).norm
  let C₃ : ℝ := C₂ * (2 * (1 + 2 / δ))
  refine ⟨fun p ↦ C₁ * W p + C₃ * ((p.1 : ℝ) ^ (-1 - δ / 2) * (p.2 : ℝ) ^ (-1 - δ / 2)),
    (hW.mul_left C₁).add ((summable_mul_of_summable_norm h_zeta h_zeta).mul_left C₃),
    fun T hT u hu n m ↦ ?_⟩
  have hu_pos : 0 < u := (inv_pos.2 hT).trans_le hu
  have hW_pair : 0 ≤ W (n, m) := hW_nonneg _
  by_cases h_sq : IsSquare (ordCompl[2] (n * m : ℕ))
  · -- The sum over `v` is at most `T²`.
    have h_triv : ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ ≤ T ^ 2 := by
      grw [norm_sum_le_of_le _ fun _ _ ↦ norm_jacobiSym_le_one _ _]
      simpa using floor_le (sq_nonneg T)
    calc _
      _ ≤ C₁ * u ^ (1 - 2 * (1 / 2 + δ)) * W (n, m) * T ^ 2 := by
        grw [hC₁ u hu_pos n m, hW_ge n m h_sq, h_triv]
      _ = C₁ * W (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · -- Pólya–Vinogradov bounds the sum over `v`, and the spare factor `u⁻²` is at most `T²`.
    have hu_sq : u ^ (-2 : ℝ) ≤ T ^ 2 := by
      grw [rpow_neg hu_pos.le, rpow_two, ← hu.le, inv_pow, inv_inv]
    calc _
      _ ≤ C₂ * u ^ (1 - 2 * (3 / 2 + δ)) * (n * m : ℝ) ^ (-(3 / 2 + δ)) *
          (2 * (1 + 2 / δ) * (n * m : ℝ) ^ (1 / 2 + δ / 2)) := by
        grw [hC₂ u hu_pos n m, norm_sum_jacobiSym_ordCompl_le hδ (by positivity) h_sq, Nat.cast_mul]
      _ = C₃ * ((n * m : ℝ) ^ (-(3 / 2 + δ)) * (n * m : ℝ) ^ (1 / 2 + δ / 2)) *
          (u ^ (-2 : ℝ) * u ^ (-2 * δ)) := by
        rw [← rpow_add hu_pos, show -2 + -2 * δ = 1 - 2 * (3 / 2 + δ) by ring]
        ring
      _ ≤ C₃ * ((n : ℝ) ^ (-1 - δ / 2) * (m : ℝ) ^ (-1 - δ / 2)) * (T ^ 2 * u ^ (-2 * δ)) := by
        grw [hu_sq, ← rpow_add (by positivity), show -(3 / 2 + δ) + (1 / 2 + δ / 2) = -1 - δ / 2
          by ring, mul_rpow (by positivity) (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- **Mean value.** Let `n°` be the odd part of `n`, `w(z) = z ^ j e^(-π z²)` and `δ > 0`. For
`T > 0`, `u ≥ 1 / T` and `|αₙ| ≤ 1`, the theta series `θ_v(u) = u ^ (1/2) ∑ₙ αₙ (-v/n°) w(n u)`
(`thetaSeries`) satisfy `∑_{1 ≤ v ≤ T²} |θ_v(u)|² ≪_δ T² u ^ (-2 δ)`. This is a form of an estimate
of Elliott.

It replaces Heath-Brown's quadratic large sieve: here the coefficients are bounded by `1`, the
weight is fixed, and the effective length `1 / u` of the sums is at most `T`, the square root of the
range of `v`. -/
theorem sum_sq_thetaSeries_jacobiSym_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ ^ 2 ≤
        C * (T ^ 2 * u ^ (-2 * δ)) := by
  -- Expand the square into a sum over pairs `(n, m)` with the inner sum `∑_v (-v / (n m)°)`.
  obtain ⟨M, hM, hM_ge⟩ := exists_summable_mul_norm_sum_jacobiSym_le j hδ
  refine ⟨∑' p, M p, fun T hT u hu α hα ↦ ?_⟩
  have hu_pos : 0 < u := (inv_pos.2 hT).trans_le hu
  let a (v : ℕ) (n : ℕ+) : ℂ := √u * (α n * J(-v | ordCompl[2] n) * gaussianMonomial j (n * u))
  let θ (v : ℕ) : ℂ := thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u
  have ha (v : ℕ) : HasSum (a v) (θ v) := (summable_and_norm_gaussianTheta_le (j := j)
    (norm_mul_jacobiSym_le_one hα v) hu_pos).1.hasSum.mul_left (√u : ℂ)
  have h_expand : HasSum (fun p : ℕ+ × ℕ+ ↦ ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, a v p.1 * star (a v p.2))
      (∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, θ v * star (θ v)) :=
    hasSum_sum fun v _ ↦ (ha v).mul (g := star (a v)) (ha v).star
      (summable_mul_of_summable_norm (ha v).summable.norm (ha v).summable.star.norm)
  have h_pair (n m : ℕ+) (v : ℕ) : a v n * star (a v m) =
      α n * star (α m) * (u * gaussianMonomial j (n * u) * gaussianMonomial j (m * u) : ℝ) *
        J(-v | ordCompl[2] (n * m : ℕ)) := by
    have h_sqrt : (√u : ℂ) * √u = u := mod_cast mul_self_sqrt hu_pos.le
    rw [ordCompl_mul, mul_right' _ (ordCompl_pos 2 n.ne_zero).ne' (ordCompl_pos 2 m.ne_zero).ne']
    simp only [a, star_mul', star_intCast, star_def, conj_ofReal, ofReal_mul, Int.cast_mul]
    linear_combination α n * (starRingEnd ℂ) (α m) * gaussianMonomial j (n * u) *
      gaussianMonomial j (m * u) * J(-v | ordCompl[2] n) * J(-v | ordCompl[2] m) * h_sqrt
  calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v‖ ^ 2
    _ ≤ ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, θ v * star (θ v)‖ := by
      simp_rw [star_def, mul_conj']
      exact mod_cast le_norm_self _
    _ ≤ _ := h_expand.norm_le_of_bounded (hM.hasSum.mul_right _) fun (n, m) ↦ by
      calc ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, a v n * star (a v m)‖
        _ = ‖α n‖ * ‖α m‖ * (u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)|) *
            ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ := by
          rw [sum_congr rfl fun v _ ↦ h_pair n m v, ← mul_sum]
          simp [abs_of_pos hu_pos]
        _ ≤ M (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by
          grw [hα, hα, one_mul, one_mul, hM_ge T hT u hu n m]

/-- For `|αₙ| ≤ 1` let `θ_v(u) = u ^ (1/2) ∑_{n ≥ 1} αₙ (-v/n°) w(n u)` be the `thetaSeries` with
the weight `w` of index `j`. Here `(-v/n°)` is the Jacobi symbol and `n°` is the odd part of `n`.
For `δ > 0` there is a `C` such that for all `T > 0` and all such `α` we have `∑_{0 < v ≤ T²}
∫_{1/T}^∞ |θ_v(u)| du / u ≤ C T ^ (2 + δ)`, the sum being over all `v`, prime or not: by
Cauchy–Schwarz and the mean value estimate, `∑_{v ≤ T²} |θ_v(u)| ≪ T² u ^ (-δ)` for `u ≥ 1 / T`. -/
lemma sum_integral_norm_thetaSeries_div_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
          ∫ u : ℝ in Set.Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ / u ≤
        C * T ^ (2 + δ) := by
  obtain ⟨C, hC⟩ := sum_sq_thetaSeries_jacobiSym_le j hδ
  refine ⟨√C / δ, fun T hT α hα ↦ ?_⟩
  let θ (v : ℕ) : ℝ → ℂ := thetaSeries j fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)
  have h_int (v : ℕ) : IntegrableOn (fun u ↦ ‖θ v u‖ / u) (Set.Ioi T⁻¹) :=
    integrableOn_norm_thetaSeries_div (norm_mul_jacobiSym_le_one hα v) (inv_pos.2 hT)
  have h_mean (u : ℝ) (hu : T⁻¹ < u) :
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖ ≤ √C * T ^ 2 * u ^ (-δ) := by
    have hu_pos : 0 < u := (inv_pos.2 hT).trans hu
    calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖
      _ ≤ √(T ^ 2 * (C * (T ^ 2 * u ^ (-2 * δ)))) := by
        grw [le_sqrt_of_sq_le sq_sum_le_card_mul_sum_sq, Nat.card_Ioc, Nat.sub_zero,
          floor_le (sq_nonneg T), hC T hT u hu.le α hα]
      _ = √C * T ^ 2 * u ^ (-δ) := by
        rw [mul_left_comm, sqrt_mul' _ (by positivity), mul_assoc]
        rw [show T ^ 2 * (T ^ 2 * u ^ (-2 * δ)) = (T ^ 2 * u ^ (-δ)) ^ 2 by
          simp [field, mul_pow, ← rpow_mul_natCast hu_pos.le, mul_comm δ], sqrt_sq (by positivity)]
  calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ∫ u : ℝ in Set.Ioi T⁻¹, ‖θ v u‖ / u
    _ = ∫ u : ℝ in Set.Ioi T⁻¹, ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖ / u :=
      (integral_finsetSum _ fun v _ ↦ h_int v).symm
    _ ≤ ∫ u : ℝ in Set.Ioi T⁻¹, √C * T ^ 2 * u ^ (-δ - 1) := by
      refine setIntegral_mono_on (integrable_finsetSum _ fun v _ ↦ h_int v)
        ((integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT)).const_mul _) measurableSet_Ioi
        fun u (hu : T⁻¹ < u) ↦ ?_
      have hu_pos : 0 < u := (inv_pos.2 hT).trans hu
      grw [← sum_div, h_mean u hu, rpow_sub_one hu_pos.ne', mul_div_assoc]
    _ = √C / δ * T ^ (2 + δ) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT)]
      simp [field, inv_rpow hT.le, rpow_neg hT.le, rpow_add hT]

/-- For `δ, T > 0` and `|αₙ| ≤ 1`, the sum over `v ≤ T²` of `thetaTailIntegral` (the integral over
`u > 1 / T` of `|θ_c(u)| + |θ_{μc}(u)|` against `du / u`) for the coefficients `cₙ = αₙ (-v/n°)` is
`≪_δ T ^ (2 + δ)`, where `n°` is the odd part of `n`. -/
lemma sum_thetaTailIntegral_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, thetaTailIntegral j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) T ≤
        C * T ^ (2 + δ) := by
  obtain ⟨C, hC⟩ := sum_integral_norm_thetaSeries_div_le j hδ
  refine ⟨C + C, fun T hT α hα ↦ ?_⟩
  -- The coefficients of `θ_{μc}` are those of `θ_c` with `α` replaced by `α μ`.
  simp_rw [thetaTailIntegral_eq_add (norm_mul_jacobiSym_le_one hα _) hT, mul_right_comm (α _),
    sum_add_distrib, add_mul]
  exact add_le_add (hC T hT α hα) (hC T hT _ (norm_mul_moebius_le_one hα))

/-- For a prime `d ≡ 7 mod 8` and `n ≠ 0`, `(2/d) = 1` and reciprocity give `(n/d) = (-d/n°)`, with
`n°` the odd part of `n`. -/
lemma legendreSym_eq_jacobiSym_ordCompl {d : ℕ} [Fact d.Prime] (h8 : d % 8 = 7) {n : ℕ}
    (hn : n ≠ 0) : legendreSym d n = J(-d | ordCompl[2] n) := by
  obtain ⟨k, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hn
  have hd : Odd d := odd_iff.2 (by omega)
  have h_two : J(2 | d) = 1 := by
    rw [jacobiSym.at_two hd, χ₈_nat_mod_eight, h8]
    rfl
  calc legendreSym d (2 ^ k * m : ℕ)
    _ = J(m | d) := by simp [to_jacobiSym, mul_left, pow_left, h_two]
    _ = J(-1 | m) * J(d | m) := by
      rw [quadratic_reciprocity' hm hd, qrSign, χ₄_nat_three_mod_four (by omega)]
    _ = J(-d | ordCompl[2] (2 ^ k * m)) := by
      rw [ordCompl_pow_mul_of_not_dvd k prime_two hm.not_two_dvd_nat, ← mul_left, neg_one_mul]

/-- The twist `quadTwist ψ d` of a primitive character `ψ` mod `M` by the Legendre symbol of an odd
prime `d` that does not divide `M` is primitive. -/
lemma isPrimitive_quadTwist {M d : ℕ} [NeZero M] [Fact d.Prime] {ψ : DirichletCharacter ℂ M}
    (hψ : ψ.IsPrimitive) (h2 : d ≠ 2) (hM : M.Coprime d) : (quadTwist ψ d).IsPrimitive := by
  -- Dividing the twist by one factor leaves the other, so `M` divides `n d` and `d` divides `n M`,
  -- where `n` is the conductor of the twist.
  let ε : DirichletCharacter ℂ d := (chiK d).ringHomComp (algebraMap ℤ ℂ)
  have h_twist (χ : DirichletCharacter ℂ M) :
      quadTwist χ d = χ.changeLevel ⟨d, rfl⟩ * ε.changeLevel (by simp) := rfl
  have hε_ne : ε ≠ 1 := fun h ↦ quadTwist_ne_one 1 d h2 hM (by simp [h_twist, h])
  have hε : ε.conductor = d := ((dvd_prime Fact.out).1 ε.conductor_dvd_level).resolve_left
    (mt eq_one_iff_conductor_eq_one.2 hε_ne)
  have h_dvd (χ : DirichletCharacter ℂ (M * d)) :
      (quadTwist ψ d * χ⁻¹).conductor ∣ (quadTwist ψ d).conductor * χ.conductor := by
    grw [conductor_mul_dvd_lcm_conductor, Nat.lcm_dvd_mul, conductor_inv]
  have hψ_cond : ψ.conductor = M := hψ
  have hMn : M ∣ (quadTwist ψ d).conductor * d := by
    simpa [h_twist, conductor_changeLevel, hε, hψ_cond] using h_dvd (ε.changeLevel (by simp))
  have hdn : d ∣ (quadTwist ψ d).conductor * M := by
    simpa [h_twist, conductor_changeLevel, mul_comm, hε, hψ_cond]
      using h_dvd (ψ.changeLevel ⟨d, rfl⟩)
  exact (quadTwist ψ d).conductor_dvd_level.antisymm
    (hM.mul_dvd_of_dvd_of_dvd (hM.dvd_mul_right.mp hMn) (hM.symm.dvd_mul_right.mp hdn))

/-- The number `d` is a prime, and the `L`-function of the twist `ψ (·/d)` (`quadTwist ψ d`) has a
zero in the box `re s ≥ β`, `|im s| ≤ H`. -/
structure IsPrimeWithTwistZero (ψ : DirichletCharacter ℂ N) (β H : ℝ) (d : ℕ) : Prop where
  /-- The number `d` is prime. -/
  [prime : Fact d.Prime]
  /-- The function `L(s, ψ (·/d))` vanishes at a point of the box. -/
  exists_zero : ∃ s : ℂ, β ≤ s.re ∧ |s.im| ≤ H ∧ (quadTwist ψ d).LFunction s = 0

open scoped Classical in
/-- Let `ψ` be primitive modulo `M`, `δ > 0` and `H` real. Then only `O(T ^ (2 - δ))` primes
`d ≡ 7 mod 8` with `M d ≤ T²` and prime to `M` have a twist `ψ (·/d)` whose `L`-function has a zero
in the box `re s ≥ 1/2 + 9 δ`, `|im s| ≤ H` (`IsPrimeWithTwistZero`): each has
`thetaTailIntegral > T ^ (2 δ)`, and the sum of these integrals is `≪ T ^ (2 + δ)`. -/
lemma exists_card_zero_quadTwist_le {δ : ℝ} (hδ : 0 < δ) (H : ℝ) {M : ℕ} [NeZero M]
    {ψ : DirichletCharacter ℂ M} (hψ : ψ.IsPrimitive) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      #{d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ M.Coprime d ∧ M * d ≤ T ^ 2 ∧
        IsPrimeWithTwistZero ψ (1 / 2 + 9 * δ) H d} ≤ C * T ^ (2 - δ) := by
  -- The parity `j` of the twists does not depend on `d`: it is opposite to that of `ψ`.
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, ψ (-1) = -(-1) ^ j.val := ψ.even_or_odd.elim
    (fun h ↦ ⟨1, h.trans (by norm_num)⟩) fun h ↦ ⟨0, h.trans (by norm_num)⟩
  obtain ⟨C, hC⟩ := sum_thetaTailIntegral_le j hδ
  refine ⟨C, ?_⟩
  filter_upwards [eventually_rpow_lt_thetaTailIntegral j hδ H, eventually_gt_atTop 0]
    with T h_lines hT
  let F (v : ℕ) : ℝ := thetaTailIntegral j (fun n : ℕ ↦ ψ n * J(-v | ordCompl[2] n)) T
  have h_large (d : ℕ) (h8 : d % 8 = 7) (hM : M.Coprime d) (hd : M * d ≤ T ^ 2)
      (h_twist : IsPrimeWithTwistZero ψ (1 / 2 + 9 * δ) H d) : T ^ (2 * δ) < F d := by
    have : Fact d.Prime := h_twist.prime
    obtain ⟨s, h_re, h_im, h_zero⟩ := h_twist.exists_zero
    have h_par : quadTwist ψ d (-1) = (-1) ^ j.val := by
      simpa [hj, legendreSym.at_neg_one (show d ≠ 2 by omega),
        χ₄_nat_three_mod_four (show d % 4 = 3 by omega)] using quadTwist_apply ψ d (-1)
    have h_coeff (n : ℕ+) : quadTwist ψ d n = ψ n * J(-d | ordCompl[2] (n : ℕ)) := by
      simpa [legendreSym_eq_jacobiSym_ordCompl h8 n.ne_zero] using quadTwist_apply ψ d (n : ℕ)
    simpa only [F, thetaTailIntegral, thetaSeries, gaussianTheta, h_coeff] using
      h_lines (isPrimitive_quadTwist hψ (by omega) hM) (quadTwist_ne_one ψ d (by omega) hM)
        h_par (mod_cast hd) h_re h_im h_zero
  have hF (v : ℕ) : 0 ≤ F v := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    div_nonneg (by positivity) ((inv_pos.2 hT).trans hu).le
  -- The number of these primes times `T ^ (2 δ)` is at most `∑ F v`.
  refine le_of_mul_le_mul_right ?_ (rpow_pos_of_pos hT (2 * δ))
  let S : Finset ℕ := {d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ M.Coprime d ∧ M * d ≤ T ^ 2 ∧
    IsPrimeWithTwistZero ψ (1 / 2 + 9 * δ) H d}
  calc #S * T ^ (2 * δ)
    _ ≤ ∑ d ∈ S, F d := by
      simpa using card_nsmul_le_sum S F _ fun d hd_mem ↦
        have ⟨_, h8, hM, hd, h_twist⟩ := mem_filter.1 hd_mem
        (h_large d h8 hM hd h_twist).le
    _ ≤ ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, F v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ ↦ hF v
    _ ≤ C * T ^ (2 + δ) := hC T hT _ fun n ↦ ψ.norm_le_one n
    _ = C * T ^ (2 - δ) * T ^ (2 * δ) := by
      rw [mul_assoc, ← rpow_add hT]
      ring_nf

/-- A prime `d` of the class `a` modulo `N` is bad if some `L(s, ξ (·/d))`, with `ξ` modulo `N`, has
a zero in the box `re s ≥ β`, `|im s| ≤ H`. -/
def IsBadPrime (a : ZMod N) (β H : ℝ) (d : ℕ) : Prop :=
  (d : ZMod N) = a ∧ ∃ ξ : DirichletCharacter ℂ N, IsPrimeWithTwistZero ξ β H d

open scoped Classical in
/-- **Bad primes are rare.** Let `β = 1/2 + 9 δ` with `δ > 0`, and let `a` be a class modulo `N` all
of whose primes are `≡ 7 mod 8` and prime to `N` (this holds if `8 ∣ N` and `a ≡ 7 mod 8` is prime
to `N`). The number of primes `d ≤ X` of the class that are bad (`IsBadPrime`: some `L(s, ξ (·/d))`
with `ξ` modulo `N` has a zero with `re s ≥ β`, `|im s| ≤ H`) is `O(X ^ (1 - δ / 2))`. -/
lemma zero_density_quadTwist {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ) (H : ℝ) {a : ZMod N}
    (h_class : ∀ d : ℕ, d.Prime → (d : ZMod N) = a → d % 8 = 7 ∧ N.Coprime d) :
    (fun X : ℕ ↦ (#{d ∈ Ioc 0 X | IsBadPrime a (1 / 2 + 9 * δ) H d} : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ (1 - δ / 2) := by
  -- Take `T² = N X`, pass from each `ξ` to the primitive character that induces it, and sum.
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h_exists (ξ : DirichletCharacter ℂ N) :
      ∃ (M : ℕ) (hMN : M ∣ N) (ψ : DirichletCharacter ℂ M),
        NeZero M ∧ ψ.IsPrimitive ∧ changeLevel hMN ψ = ξ :=
    exists_isPrimitive_changeLevel_eq ξ
  choose M hMN ψ hM hψ h_induced using h_exists
  let S (ξ : DirichletCharacter ℂ N) (T : ℝ) : Finset ℕ :=
    {d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ (M ξ).Coprime d ∧ M ξ * d ≤ T ^ 2 ∧
      IsPrimeWithTwistZero (ψ ξ) (1 / 2 + 9 * δ) H d}
  have h_card (ξ : DirichletCharacter ℂ N) :
      ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, #(S ξ T) ≤ C * T ^ (2 - δ) :=
    exists_card_zero_quadTwist_le hδ H (hψ ξ)
  choose C hC using h_card
  have h_tendsto : Tendsto (fun X : ℕ ↦ √(N * X)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hN)
  refine .of_bound ((∑ ξ, C ξ) * N ^ (1 - δ / 2)) ?_
  -- The bounds for all `ξ` hold at `T = √(N X)` once `X` is large.
  filter_upwards [h_tendsto.eventually (eventually_all.2 hC)] with X hX
  set T : ℝ := √(N * X)
  have hT : T ^ 2 = N * X := sq_sqrt (by positivity)
  have h_pow : T ^ (2 - δ) = N ^ (1 - δ / 2) * X ^ (1 - δ / 2) := by
    rw [← mul_rpow hN.le X.cast_nonneg, ← hT, ← rpow_natCast_mul (sqrt_nonneg _), Nat.cast_ofNat,
      mul_one_sub, mul_div_cancel₀ δ two_ne_zero]
  suffices h_subset : {d ∈ Ioc 0 X | IsBadPrime a (1 / 2 + 9 * δ) H d} ⊆ univ.biUnion (S · T) by
    rw [Real.norm_natCast, norm_of_nonneg (by positivity), mul_assoc, ← h_pow, sum_mul]
    calc (#{d ∈ Ioc 0 X | IsBadPrime a (1 / 2 + 9 * δ) H d} : ℝ)
      _ ≤ ∑ ξ, (#(S ξ T) : ℝ) := mod_cast (card_le_card h_subset).trans card_biUnion_le
      _ ≤ ∑ ξ, C ξ * T ^ (2 - δ) := sum_le_sum fun ξ _ ↦ hX ξ
  intro d hd
  obtain ⟨hd_mem, hd_class, ξ, h_twist⟩ := mem_filter.1 hd
  have hd_prime : Fact d.Prime := h_twist.prime
  obtain ⟨s, h_re, h_im, h_zero⟩ := h_twist.exists_zero
  obtain ⟨hd_pos, hd_le⟩ := mem_Ioc.1 hd_mem
  obtain ⟨h8, h_coprime⟩ := h_class d hd_prime.out hd_class
  have h_coprime' : (M ξ).Coprime d := h_coprime.of_dvd_left (hMN ξ)
  have h_cond : M ξ * d ≤ N * X := Nat.mul_le_mul (le_of_dvd (NeZero.pos N) (hMN ξ)) hd_le
  -- The `L`-functions of the two twists differ by Euler factors, which do not vanish at `s`.
  have h_level : quadTwist ξ d =
      (quadTwist (ψ ξ) d).changeLevel (Nat.mul_dvd_mul_right (hMN ξ) d) := by
    conv_lhs => rw [← h_induced ξ]
    simp [quadTwist, ← changeLevel_trans]
  have h_zero' : (quadTwist (ψ ξ) d).LFunction s = 0 := by
    rw [h_level, LFunction_changeLevel _ _ (.inl (quadTwist_ne_one _ d (by omega) h_coprime'))]
      at h_zero
    exact (mul_eq_zero.1 h_zero).resolve_right (prod_euler_factor_ne_zero _ (by linarith))
  have h_cond' : (M ξ : ℝ) * d ≤ T ^ 2 :=
    (mod_cast h_cond : (M ξ : ℝ) * d ≤ N * X).trans hT.ge
  refine mem_biUnion.2 ⟨ξ, mem_univ ξ, mem_filter.2 ⟨mem_Ioc.2 ⟨hd_pos, ?_⟩,
    h8, h_coprime', h_cond', ⟨s, h_re, h_im, h_zero'⟩⟩⟩
  rw [hT, ← Nat.cast_mul, floor_natCast]
  exact (Nat.le_mul_of_pos_left d (NeZero.pos _)).trans h_cond

/-- **Choice of the prime.** Let `β > 1/2`, `H` real and `a` an invertible class mod `N` all of
whose primes are `≡ 7 mod 8` and prime to `N`. For some prime `d` of the class no `L(s, ξ (·/d))`,
`ξ` mod `N`, vanishes in `β ≤ re s`, `|im s| ≤ H`. Here `quadTwist ξ d` is `ξ (·/d)`, and
`entireL` is `L`, as the twists are not principal.

The bound on bad primes is played against the divergence of `∑ log p / p` over the class
(Dirichlet), so the prime number theorem for progressions is not needed. -/
lemma exists_entireL_quadTwist_ne_zero {N : ℕ} [NeZero N] {β : ℝ} (H : ℝ) {a : ZMod N}
    (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h_class : ∀ d : Primes, ((d : ℕ) : ZMod N) = a → (d : ℕ) % 8 = 7 ∧ N.Coprime d) :
    ∃ d : Primes, ((d : ℕ) : ZMod N) = a ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
      β ≤ s.re → |s.im| ≤ H → entireL (quadTwist ξ d) s ≠ 0 := by
  classical
  -- We may assume `β < 1`, as a smaller `β` gives a larger box.
  wlog hβ_lt : β < 1 generalizing β with h_lt_one
  · obtain ⟨d, hd, h_ne⟩ := h_lt_one (β := 3 / 4) (by norm_num) (by norm_num)
    exact ⟨d, hd, fun ξ s h_re ↦ h_ne ξ s (by linarith)⟩
  obtain ⟨δ, rfl⟩ : ∃ δ, β = 1 / 2 + 9 * δ := ⟨(β - 1 / 2) / 9, by ring⟩
  have hδ : 0 < δ := by linarith
  -- If every prime of the class were bad, only `O(X ^ (1 - δ / 2))` of them would be at most `X`,
  -- so `∑ log d / d` over the class would converge.
  by_contra! h_all
  have h_bad (d : Primes) (hd_class : ((d : ℕ) : ZMod N) = a) :
      IsBadPrime a (1 / 2 + 9 * δ) H d := by
    obtain ⟨ξ, s, h_re, h_im, h_zero⟩ := h_all d hd_class
    obtain ⟨h8, h_coprime⟩ := h_class d hd_class
    rw [entireL, ite_eq_right (quadTwist_ne_one ξ _ (by omega) h_coprime)] at h_zero
    exact ⟨hd_class, ξ, ⟨s, h_re, h_im, h_zero⟩⟩
  let f (n : ℕ) : ℂ := if n.Prime ∧ n = a then 1 else 0
  have h_count : (fun X ↦ ∑ n ∈ Icc 1 X, ‖f n‖) =O[atTop] fun X : ℕ ↦ (X : ℝ) ^ (1 - δ / 2) := by
    refine .trans (.of_norm_le fun X ↦ ?_)
      (zero_density_quadTwist hδ H fun d hd ↦ h_class ⟨d, hd⟩)
    simp only [f, apply_ite norm, norm_one, norm_zero, sum_boole, Real.norm_natCast, Nat.cast_le]
    -- Every prime of the class is bad, so it is counted by `zero_density_quadTwist`.
    refine card_le_card fun d hd ↦ ?_
    obtain ⟨hd_mem, hd_prime, hd_class⟩ := mem_filter.1 hd
    exact mem_filter.2 ⟨by simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hd_mem,
      h_bad ⟨d, hd_prime⟩ hd_class⟩
  have h_conv : LSeriesSummable f (1 - δ / 2 / 2) :=
    LSeriesSummable_of_sum_norm_bigO h_count (by linarith) (by simpa)
  have h_log : LSeriesSummable (logMul f) 1 := LSeriesSummable_logMul_of_lt_re
    (h_conv.abscissaOfAbsConv_le.trans_lt (mod_cast by simpa))
  -- The terms `Λ(p) / p` of the divergent series are those of this one, as `Λ(p) = log p`.
  refine not_summable_residueClass_prime_div ha (h_log.norm.of_norm_bounded fun n ↦ ?_)
  show ‖(if n.Prime then residueClass a n else 0) / n‖ ≤ ‖term (logMul f) 1 n‖
  simp +contextual [f, Set.indicator, term, apply_ite, ite_and, ← natCast_log,
    vonMangoldt_apply_prime]

end New

end

section

/-!
# A weighted prime-counting error term and its poles at zeros of L-functions

Let `d` be a prime and `χ_K = (·/d)` the Legendre symbol. We study the remainder `R_q` of a weighted
sum over the prime powers `n ≡ 1` modulo `q` with `χ_K(n) ≠ 1`. Its Laplace transform sees the zeros
of the Dirichlet `L`-functions modulo `q` and of their twists by `χ_K`.

* `New.lambdaKResidueClass`: the weight `λ(n) = Λ(n) (1 - χ_K(n))` on `n ≡ 1` modulo `q`; it is
  nonnegative.
* `New.logDerivMean`: the mean `G_q` over the characters `ψ` modulo `q` of the differences of the
  logarithmic derivatives of `New.entireL (New.quadTwist ψ d)` and `New.entireL ψ`, less `1 / φ(q)`.
* `New.primeRemainder`: `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - re G_q(1)`.
* `New.LSeries_lambdaKResidueClass_eq_add_logDerivMean`: for odd `d` prime to `q`, the Dirichlet
  series of `λ` is `s / (φ(q) (s - 1)) + G_q(s)` in `re s > 1`.
* `New.isPolar_primeRemainder`: for `d ≡ 7` modulo `8` prime to `q`, the transform of
  `v ↦ R_q(e ^ v)` has at most simple poles in `re s > 0`, none at `1`, and at `s ≠ 1` with the
  residue `(n(s) - n'(s)) / (φ(q) s (1 - s))`, where `n(s)` and `n'(s)` are the sums of the orders
  at `s` of these `L`-functions and of their twists.

Here `New.entireL ψ` is `L(s, ψ)`, times `s - 1` if `ψ` is principal, `New.quadTwist ψ d` is the
character `ψ χ_K`, and `New.chowlaSelbergConst d` is, for odd `d`, `γ - re L'/L(1, χ_K)`, with `γ`
Euler's constant.

## Relation to the literature

The transform of a weighted prime sum in a residue class is computed by orthogonality of characters
and truncated summation. Source: Davenport, Multiplicative Number Theory.
-/

noncomputable section

open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real Topology
  vonMangoldt

namespace New

variable (d : ℕ) [Fact d.Prime] (q : ℕ)

/-! ### The weights, their truncated sums and the error term -/

/-- The weight `λ(n) = Λ(n) (1 - χ_K(n))` for `n ≡ 1` mod `q`, and `0` for other `n`. Here `Λ` is
the von Mangoldt function and `χ_K = chiK d` is the Legendre symbol `(·/d)`. -/
def lambdaKResidueClass (n : ℕ) : ℝ := residueClass (1 : ZMod q) n * (1 - chiK d n)

/-- The sum `y ^ (-r) ∑_{1 ≤ n ≤ y} λ(n) n ^ (r - 1)` with `λ = lambdaKResidueClass d q`, used for
`r = 0` and `r = 1`. -/
def lambdaKSum (r : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, lambdaKResidueClass d q n / n * n ^ r) / y ^ r

/-- The function `G_q` with `φ(q) G_q = (L_q^K)' / L_q^K - L_q' / L_q - 1` away from the zeros of
`L_q` and `L_q^K`, which are the products of the `entireL ψ` and of the `entireL (quadTwist ψ d)`
over all characters `ψ` mod `q`. For odd `d` prime to `q` and `re s > 1` it is
`∑ λ(n) n ^ (-s) - s / (φ(q) (s - 1))`. -/
def logDerivMean [NeZero q] (s : ℂ) : ℂ :=
  (∑ ψ : DirichletCharacter ℂ q,
    (logDeriv (entireL (quadTwist ψ d)) s - logDeriv (entireL ψ) s) - 1) / φ q

/-- The remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`, with
`λ = lambdaKResidueClass d q` and `c_q = re G_q(1)`, `G_q = logDerivMean d q`; see
`primeRemainder_eq_sum_posPart`. For odd `d` prime to `q` this is the constant for which
`R_q(x) → 0` as `x → ∞`, as `tendsto_primeRemainder` in `New.Reduction.Zeros.PrimeNumberTheorem`
proves. -/
def primeRemainder [NeZero q] (x : ℝ) : ℝ :=
  lambdaKSum d q 0 x - lambdaKSum d q 1 x - x.log / φ q - re (logDerivMean d q 1)

/-- For a prime `d`, the Legendre symbol `chiK d n = (n/d)` takes the values `0`, `1` and `-1`, so
`0 ≤ 1 - (n/d) ≤ 2`. -/
lemma one_sub_chiK_mem_Icc (n : ℕ) : 1 - (chiK d n : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
  obtain h_val | h_val | h_val :
      legendreSym d n = 0 ∨ legendreSym d n = 1 ∨ legendreSym d n = -1 :=
    quadraticChar_isQuadratic (ZMod d) ((n : ℤ) : ZMod d) <;>
    norm_num [chiK_eq_legendreSym, h_val]

lemma lambdaKResidueClass_nonneg (n : ℕ) : 0 ≤ lambdaKResidueClass d q n :=
  mul_nonneg (residueClass_nonneg 1 n) (one_sub_chiK_mem_Icc d n).1

variable {d q} in
/-- For a prime `d` and any `q : ℕ`, the weight `lambdaKResidueClass d q n`, which is
`Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q` and `0` otherwise, is at most `2 Λ(n)`, where
`Λ = vonMangoldt`. -/
lemma lambdaKResidueClass_le_two_mul_vonMangoldt (n : ℕ) :
    lambdaKResidueClass d q n ≤ 2 * vonMangoldt n := by
  obtain ⟨h_chi_nonneg, h_chi_le⟩ := one_sub_chiK_mem_Icc d n
  rw [lambdaKResidueClass, mul_comm 2]
  exact mul_le_mul (residueClass_le 1 n) h_chi_le h_chi_nonneg vonMangoldt_nonneg

lemma lambdaKResidueClass_le_two_mul (n : ℕ) : lambdaKResidueClass d q n ≤ 2 * n :=
  calc
    lambdaKResidueClass d q n ≤ 2 * vonMangoldt n := lambdaKResidueClass_le_two_mul_vonMangoldt n
    _ ≤ 2 * Real.log n := mul_le_mul_of_nonneg_left vonMangoldt_le_log zero_le_two
    _ ≤ 2 * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) zero_le_two

/-- A bound of Mertens's type: `∑_{n ≤ N} Λ(n) / n ≤ 2 log N`. -/
lemma sum_vonMangoldt_div_le (N : ℕ) : ∑ n ∈ Ioc 0 N, vonMangoldt n / n ≤ 2 * Real.log N := by
  -- Use `N / n ≤ 2 ⌊N / n⌋` for `n ≤ N` and `∑ Λ(n) ⌊N / n⌋ = log N! ≤ N log N`.
  obtain rfl | hN := N.eq_zero_or_pos
  · simp
  have h_floor (n : ℕ) (hn : n ∈ Ioc 0 N) : (N : ℝ) / n ≤ 2 * (N / n : ℕ) := by
    obtain ⟨hn_pos, hn_le⟩ := mem_Ioc.1 hn
    have h_one : (1 : ℝ) ≤ (N / n : ℕ) := mod_cast Nat.div_pos hn_le hn_pos
    have h_lt : (N : ℝ) / n < (N / n : ℕ) + 1 := by
      simpa [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((N : ℝ) / n)
    linarith
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hN)
  calc (N : ℝ) * ∑ n ∈ Ioc 0 N, vonMangoldt n / n
      ≤ ∑ n ∈ Ioc 0 N, vonMangoldt n * (2 * (N / n : ℕ)) := by
        simp only [mul_sum, mul_div_left_comm (N : ℝ)]
        exact sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (h_floor n hn) vonMangoldt_nonneg
    _ = 2 * ∑ n ∈ Ioc 0 N, Real.log n := by
        simp only [mul_left_comm _ (2 : ℝ), ← mul_sum, ← sum_Ioc_mul_zeta_eq_sum,
          vonMangoldt_mul_zeta, log_apply]
    _ ≤ 2 * ∑ _n ∈ Ioc 0 N, Real.log N := by gcongr with n hn <;> simp_all [mem_Ioc]
    _ = N * (2 * Real.log N) := by simp [mul_left_comm]

lemma lambdaKResidueClass_nonneg_and_abs_le (n : ℕ) :
    0 ≤ lambdaKResidueClass d q n ∧ |lambdaKResidueClass d q n| ≤ 2 * n :=
  ⟨lambdaKResidueClass_nonneg d q n,
    (abs_of_nonneg (lambdaKResidueClass_nonneg d q n)).trans_le
      (lambdaKResidueClass_le_two_mul d q n)⟩

/-- Growth of the truncated sums. Let `d` be a prime, `q` any natural number, and
`λ = lambdaKResidueClass d q` the weight `Λ(n) (1 - (n/d))` on `n ≡ 1` mod `q` and `0` elsewhere,
with `(·/d)` the Legendre symbol. For every `r : ℕ` and real `v`, the sum `lambdaKSum d q r y = y ^
(-r) ∑_{1 ≤ n ≤ y} λ(n) n ^ (r - 1)` at `y = e ^ v` has absolute value at most `2 e ^ v`. -/
lemma abs_lambdaKSum_exp_le (r : ℕ) (v : ℝ) : |lambdaKSum d q r (rexp v)| ≤ 2 * rexp v := by
  -- There are at most `exp v` terms, each at most `2 * exp v ^ r` since `0 ≤ λ(n) ≤ 2 n`.
  have h_term (n : ℕ) (hn : n ∈ Icc 1 ⌊rexp v⌋₊) :
      |lambdaKResidueClass d q n / n * n ^ r| ≤ 2 * rexp v ^ r := by
    have hn_le : (n : ℝ) ≤ rexp v := (le_floor_iff (exp_nonneg v)).1 (mem_Icc.1 hn).2
    have h_div : lambdaKResidueClass d q n / n ≤ 2 :=
      div_le_of_le_mul₀ n.cast_nonneg zero_le_two (lambdaKResidueClass_le_two_mul d q n)
    rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg (lambdaKResidueClass_nonneg d q n)]
    gcongr
  rw [lambdaKSum, abs_div, abs_pow, Real.abs_exp, div_le_iff₀ (by positivity), mul_assoc,
    mul_left_comm]
  calc |∑ n ∈ Icc 1 ⌊rexp v⌋₊, lambdaKResidueClass d q n / n * n ^ r|
      ≤ ∑ _n ∈ Icc 1 ⌊rexp v⌋₊, 2 * rexp v ^ r :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum h_term)
    _ = ⌊rexp v⌋₊ * (2 * rexp v ^ r) := by simp
    _ ≤ rexp v * (2 * rexp v ^ r) :=
      mul_le_mul_of_nonneg_right (floor_le (exp_nonneg v)) (by positivity)

variable [NeZero q]

/-- Let `d` be a prime and `χ_K = quadTwist 1 d` the Legendre symbol `(·/d)` as a complex character
mod `1 * d`. Let `E = entireL χ_K`, which is `L(s, χ_K)` if `d` is odd and `(s - 1) L(s, χ_K)` if
`d = 2`. For the modulus `q = 1`, `G₁ = logDerivMean d 1` is `E'/E - Z'/Z - 1` with
`Z(s) = (s - 1) ζ(s)`, and `re G₁(1) = -1 - γ + re E'/E(1)`. -/
lemma re_logDerivMean_one_eq_add_re_logDeriv : (logDerivMean d 1 1).re =
    -1 - eulerMascheroniConstant + (logDeriv (entireL (quadTwist (N := 1) 1 d)) 1).re := by
  -- For the trivial character mod `1`, `entireL` is `(s - 1) ζ(s)`, whose logarithmic derivative at
  -- `1` is `γ`.
  have h_zeta : entireL (1 : DirichletCharacter ℂ 1) = riemannZeta₁ := by
    have h_eq (s : ℂ) (hs : s ≠ 1) : (s - 1) * riemannZeta s = riemannZeta₁ s := by
      rw [riemannZeta_eq_inv_sub_mul hs, mul_inv_cancel_left₀ (sub_ne_zero.2 hs)]
    simpa [entireL, Function.update_eq_iff] using h_eq
  have h_mean : (logDerivMean d 1 1).re =
      (logDeriv (entireL (quadTwist (N := 1) 1 d)) 1).re - eulerMascheroniConstant - 1 := by
    simp [logDerivMean, logDeriv, level_one, h_zeta]
  linarith

/-- For a prime `d` and the modulus `q = 1`, the value at `s = 1` of `G₁ = logDerivMean d 1` has
real part `-1 - chowlaSelbergConst d`. -/
lemma re_logDerivMean_one : (logDerivMean d 1 1).re = -1 - chowlaSelbergConst d := by
  rw [re_logDerivMean_one_eq_add_re_logDeriv, chowlaSelbergConst]
  ring

/-- The function `G_q = logDerivMean d q` is analytic in `re s ≥ 1`, where no `entireL χ`
vanishes. -/
lemma analyticAt_logDerivMean_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (logDerivMean d q) s := by
  unfold logDerivMean
  refine (AnalyticAt.sub ?_ analyticAt_const).div_const
  apply Finset.analyticAt_fun_sum
  intro ψ _
  exact (((analyticAt_entireL (quadTwist ψ d) s).deriv).div
    (analyticAt_entireL (quadTwist ψ d) s) (entireL_ne_zero _ hs)).sub
    (((analyticAt_entireL ψ s).deriv).div (analyticAt_entireL ψ s) (entireL_ne_zero _ hs))

/-- Growth of the remainder: for a prime `d`, `q ≥ 1` and `v ≥ 0`,
`|R_q(e ^ v)| ≤ (|re G_q(1)| + 5) e ^ v`. -/
lemma abs_primeRemainder_exp_le {v : ℝ} (hv : 0 ≤ v) :
    |primeRemainder d q (rexp v)| ≤ (|re (logDerivMean d q 1)| + 5) * rexp v := by
  have h_log : |v / φ q| ≤ rexp v := by
    rw [abs_of_nonneg (by positivity)]
    linarith [div_le_self hv (mod_cast NeZero.one_le : (1 : ℝ) ≤ φ q), add_one_le_exp v]
  set c : ℝ := re (logDerivMean d q 1) with hc
  calc
    |primeRemainder d q (rexp v)|
        ≤ |lambdaKSum d q 0 (rexp v)| + |lambdaKSum d q 1 (rexp v)| + |v / φ q| + |c| := by
      grw [primeRemainder, Real.log_exp, ← hc, abs_sub, abs_sub, abs_sub]
    _ ≤ 2 * rexp v + 2 * rexp v + rexp v + |c| * rexp v := by
      gcongr
      exacts [abs_lambdaKSum_exp_le d q 0 v, abs_lambdaKSum_exp_le d q 1 v,
        le_mul_of_one_le_right (abs_nonneg c) (one_le_exp hv)]
    _ = (|c| + 5) * rexp v := by ring

variable {d q}

/-- In the remainder `primeRemainder d q z = ∑_{1 ≤ n ≤ z} λ(n) (1/n - 1/z) - log z / φ(q) - re
G_q(1)` with `z > 0`, the sum equals `∑_{1 ≤ n ≤ A} λ(n) (1/n - 1/z)⁺` for any integer `A ≥ ⌊z⌋`. -/
lemma primeRemainder_eq_sum_posPart {A : ℕ} {z : ℝ} (hz_pos : 0 < z) (hz_le : ⌊z⌋₊ ≤ A) :
    primeRemainder d q z = ∑ n ∈ Icc 1 A,
      lambdaKResidueClass d q n * (1 / n - 1 / z)⁺ - z.log / φ q -
      re (logDerivMean d q 1) := by
  simp only [primeRemainder, lambdaKSum, sum_div, ← sum_sub_distrib, sub_left_inj]
  -- The positive part of `1 / n - 1 / z` vanishes for `z < n` and is the number itself for `n ≤ z`.
  refine sum_subset_zero_on_sdiff (Icc_subset_Icc_right hz_le) (fun n hn ↦ ?_) fun n hn ↦ ?_
  · have hz_lt : z < n := Nat.lt_of_floor_lt (by grind)
    rw [posPart_of_nonpos (sub_nonpos.2 (by gcongr)), mul_zero]
  · have hn_le : (n : ℝ) ≤ z := (Nat.le_floor_iff hz_pos.le).1 (mem_Icc.1 hn).2
    have hn_pos : 0 < n := (mem_Icc.1 hn).1
    rw [posPart_of_nonneg (sub_nonneg.2 (by gcongr))]
    field

/-- In the remainder `primeRemainder d q z = ∑_{1 ≤ n ≤ z} λ(n) (1/n - 1/z) - log z / φ(q) - re
G_q(1)` with `z > 0`, the sum equals `A⁻¹ ∑_{1 ≤ n ≤ A} λ(n) (A/n - A/z)⁺` for any integer
`A ≥ z`. -/
lemma primeRemainder_eq_sum (A : ℕ) {z : ℝ} (hz_pos : 0 < z) (hz_le : z ≤ A) :
    primeRemainder d q z = ∑ n ∈ Icc 1 A,
      lambdaKResidueClass d q n * (A / n - A / z)⁺ / A - z.log / φ q -
      re (logDerivMean d q 1) := by
  have hA : (0 : ℝ) < A := hz_pos.trans_le hz_le
  have h_scale (n : ℕ) : (A / n - A / z : ℝ)⁺ = A * (1 / n - 1 / z)⁺ := by
    simp [posPart_def, mul_max_of_nonneg, hA.le, mul_sub, div_eq_mul_inv]
  simp [primeRemainder_eq_sum_posPart hz_pos (Nat.floor_le_of_le hz_le), h_scale, mul_div_assoc,
    hA.ne']

/-! ### The Dirichlet series and the Laplace transform -/

omit [NeZero q] in
/-- Partial summation. For every `r : ℕ` and `re s > 2`, the series `∑ λ(n) n ^ (-s)` is `s + r - 1`
times the Laplace transform at `s - 1` of `v ↦ lambdaKSum d q r (e ^ v)`. -/
lemma LSeries_lambdaKResidueClass {s : ℂ} (hs : 2 < s.re) (r : ℕ) :
    LSeries (fun n : ℕ ↦ lambdaKResidueClass d q n) s =
      (s + r - 1) *
        ∫ v : ℝ in Set.Ioi 0, lambdaKSum d q r (rexp v) * Complex.exp ((1 - s) * v) := by
  -- Partial summation for the coefficients `f n = λ(n) n ^ (r - 1)` at `s + r - 1`, followed by
  -- the substitution `t = e ^ v`.
  let f (n : ℕ) : ℂ := lambdaKResidueClass d q n / n * n ^ r
  have h_sum : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 + r : ℝ) := by
    refine .of_bound 2 ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := mod_cast hn
    have h_bound := abs_lambdaKSum_exp_le d q r (Real.log n)
    rw [Real.exp_log hn_pos] at h_bound
    simpa [f, abs_of_nonneg, lambdaKResidueClass_nonneg, lambdaKSum, hn, div_le_iff₀, abs_div,
      rpow_add, field] using h_bound
  have h_re : 1 + (r : ℝ) < (s + r - 1).re := by
    linarith [show (s + r - 1).re = s.re + r - 1 by simp]
  have h_subst (v : ℝ) :
      rexp v • ((∑ k ∈ Icc 1 ⌊rexp v⌋₊, f k) * (rexp v : ℂ) ^ (-(s + r - 1 + 1))) =
        lambdaKSum d q r (rexp v) * cexp ((1 - s) * v) := by
    simp [f, lambdaKSum, field, cpow_add, cpow_neg, sub_mul, Complex.exp_sub, cpow_def _ s,
      Complex.log_exp, mul_comm s, le_of_lt, pi_pos]
  calc
    LSeries (fun n : ℕ ↦ lambdaKResidueClass d q n) s = LSeries f (s + r - 1) := by
      refine tsum_congr fun n ↦ ?_
      obtain rfl | hn := eq_or_ne n 0 <;> simp [f, cpow_sub, cpow_add, field, *]
    _ = (s + r - 1) * ∫ t in .Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + r - 1 + 1)) :=
      LSeries_eq_mul_integral' f (by positivity) h_re h_sum
    _ = (s + r - 1) * ∫ v : ℝ in .Ioi 0, lambdaKSum d q r (rexp v) * cexp ((1 - s) * v) := by
      simp only [← Real.exp_zero, ← integral_comp_exp_Ioi, h_subst]

/-- Let `d` be an odd prime coprime to `q ≥ 1`, `χ_K = (·/d)` the Legendre symbol, and
`λ = lambdaKResidueClass d q` the weight `Λ(n) (1 - χ_K(n))` on `n ≡ 1` mod `q` and `0` elsewhere.
For `re s > 1`, `∑ λ(n) n ^ (-s) = s / (φ(q) (s - 1)) + G_q(s)`. -/
lemma LSeries_lambdaKResidueClass_eq_add_logDerivMean (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ lambdaKResidueClass d q n) s =
      s / (φ q * (s - 1)) + logDerivMean d q s := by
  -- Orthogonality of the characters mod `q` expresses `λ` through `ψ Λ - ψ χ_K Λ`.
  let a (ψ : DirichletCharacter ℂ q) : ℕ → ℂ :=
    (fun n : ℕ ↦ ψ n * vonMangoldt n) - fun n : ℕ ↦ quadTwist ψ d n * vonMangoldt n
  have h_orth (n : ℕ) :
      (lambdaKResidueClass d q n : ℂ) = ((φ q : ℂ)⁻¹ • ∑ ψ : DirichletCharacter ℂ q, a ψ) n := by
    have h_twist (ψ : DirichletCharacter ℂ q) : quadTwist ψ d n = ψ n * legendreSym d n :=
      mod_cast quadTwist_apply ψ d n
    simp [a, lambdaKResidueClass, chiK_eq_legendreSym, residueClass_apply, h_twist, ← sum_mul,
      field]
  -- No twist is principal, so only `ψ = 1` contributes the term `1 / (s - 1)`.
  let D (ψ : DirichletCharacter ℂ q) : ℂ :=
    logDeriv (entireL (quadTwist ψ d)) s - logDeriv (entireL ψ) s
  have h_series (ψ : DirichletCharacter ℂ q) :
      LSeriesHasSum (a ψ) s ((if ψ = 1 then 1 else 0) / (s - 1) + D ψ) := by
    convert (LSeriesHasSum_mul_vonMangoldt ψ hs).sub
      (LSeriesHasSum_mul_vonMangoldt (quadTwist ψ d) hs)
    rw [ite_eq_right (quadTwist_ne_one ψ d hd h_cop)]
    ring
  have h_total : LSeriesHasSum (∑ ψ : DirichletCharacter ℂ q, a ψ) s (1 / (s - 1) + ∑ ψ, D ψ) := by
    simpa [sum_add_distrib, ite_div] using LSeriesHasSum.sum (S := univ) fun ψ _ ↦ h_series ψ
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs.ne')
  rw [LSeries_congr (fun _ ↦ h_orth _), (h_total.smul (φ q : ℂ)⁻¹).LSeries_eq, logDerivMean]
  field

/-- For an odd prime `d` coprime to `q ≥ 1` and `re s > 2`, the Laplace transform of
`v ↦ R_q(e ^ v)` at `s - 1` is `(G_q(s) / s - re G_q(1)) / (s - 1)`. -/
lemma integral_primeRemainder (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ} (hs : 2 < s.re) :
    ∫ v : ℝ in Set.Ioi 0, primeRemainder d q (Real.exp v) * Complex.exp ((1 - s) * v) =
      (logDerivMean d q s / s - re (logDerivMean d q 1)) / (s - 1) := by
  -- Transform the four terms of `primeRemainder d q (exp v)`: two sums, `v` and a constant.
  have hs_one : 1 < s.re := by linarith
  let F (r : ℕ) (v : ℝ) : ℂ := lambdaKSum d q r (rexp v) * cexp ((1 - s) * v)
  let P (k : ℕ) (v : ℝ) : ℂ := v ^ k * cexp ((1 - s) * v)
  let c : ℂ := re (logDerivMean d q 1)
  have hF_val (r : ℕ) :
      s / (φ q * (s - 1)) + logDerivMean d q s = (s + r - 1) * ∫ v in Set.Ioi 0, F r v :=
    (LSeries_lambdaKResidueClass_eq_add_logDerivMean hd h_cop hs_one).symm.trans
      (LSeries_lambdaKResidueClass hs r)
  have hF_int (r : ℕ) : IntegrableOn (F r) (Set.Ioi 0) := integrableOn_laplace_of_abs_le
    (by fun_prop [lambdaKSum]) (fun v _ ↦ abs_lambdaKSum_exp_le d q r v) hs
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs_one.ne')
  have hs_ne : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hP_val (k : ℕ) : ∫ v in Set.Ioi 0, P k v = k ! / (s - 1) ^ (k + 1) := by
    simpa only [neg_sub] using laplace_pow (s := s - 1) (by simpa using hs_one) k
  have hP_int (k : ℕ) : IntegrableOn (P k) (Set.Ioi 0) :=
    -- The integral of a function that is not integrable is `0`.
    .of_integral_ne_zero (by simp [hP_val, k.factorial_ne_zero, hs_sub_ne])
  have h_split (v : ℝ) : primeRemainder d q (rexp v) * cexp ((1 - s) * v) =
      F 0 v - F 1 v - (φ q : ℂ)⁻¹ * P 1 v - c * P 0 v := by
    simp [F, P, c, primeRemainder, field]
  have h_integral : ∫ v : ℝ in Set.Ioi 0, primeRemainder d q (rexp v) * cexp ((1 - s) * v) =
      (∫ v in Set.Ioi 0, F 0 v) - (∫ v in Set.Ioi 0, F 1 v) -
        (φ q : ℂ)⁻¹ * (∫ v in Set.Ioi 0, P 1 v) - c * ∫ v in Set.Ioi 0, P 0 v := by
    -- `fun_prop` works with `Integrable` for the restricted measure.
    unfold IntegrableOn at hF_int hP_int
    simp (disch := fun_prop) only [h_split, integral_sub, integral_const_mul]
  -- The terms `r = 0` and `r = 1` are the Dirichlet series divided by `s - 1` and by `s`.
  have hF_zero : ∫ v in Set.Ioi 0, F 0 v =
      (s / (φ q * (s - 1)) + logDerivMean d q s) / (s - 1) := by simp [hF_val 0, hs_sub_ne]
  have hF_one : ∫ v in Set.Ioi 0, F 1 v = (s / (φ q * (s - 1)) + logDerivMean d q s) / s := by
    simp [hF_val 1, hs_ne]
  simp [h_integral, hF_zero, hF_one, hP_val, field]

/-- For an odd prime `d` coprime to `q ≥ 1`, the number `G_q(1)` is real, so it equals the constant
`re G_q(1)` subtracted in `primeRemainder d q`. Here `G_q = logDerivMean d q` is
`(∑_ψ (E_{ψ χ_K}' / E_{ψ χ_K} - E_ψ' / E_ψ) - 1) / φ(q)`, summed over the characters `ψ` mod `q`,
where `χ_K = (·/d)` is the Legendre symbol and `E_χ = entireL χ` is `L(s, χ)`, times `s - 1` if `χ`
is principal. -/
lemma ofReal_re_logDerivMean_one (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ((logDerivMean d q 1).re : ℂ) = logDerivMean d q 1 := by
  -- `F s = G_q(s) / s - c_q` is `s - 1` times the transform of a real function, so it is real on
  -- `(2, ∞)`, and then at `1` by analytic continuation.
  let F (s : ℂ) : ℂ := logDerivMean d q s / s - re (logDerivMean d q 1)
  have hF : AnalyticOnNhd ℂ F (ofReal '' Set.Ici 1) := by
    rintro _ ⟨x, hx : 1 ≤ x, rfl⟩
    exact ((analyticAt_logDerivMean_of_one_le_re d q (by simpa)).div analyticAt_id
      (ofReal_ne_zero.2 (by positivity))).sub analyticAt_const
  have h_real (x : ℝ) (hx : 2 < x) : (F x).im = 0 := by
    have h_eq : F x =
        (∫ v : ℝ in .Ioi 0, primeRemainder d q (rexp v) * cexp ((1 - x : ℂ) * v)) * (x - 1) := by
      rw [integral_primeRemainder hd h_cop (by simpa),
        div_mul_cancel₀ _ (mod_cast (by linarith : 0 < x - 1).ne')]
    rw [h_eq]
    norm_cast
  have h_im : Set.EqOn (fun x : ℝ ↦ (F x).im) 0 (.Ici 1) :=
    hF.im_ofReal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici
      (z₀ := 3) (by simp) ((lt_mem_nhds (by norm_num)).mono h_real)
  exact Complex.ext (ofReal_re _) (by simpa [F, eq_comm] using h_im Set.self_mem_Ici)

/-! ### The poles of the Laplace transform -/

/-- Let `d` be a prime, `q ≥ 1`, `χ_K = (·/d)` the Legendre symbol, `quadTwist ψ d = ψ χ_K`, and let
`E_χ = entireL χ` be `L(s, χ)`, times `s - 1` if `χ` is principal. The function
`G_q = logDerivMean d q`, that is `(∑_ψ (E_{ψ χ_K}' / E_{ψ χ_K} - E_ψ' / E_ψ) - 1) / φ(q)` summed
over the characters `ψ` mod `q`, has at most a simple pole at `ρ`. Its residue is the mean over `ψ`
of `ord_ρ E_{ψ χ_K} - ord_ρ E_ψ`. -/
lemma tendsto_sub_mul_logDerivMean (ρ : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * logDerivMean d q z) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entireL ψ) ρ : ℂ)) / φ q)) := by
  have h_term (ψ : DirichletCharacter ℂ q) : Tendsto
      (fun z : ℂ ↦ (z - ρ) * (logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z))
      (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entireL ψ) ρ)) := by
    simpa only [mul_sub] using
      (tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt (quadTwist ψ d) ρ).sub
        (tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt ψ ρ)
  have h_sub : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝[≠] ρ) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds
  have h_eq (z : ℂ) : (z - ρ) * logDerivMean d q z =
      (∑ ψ : DirichletCharacter ℂ q, (z - ρ) *
        (logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z) - (z - ρ)) / φ q := by
    simp [logDerivMean, ← mul_sum, field]
  simpa only [h_eq, sub_zero] using
    ((tendsto_finsetSum univ fun ψ _ ↦ h_term ψ).sub h_sub).div_const (φ q : ℂ)

/-- Let `d` be a prime, `q ≥ 1`, `χ_K = (·/d)` the Legendre symbol, `quadTwist ψ d = ψ χ_K`, and let
`E_χ = entireL χ` be `L(s, χ)`, times `s - 1` if `χ` is principal. At `ρ ≠ 0, 1` and for any
constant `κ`, the function `(G_q(z) / z - κ) / (z - 1)` has at most a simple pole, of residue `∑_ψ
(ord_ρ E_ψ - ord_ρ E_{ψ χ_K}) / (φ(q) ρ (1 - ρ))`. -/
lemma tendsto_logDerivMean_residue (κ : ℂ) {ρ : ℂ} (hρ₀ : ρ ≠ 0) (hρ₁ : ρ ≠ 1) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * ((logDerivMean d q z / z - κ) / (z - 1))) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) ρ - analyticOrderNatAt (entireL (quadTwist ψ d)) ρ : ℂ)) /
        φ q / (ρ * (1 - ρ)))) := by
  -- The pole is that of `G_q`, with residue `m`; it is divided by `z (z - 1)`.
  let m : ℂ := (∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
    analyticOrderNatAt (entireL ψ) ρ : ℂ)) / φ q
  have h_id : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] ρ) (𝓝 ρ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h_lim : Tendsto (fun z : ℂ ↦ ((z - ρ) * logDerivMean d q z / z - (z - ρ) * κ) / (z - 1))
      (𝓝[≠] ρ) (𝓝 ((m / ρ - (ρ - ρ) * κ) / (ρ - 1))) :=
    (((tendsto_sub_mul_logDerivMean ρ).div h_id hρ₀).sub ((h_id.sub_const ρ).mul_const κ)).div
      (h_id.sub_const 1) (sub_ne_zero.2 hρ₁)
  convert h_lim using 2 with z
  · ring
  · simp only [m, sum_sub_distrib]
    field [sub_ne_zero.2 hρ₁, sub_ne_zero.2 hρ₁.symm]

/-- **Poles.** Let `d ≡ 7 mod 8` be a prime coprime to `q ≥ 1`, `χ_K = (·/d)` the character of
`K = ℚ(√-d)`, and `R_q = primeRemainder d q`. The conclusion `IsPolar` says three things. The
function `v ↦ R_q(e ^ v)` is measurable. There is a constant `C` with `|R_q(e ^ v)| ≤ C e ^ v` for
`v ≥ 0`. The transform `∫₀^∞ R_q(e ^ v) e ^ ((1 - s) v) dv` continues from `re s > 2` to a
meromorphic function on `ℂ` with at most simple poles in `re s > 0` and the following residues
there. It has no pole at `1`, where the formula below is a division by zero, of value `0`. The
residue at `s ≠ 1` is `∑_ψ (ord_s E_ψ - ord_s E_{ψ χ_K}) / (φ(q) s (1 - s))`, summed over the
characters `ψ` mod `q`, where `quadTwist ψ d = ψ χ_K` and `E_χ = entireL χ` is `L(s, χ)`, times
`s - 1` if `χ` is principal. -/
lemma isPolar_primeRemainder (hd : d % 8 = 7) (h_cop : q.Coprime d) :
    IsPolar (fun v : ℝ ↦ primeRemainder d q (Real.exp v)) fun s : ℂ ↦
      (∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) s - analyticOrderNatAt (entireL (quadTwist ψ d)) s : ℂ)) /
        φ q / (s * (1 - s)) := by
  -- The continuation is `F s / (s - 1)` with `F s = G_q(s) / s - c_q`, which vanishes at `1`.
  have hd_ne : d ≠ 2 := by lia
  let c : ℝ := re (logDerivMean d q 1)
  let F (s : ℂ) : ℂ := logDerivMean d q s / s - c
  have h_meas : Measurable fun v : ℝ ↦ primeRemainder d q (rexp v) := by
    fun_prop [primeRemainder, lambdaKSum]
  have hG (ρ : ℂ) : MeromorphicAt (logDerivMean d q) ρ := by
    unfold logDerivMean
    refine (MeromorphicAt.sub ?_ analyticAt_const.meromorphicAt).div
      analyticAt_const.meromorphicAt
    apply MeromorphicAt.fun_sum
    intro ψ _
    exact (analyticAt_entireL (quadTwist ψ d) ρ).meromorphicAt.logDeriv.sub
      (analyticAt_entireL ψ ρ).meromorphicAt.logDeriv
  have h_mero : Meromorphic fun s : ℂ ↦ F s / (s - 1) := by
    intro ρ
    exact (((hG ρ).div analyticAt_id.meromorphicAt).sub analyticAt_const.meromorphicAt).div
      (analyticAt_id.sub analyticAt_const).meromorphicAt
  have h_transform (s : ℂ) (hs : 2 < s.re) : F s / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, primeRemainder d q (rexp v) * cexp ((1 - s) * v) :=
    (integral_primeRemainder hd_ne h_cop hs).symm
  have h_growth (v : ℝ) (hv : 0 ≤ v) : |primeRemainder d q (rexp v)| ≤ (|c| + 5) * rexp v :=
    abs_primeRemainder_exp_le d q hv
  refine ⟨h_meas, |c| + 5, fun s ↦ F s / (s - 1), h_mero, h_growth, h_transform, fun ρ hρ ↦ ?_⟩
  obtain rfl | hρ₁ := eq_or_ne ρ 1
  · have hF : AnalyticAt ℂ F 1 := ((analyticAt_logDerivMean_of_one_le_re d q one_re.ge).div
      analyticAt_id one_ne_zero).sub analyticAt_const
    have hF_one : F 1 = 0 := by simp [F, c, ofReal_re_logDerivMean_one hd_ne h_cop]
    have h_lim : Tendsto F (𝓝[≠] 1) (𝓝 0) := by
      simpa [hF_one] using hF.continuousAt.continuousWithinAt.tendsto
    simp only [sub_self, mul_zero, div_zero]
    exact h_lim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
      (mul_div_cancel₀ (F z) (sub_ne_zero.2 hz)).symm)
  · exact tendsto_logDerivMean_residue c (ne_zero_of_re_pos hρ) hρ₁

end New

end

end

section

/-!
# The one-sided criterion for a zero-free half-plane

`New.LFunction_ne_zero_of_primeRemainder_le`: an eventual upper bound `R_q(x) ≤ x ^ (β - 1)` for the
remainder of a sum over prime powers `≡ 1` mod `q` with weights depending on a prime `d`, for all
`d` of a suitable class, excludes zeros `s ≠ 1` of the `L(s, ψ)`, `ψ` mod `q`, in `re s > β`.

Notions from other files:
* `primeRemainder d q x`: the remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`,
  where `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q` and `0` otherwise, and `c_q` is a constant.
* `entireL ψ`: the entire function `L(s, ψ)`, times `s - 1` if `ψ` is principal.
* `quadTwist ψ d`: the product of `ψ` and the Legendre symbol `(·/d)`.
* `IsPolar E r`: the transform `∫₀^∞ E(v) e^{(1-s)v} dv` continues meromorphically, with at most
  simple poles in `re s > 0` and residues `r`.

## Relation to the literature

The hypotheses concern only the remainders, for all primes `d` of the class, and not the real zeros
of the `L(s, ψ)`. In the literature: a one-sided bound for a weighted sum over primes `≡ 1` modulo
`q` gives a zero-free half-plane if there are no real zeros. Related work: M. Suzuki, On variants of
Chebyshev's conjecture, arXiv 2411.07436, 2024; Montgomery–Vaughan, Multiplicative Number Theory I,
§15.1–15.2, 2007; Landau, Über einen Satz von Tschebyschef, 1905.
-/

open Complex Filter Nat Real Set MeasureTheory Topology

/-- **One-sided criterion.** Let `q₀` be a positive multiple of `8`, let `d₀ ≡ 7` mod `8` be prime
to `q₀`, and let `β > 1/2`. Suppose that for each prime `d ≡ d₀` mod `q₀` the remainder
`primeRemainder d q₀ x = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q₀) - c` is at most `x ^ (β - 1)`
for all large `x`; here `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q₀` and `0` otherwise, and `c` is
the constant for which the remainder tends to `0`. Then `L(ρ, ψ) ≠ 0` for every character `ψ` modulo
`q₀` and every `ρ ≠ 1` with `re ρ > β`. -/
theorem New.LFunction_ne_zero_of_primeRemainder_le {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ}
    (hd₀_mod : d₀ % 8 = 7) (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (h_bound : ∀ d : Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
      ∀ᶠ x : ℝ in atTop, primeRemainder d q₀ x ≤ x ^ (β - 1))
    (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    ψ.LFunction ρ ≠ 0 := by
  -- Choose `d` with no twisted zero in `β ≤ re s`, `|im s| ≤ |im ρ|`. There the residue `r s` of
  -- the transform of the remainder (`IsPolar`) is `n(s) / (φ(q₀) s (1 - s))`, with `n(s)` the sum
  -- of the orders at `s` of the `entireL χ` (`L(s, χ)`, times `s - 1` for principal `χ`), `χ` mod
  -- `q₀`. It is `≥ 0` at real `x > β`, so `0` at `ρ` by Landau's lemma.
  have h_mod (d : Primes) (hd : ((d : ℕ) : ZMod q₀) = d₀) : (d : ℕ) ≡ d₀ [MOD q₀] :=
    (ZMod.natCast_eq_natCast_iff d d₀ q₀).1 hd
  have h_class (d : Primes) (hd : ((d : ℕ) : ZMod q₀) = d₀) : (d : ℕ) % 8 = 7 ∧ q₀.Coprime d := by
    have h_mod_eight : (d : ℕ) % 8 = d₀ % 8 := (h_mod d hd).of_dvd hq₀
    exact ⟨h_mod_eight.trans hd₀_mod, Coprime.symm ((h_mod d hd).gcd_eq.trans hd₀_cop)⟩
  obtain ⟨d, hd, h_twist⟩ : ∃ d : Primes, ((d : ℕ) : ZMod q₀) = d₀ ∧
      ∀ (χ : DirichletCharacter ℂ q₀) (s : ℂ),
        β ≤ re s → |im s| ≤ |ρ.im| → entireL (quadTwist χ d) s ≠ 0 :=
    exists_entireL_quadTwist_ne_zero |ρ.im| hβ ((ZMod.isUnit_iff_coprime d₀ q₀).2 hd₀_cop) h_class
  obtain ⟨hd_mod, hd_cop⟩ := h_class d hd
  let n (s : ℂ) : ℕ := ∑ χ : DirichletCharacter ℂ q₀, analyticOrderNatAt (entireL χ) s
  obtain ⟨r, h_polar, hr⟩ : ∃ r : ℂ → ℂ, IsPolar (fun v : ℝ ↦ primeRemainder d q₀ v.exp) r ∧
      ∀ s : ℂ, β < s.re → |s.im| ≤ |ρ.im| → r s = n s / φ q₀ / (s * (1 - s)) := by
    refine ⟨_, isPolar_primeRemainder hd_mod hd_cop, fun s h_re h_im ↦ ?_⟩
    have h_twist_order (χ : DirichletCharacter ℂ q₀) :
        analyticOrderNatAt (entireL (quadTwist χ d)) s = 0 :=
      (analyticOrderNatAt_entireL_eq_zero_iff (quadTwist χ d) s).2 (h_twist χ s h_re.le h_im)
    simp [n, h_twist_order]
  -- `x (1 - x) ≥ 0` for `0 ≤ x ≤ 1`, and there is no zero at `x ≥ 1`.
  have h_nonneg (x : ℝ) (hx : β < x) : 0 ≤ (r x).re := by
    have h_real : r x = (n x / φ q₀ / (x * (1 - x)) : ℝ) := by simpa using hr x hx (by simp)
    rw [h_real, ofReal_re]
    obtain hx_le | hx_ge : x ≤ 1 ∨ 1 ≤ x := le_total x 1
    · have h_denom : 0 ≤ x * (1 - x) := mul_nonneg (by linarith) (sub_nonneg.2 hx_le)
      positivity
    · have hn : n x = 0 := Finset.sum_eq_zero fun χ _ ↦
        (analyticOrderNatAt_entireL_eq_zero_iff χ x).2 (entireL_ne_zero χ hx_ge)
      simp [hn]
  have h_exp : ∀ᶠ v : ℝ in atTop, primeRemainder d q₀ v.exp ≤ Real.exp ((β - 1) * v) := by
    filter_upwards [tendsto_exp_atTop.eventually (h_bound d (h_mod d hd))] with v hv
    rwa [mul_comm, exp_mul]
  have h_landau : r ρ = 0 := h_polar.landau (by linarith) h_nonneg h_exp hρ_re
  have hρ_ne_zero : ρ ≠ 0 := ne_zero_of_re_pos (by linarith)
  rw [hr ρ hρ_re le_rfl] at h_landau
  have h_count : n ρ = 0 := by
    simpa [hρ_ne_zero, sub_ne_zero.2 hρ_ne.symm, NeZero.ne] using h_landau
  have h_entire : entireL ψ ρ ≠ 0 := (analyticOrderNatAt_entireL_eq_zero_iff ψ ρ).1
    (Finset.sum_eq_zero_iff.1 h_count ψ (Finset.mem_univ ψ))
  -- Away from `s = 1`, `entireL ψ` is `L(s, ψ)` or `(s - 1) L(s, ψ)`.
  rw [entireL] at h_entire
  split_ifs at h_entire with hψ
  · subst hψ
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ_ne] at h_entire
    exact right_ne_zero_of_mul h_entire
  · exact h_entire

end

open scoped BigOperators

theorem pmLinnikShortResidue (q : ℕ) [NeZero q] :
    8 ∣ 18480 * q ∧ Nat.mod (9240 * q - 1) 8 = 7 ∧
      (9240 * q - 1).Coprime (18480 * q) ∧
      ((9240 * q - 1 : ℕ) : ZMod (18480 * q)) = 9240 * (q : ZMod (18480 * q)) - 1 := by
  have hq : q ≠ 0 := NeZero.ne q
  have hu : 1 ≤ 9240 * q := by omega
  have hplus : (9240 * q - 1) + 1 = 9240 * q := Nat.sub_add_cancel hu
  have hm : 9240 * q - 1 = 8 * (1155*q-1) + 7 := by omega
  refine ⟨⟨2310*q, by ring⟩, ?_, ?_, ?_⟩
  · change (9240*q-1) % 8 = 7
    rw [hm, Nat.add_mod]
    simp
  · unfold Nat.Coprime
    let g := (9240*q-1).gcd (18480*q)
    have hleft : g ∣ 9240*q-1 := Nat.gcd_dvd_left _ _
    have hright : g ∣ 18480*q := Nat.gcd_dvd_right _ _
    have htwo : g ∣ 2 := by
      have hh := Nat.dvd_sub hright (dvd_mul_of_dvd_right hleft 2)
      rwa [show 18480*q - 2*(9240*q-1) = 2 by omega] at hh
    have hodd : g ∣ 1 := by
      have hh := Nat.dvd_sub hleft (dvd_mul_of_dvd_left htwo (4620*q-1))
      rwa [show 9240*q-1 - 2*(4620*q-1) = 1 by omega] at hh
    exact Nat.dvd_one.mp hodd
  · have h := congrArg (fun n : ℕ => (n : ZMod (18480 * q))) hplus
    push_cast at h
    exact eq_sub_of_add_eq h

theorem pmLinnikNormalizeWeights (s : Finset ℕ) (h0 : 0 ∉ s) (weight : ℕ → ℝ) (x : ℝ) :
    (∑ n ∈ s, weight n * (1 / (n : ℝ) - 1 / x)) =
      (∑ n ∈ s, weight n / (n : ℝ) * (n : ℝ) ^ 0) / x ^ 0 -
        (∑ n ∈ s, weight n / (n : ℝ) * (n : ℝ) ^ 1) / x ^ 1
    := by
  simp only [pow_zero, pow_one, mul_one, div_one, mul_sub, mul_one_div, Finset.sum_sub_distrib,
    Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hz : n ≠ 0 := fun e => h0 (e ▸ hn)
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hz
  rw [div_mul_cancel₀ _ hnz]

open scoped BigOperators
open ArithmeticFunction Filter Nat Complex

theorem pmLinnikOfficialShortEvenPrimeCriterion :
(∀ (q : ℕ) [NeZero q] (β : ℝ), 1 / 2 < β → β < 1 →
  (∀ (d : ℕ) (hd : d.Prime), (d : ZMod (18480 * q)) = 9240 * (q : ZMod (18480 * q)) - 1 →
    let M := 18480 * q
    letI : NeZero M := by unfold M; infer_instance
    letI : Fact d.Prime := ⟨hd⟩
    let κ : DirichletCharacter ℤ d := quadraticChar _
    let twist : DirichletCharacter ℂ M → DirichletCharacter ℂ (M * d) :=
      fun ξ => ξ.changeLevel ⟨d, rfl⟩ * .changeLevel (dvd_mul_left d M)
        (κ.ringHomComp (algebraMap ℤ ℂ))
    let E := fun (n : ℕ) [NeZero n] (ξ : DirichletCharacter ℂ n) =>
      if ξ = 1 then DirichletCharacter.LFunctionTrivChar₁ n else ξ.LFunction
    let C : ℂ := ((∑ ξ : DirichletCharacter ℂ M,
      (logDeriv (E (M*d) (twist ξ)) 1 - logDeriv (E M ξ) 1)) - 1) / Nat.totient M
    ∀ᶠ x : ℝ in Filter.atTop,
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (if (k : ZMod M) = 1 then
        ArithmeticFunction.vonMangoldt k * (1 - (κ k : ℝ)) else 0) * (1 / (k : ℝ) - 1 / x))
        - Real.log x / Nat.totient M - C.re ≤ x ^ (β - 1)) →
  ∀ (χ : DirichletCharacter ℂ (18480 * q)) (s : ℂ), β < s.re → s.re < 1 → χ.LFunction s ≠ 0) := by
  classical
  intro q hq β hβ hβone h χ z hzβ hzone
  obtain ⟨h8,h7,hcop,hcast⟩ := pmLinnikShortResidue q
  have hzne : z ≠ 1 := by
    intro he
    subst z
    simp at hzone
  refine New.LFunction_ne_zero_of_primeRemainder_le (q₀ := 18480*q)
    h8 (d₀ := 9240*q-1) h7 hcop hβ ?_ χ hzne hzβ
  intro d hd
  have hdcast : ((d : ℕ) : ZMod (18480*q)) = 9240 * (q : ZMod (18480*q)) - 1 :=
    ((ZMod.natCast_eq_natCast_iff (d : ℕ) (9240*q-1) (18480*q)).2 hd).trans hcast
  let M := 18480*q
  have hh := h (d : ℕ) d.prop hdcast
  filter_upwards [hh] with x hx
  have hw (k : ℕ) :
      New.lambdaKResidueClass (d : ℕ) M k =
      (if (k : ZMod M) = 1 then
        ArithmeticFunction.vonMangoldt k * (1 - (quadraticChar (ZMod (d : ℕ)) k : ℝ)) else 0) := by
    by_cases hk : (k : ZMod M) = 1 <;>
      simp [New.lambdaKResidueClass, New.chiK, ArithmeticFunction.vonMangoldt.residueClass, hk]
  simp only [New.primeRemainder, New.lambdaKSum]
  rw [← pmLinnikNormalizeWeights (Finset.Icc 1 ⌊x⌋₊)
    (by simp) (New.lambdaKResidueClass (d : ℕ) M) x]
  simp only [hw, M, New.logDerivMean, New.entireL, New.quadTwist, New.chiK]
  convert hx using 4
  rfl

#print axioms pmLinnikOfficialShortEvenPrimeCriterion
end
