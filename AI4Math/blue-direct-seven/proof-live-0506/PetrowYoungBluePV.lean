import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.Bounds
import PetrowYoungBlueShift
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
open Finset
open scoped Classical ZMod
namespace PetrowYoungPV
noncomputable section

private lemma phase_norm {q:ℕ} [NeZero q] (k : ZMod q) : ‖ZMod.stdAddChar k‖=1 := by
  rw [ZMod.stdAddChar_apply,Circle.norm_coe]

/-- Geometric series bound independent of the length and the interval shift. -/
theorem kernel_bound {q:ℕ} [NeZero q] (N k : ZMod q) (hk:k≠0) (H:ℕ) :
    ‖∑ j ∈ range H, ZMod.stdAddChar (k*(N+(j:ZMod q)))‖ ≤ 2/‖ZMod.stdAddChar k - 1‖ := by
  have hz : ZMod.stdAddChar k ≠ 1 := fun h => hk <| ZMod.injective_stdAddChar <|
    h.trans (ZMod.stdAddChar.map_zero_eq_one).symm
  have eq : (∑ j ∈ range H, ZMod.stdAddChar (k*(N+(j:ZMod q)))) =
      ZMod.stdAddChar (k*N) * ∑ j ∈ range H, ZMod.stdAddChar k ^ j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_add,AddChar.map_add_eq_mul]
    congr 1
    simpa [nsmul_eq_mul,mul_comm] using ZMod.stdAddChar.map_nsmul_eq_pow j k
  rw [eq,norm_mul,phase_norm,one_mul,geom_sum_eq hz,norm_div]
  gcongr
  calc
    _ ≤ ‖ZMod.stdAddChar k ^ H‖ + ‖(1:ℂ)‖ := norm_sub_le .. 
    _ = _ := by norm_num [norm_pow,phase_norm]

/-- Euler chord estimate, with the actual val representative on the positive
half of the finite circle. -/
theorem chord_lower {q:ℕ} [NeZero q] (k : ZMod q) (hk : 2*k.val≤q) :
    4*(k.val:ℝ)/q ≤ ‖ZMod.stdAddChar k-1‖ := by
  let x : ℝ := Real.pi * k.val/q
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hx : 0≤x := by dsimp [x]; positivity
  have hx' : x ≤ Real.pi/2 := by
    dsimp [x]; rw [div_le_iff₀ hq]
    have hk' : 2*(k.val:ℝ)≤q := by exact_mod_cast hk
    nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left hk' Real.pi_pos.le]
  have he : ZMod.stdAddChar k = Complex.exp (Complex.I * (2*x:ℝ)) := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    congr 1
    dsimp [x];push_cast;ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2*x)/2=x by ring,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])))]
  have hb := Real.mul_le_sin hx hx'
  calc
    _ = 2*(2/Real.pi*x) := by dsimp [x];field_simp [Real.pi_ne_zero];ring
    _ ≤ _ := by linarith


private lemma chord_neg {q:ℕ} [NeZero q] (k:ZMod q) :
    ‖ZMod.stdAddChar (-k)-1‖=‖ZMod.stdAddChar k-1‖ := by
  let z := ZMod.stdAddChar k
  have h₁ : ‖z‖=1 := phase_norm k
  have h₀ : z≠0 := fun e => by simp [e] at h₁
  rw [AddChar.map_neg_eq_inv]
  change ‖z⁻¹-1‖=‖z-1‖
  rw [show z⁻¹-1=(1-z)/z by field_simp]
  rw [norm_div,h₁,div_one,norm_sub_rev]

private lemma two_over_chord {q:ℕ} [NeZero q] (k:ZMod q) (hk:k≠0) (hs:2*k.val≤q) :
    2/‖ZMod.stdAddChar k-1‖ ≤ (q:ℝ)/2*(k.val:ℝ)⁻¹ := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hkv : 0<k.val := Nat.pos_of_ne_zero fun e => hk (ZMod.val_injective _ (by simpa using e))
  have hv : (0:ℝ)<k.val := by exact_mod_cast hkv
  have hl := chord_lower k hs
  calc
    _ ≤ 2/(4*(k.val:ℝ)/q) := by gcongr
    _ = _ := by field_simp <;> norm_num

private lemma kernel_pair {q:ℕ} [NeZero q] (N k:ZMod q) (hk:k≠0) (H:ℕ) :
    ‖∑ j ∈ range H, ZMod.stdAddChar (k*(N+(j:ZMod q)))‖ ≤
      (q:ℝ)/2*((k.val:ℝ)⁻¹+((-k).val:ℝ)⁻¹) := by
  apply (kernel_bound N k hk H).trans
  rw [mul_add]
  by_cases h : 2*k.val≤q
  · exact (two_over_chord k hk h).trans (le_add_of_nonneg_right (by positivity))
  · haveI : NeZero k := ⟨hk⟩
    have hn : 2*(-k).val≤q := by rw [ZMod.val_neg_of_ne_zero];have := ZMod.val_lt k;omega
    rw [← chord_neg k]
    exact (two_over_chord (-k) (neg_ne_zero.mpr hk) hn).trans (le_add_of_nonneg_left (by positivity))

private lemma harmonic_val {q:ℕ} [NeZero q] :
    (∑ k : ZMod q, (k.val:ℝ)⁻¹) ≤ 1+Real.log q := by
  classical
  let V := (univ:Finset (ZMod q)).image ZMod.val
  have hs : V ⊆ insert 0 (Icc 1 q) := by
    intro n hn
    obtain ⟨k,_,rfl⟩ := mem_image.mp hn
    by_cases h : k.val=0
    · simp [h]
    · exact mem_insert_of_mem (mem_Icc.mpr ⟨Nat.pos_of_ne_zero h,(ZMod.val_lt k).le⟩)
  calc
    _ = ∑ j ∈ V, (j:ℝ)⁻¹ := by
      symm
      exact sum_image (f:=fun j:ℕ => (j:ℝ)⁻¹) (fun x _ y _ xy => ZMod.val_injective _ xy)
    _ ≤ ∑ j ∈ insert 0 (Icc 1 q), (j:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)
    _ = (harmonic q:ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := harmonic_le_one_add_log q

/-- L¹ norm of the nonzero-frequency interval Fourier kernel. -/
theorem kernel_l1 {q:ℕ} [NeZero q] (N:ZMod q) (H:ℕ) :
    (∑ k ∈ (univ:Finset (ZMod q)).erase 0, ‖∑ j ∈ range H, ZMod.stdAddChar (k*(N+(j:ZMod q)))‖) ≤
      (q:ℝ)*(1+Real.log q) := by
  classical
  let f (k:ZMod q) := (k.val:ℝ)⁻¹
  have negsum : (∑ k : ZMod q, f (-k)) = ∑ k : ZMod q, f k := by
    exact Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ (fun _ => rfl)
  calc
    _ ≤ ∑ k ∈ (univ:Finset (ZMod q)).erase 0, (q:ℝ)/2*(f k+f (-k)) := by
      apply sum_le_sum
      intro k hk
      exact kernel_pair N k (mem_erase.mp hk).1 H
    _ ≤ ∑ k : ZMod q, (q:ℝ)/2*(f k+f (-k)) := sum_le_sum_of_subset_of_nonneg
      (erase_subset ..) (by intros;dsimp [f];positivity)
    _ = (q:ℝ)*(∑ k : ZMod q, f k) := by rw [←mul_sum,sum_add_distrib,negsum];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left harmonic_val (by positivity)


open PetrowYoungInterval in
/-- Pólya–Vinogradov, uniform in both endpoints and every primitive modulus.
In particular this discharges the entire primitive r=1 endpoint of Burgess. -/
theorem primitive_polya_vinogradov {q:ℕ} [NeZero q] (hq:1<q) (χ : DirichletCharacter ℂ q)
    (hc:χ.IsPrimitive) (N:ZMod q) (H:ℕ) :
    ‖win χ N H‖ ≤ Real.sqrt q*(1+Real.log q) := by
  classical
  haveI : Fact (1<q) := ⟨hq⟩
  let D := ZMod.dft (χ : ZMod q → ℂ)
  let K (k:ZMod q) := ∑ i ∈ range H, ZMod.stdAddChar (k*(N+(i:ZMod q)))
  have hq' : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hqc : (q:ℂ)≠0 := by exact_mod_cast (NeZero.ne q)
  have hinv (x:ZMod q) : (q:ℂ)*χ x = ∑ k, ZMod.stdAddChar (k*x)*D k := by
    have h := congrFun (ZMod.dft.symm_apply_apply (χ : ZMod q → ℂ)) x
    rw [ZMod.invDFT_apply] at h
    simp only [smul_eq_mul] at h
    rw [←h,←mul_assoc,mul_inv_cancel₀ hqc,one_mul]
  have hD (k:ZMod q) : ‖D k‖≤Real.sqrt q := by
    dsimp [D]
    rw [hc.fourierTransform_eq_inv_mul_gaussSum,norm_mul,χ.norm_gaussSum_stdAddChar hc]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (χ⁻¹.norm_le_one _)
  have hD0 : D 0=0 := by
    dsimp [D];rw [hc.fourierTransform_eq_inv_mul_gaussSum,neg_zero]
    rw [(χ⁻¹).map_nonunit (not_isUnit_zero),zero_mul]
  have hex : (q:ℂ)*win χ N H = ∑ k ∈ (univ:Finset (ZMod q)).erase 0, D k*K k := by
    unfold win
    rw [mul_sum]
    simp_rw [hinv]
    rw [sum_comm]
    rw [sum_erase (f:=fun k : ZMod q => D k * K k) univ (show D 0*K 0=0 by simp [hD0]) ]
    apply sum_congr rfl
    intro k _
    dsimp [K];rw [mul_sum];apply sum_congr rfl;intro i _;ring
  apply (mul_le_mul_iff_right₀ hq').mp
  calc
    _ = ‖(q:ℂ)*win χ N H‖ := by rw [norm_mul,Complex.norm_natCast]
    _ ≤ ∑ k ∈ (univ:Finset (ZMod q)).erase 0, ‖D k*K k‖ := by rw [hex];apply norm_sum_le
    _ ≤ ∑ k ∈ (univ:Finset (ZMod q)).erase 0, Real.sqrt q * ‖K k‖ := by
      apply sum_le_sum;intro k _;rw [norm_mul];gcongr;exact hD k
    _ = Real.sqrt q * ∑ k ∈ (univ:Finset (ZMod q)).erase 0, ‖K k‖ := (mul_sum ..).symm
    _ ≤ Real.sqrt q * (q*(1+Real.log q)) := mul_le_mul_of_nonneg_left (kernel_l1 N H) (Real.sqrt_nonneg _)
    _ = _ := by ring

end
end PetrowYoungPV
#print axioms PetrowYoungPV.kernel_bound
#print axioms PetrowYoungPV.chord_lower

#print axioms PetrowYoungPV.kernel_l1

#print axioms PetrowYoungPV.primitive_polya_vinogradov
