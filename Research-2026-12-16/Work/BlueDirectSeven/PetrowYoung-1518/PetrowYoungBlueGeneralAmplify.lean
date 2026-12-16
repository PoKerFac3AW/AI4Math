import PetrowYoungBlueOddComplete
import PetrowYoungBlueCompositeTools
open Finset Polynomial PetrowYoungParameters PetrowYoungInterval PetrowYoungCollision PetrowYoungMoment PetrowYoungOptimize PetrowYoungAmplification PetrowYoungAverage PetrowYoungDensity PetrowYoungLocal
open scoped Classical ComplexConjugate
namespace PetrowYoungGeneral
noncomputable section
set_option maxHeartbeats 760000
private lemma inv_val_eq_conj {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (u : ZMod n) :
    (χ u)⁻¹ = conj (χ u) := by
  by_cases h : IsUnit u
  · obtain ⟨a,rfl⟩ := h
    exact Complex.inv_eq_conj (χ.unit_norm_eq_one a)
  · simp [χ.map_nonunit h]

def sh {p B : ℕ} (i : Fin B) : ZMod p := i.val
def corrQ {p r B : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p)
    (v : Positions r → Fin B) : ℂ :=
  ∑ x : ZMod p, χ ((shiftedProd (fun i : Fin r => sh (p:=p) (v (.inl i)))).eval x) /
    χ ((shiftedProd (fun i : Fin r => sh (p:=p) (v (.inr i)))).eval x)

lemma trivialQ {r p B : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p)
    (v : Positions r → Fin B) : ‖corrQ χ v‖ ≤ (p:ℝ) := by
  have ratio (A D : ZMod p) : ‖χ A / χ D‖ ≤ 1 := by
    by_cases h : IsUnit D
    · obtain ⟨u,rfl⟩ := h
      rw [norm_div,χ.unit_norm_eq_one,div_one]
      exact χ.norm_le_one _
    · simp [χ.map_nonunit h]
  unfold corrQ
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x : ZMod p, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      exact ratio _ _
    _ = _ := by simp [ZMod.card]

private theorem expand_norm {r B : ℕ} (f : Fin B → ℂ) :
    ((‖∑ j, f j‖^(2*r) : ℝ) : ℂ) =
    ∑ v : Positions r → Fin B, (∏ i : Fin r, f (v (.inl i))) *
      ∏ i : Fin r, conj (f (v (.inr i))) := by
  classical
  let F : Positions r → Fin B → ℂ := Sum.elim (fun _ => f) (fun _ j => conj (f j))
  calc
    _ = ((∑ j, f j) * conj (∑ j, f j))^r := by
      rw [Complex.mul_conj',Complex.ofReal_pow,pow_mul]
    _ = ∏ i : Positions r, ∑ j, F i j := by
      rw [Fintype.prod_sum_type]
      simp [F,map_sum,mul_pow]
    _ = _ := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro v _
      rw [Fintype.prod_sum_type]
      rfl

private lemma shifted_eval {n r : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (v : Fin r → ZMod n) (x : ZMod n) :
    χ ((shiftedProd v).eval x) = ∏ i, χ (x-v i) := by
  simp [shiftedProd,Polynomial.eval_prod,map_prod]

/-- Complete 2r-th moment of shifted primitive character sums modulo p².
The main root-cancellation term and the exceptional term are both explicit. -/
theorem momentQ {r p B : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) :
    (∑ x : ZMod p, ‖∑ j : Fin B, χ (x-sh (p:=p) j)‖^(2*r)) ≤
      ∑ v : Positions r → Fin B, ‖corrQ χ v‖ := by
  classical
  let M := ∑ x : ZMod p, ‖∑ j : Fin B, χ (x-sh (p:=p) j)‖^(2*r)
  have M0 : 0 ≤ M := sum_nonneg fun x _ => pow_nonneg (norm_nonneg _) _
  have h : (M : ℂ) = ∑ v : Positions r → Fin B, corrQ χ v := by
    dsimp [M]
    push_cast
    simp_rw [← Complex.ofReal_pow, expand_norm]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro v _
    unfold corrQ
    apply sum_congr rfl
    intro x _
    rw [shifted_eval,shifted_eval,div_eq_mul_inv]
    congr 1
    simp_rw [← inv_val_eq_conj]
    simp
  calc
    M = ‖(M:ℂ)‖ := (Complex.norm_of_nonneg M0).symm
    _ = _ := congrArg (fun z : ℂ => ‖z‖) h
    _ ≤ _ := norm_sum_le _ _

theorem amplifiedQ {H p A B r:ℕ} [NeZero p]
    (U : Finset ℕ) (N : ZMod p) (hr : 0<r)
    (hU : U ⊆ Icc 1 A) (hu : ∀ a∈U, a.Coprime p) (hsize : A*H≤p)
    (χ : DirichletCharacter ℂ p) {M:ℝ}
    (hM : (∑ x:ZMod p, ‖∑ j:Fin B,χ (x-sh (p:=p) j)‖^(2*r))≤M) :
    ‖∑ a ∈ U, ∑ i : Fin H, ∑ j : Fin B, χ ((N+(i.val:ZMod p))-(a:ZMod p)*sh (p:=p) j)‖^(2*r) ≤
    ((U.card:ℝ)*H)^(2*(r-1)) *
    (6*(H+A : ℕ)*(∑ a∈U, a.divisors.card) : ℕ) *
    M := by
  classical
  let s := U ×ˢ (univ:Finset (Fin H))
  let φ (t:ℕ × Fin H) : ZMod p := (t.1:ZMod p)⁻¹*(N+t.2.val)
  let F (x:ZMod p) : ℝ := ‖∑ j : Fin B, χ (x-sh (p:=p) j)‖
  let Y (t:ℕ × Fin H) := ∑ j : Fin B, χ (N+t.2.val-(t.1:ZMod p)*sh (p:=p) j)
  have hF (x) : 0≤ F x := norm_nonneg _
  have hs : ‖∑ t ∈ s, Y t‖ ≤ ∑ t ∈ s, F (φ t) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro t ht
    have hu' := (ZMod.isUnit_iff_coprime t.1 p).2 <| hu _ (mem_product.mp ht).1
    have he : Y t = χ (t.1:ZMod p)*∑ j : Fin B, χ (φ t-sh (p:=p) j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← map_mul]
      dsimp [φ]
      rw [mul_sub,← mul_assoc,ZMod.mul_inv_of_unit _ hu',one_mul]
    rw [he,norm_mul]
    obtain ⟨u,huu⟩ := hu'
    rw [← huu,χ.unit_norm_eq_one,one_mul]
  have hE : ∑ x, (mult s φ x:ℝ)^2 ≤ (6*(H+A)*(∑ a∈U, a.divisors.card):ℕ) := by
    exact_mod_cast interval_energy U N hU hu hsize
  have ht := (pow_le_pow_left₀ (norm_nonneg _) hs (2*r)).trans (weighted_amplify s φ F hF hr)
  have hs' : (s.card:ℝ)=(U.card:ℝ)*H := by simp [s,card_product]
  rw [hs'] at ht
  have w0 : 0 ≤ ((U.card:ℝ)*H)^(2*(r-1)) := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  have e0 : (0:ℝ) ≤ ((6*(H+A)*(∑ a∈U, a.divisors.card):ℕ):ℝ) := Nat.cast_nonneg _
  have mom0 : 0 ≤ ∑ x, F x ^ (2*r) := Finset.sum_nonneg fun x _ => pow_nonneg (hF x) _
  have hS := mul_le_mul (mul_le_mul_of_nonneg_left hE w0) hM mom0 (mul_nonneg w0 e0)
  simpa only [s,Y,sum_product] using ht.trans hS

lemma avg_eq_general {p H B:ℕ} (χ:DirichletCharacter ℂ p) (N:ZMod p) (U:Finset ℕ) :
    avg χ N U B H =
    ∑ a∈U, ∑ i:Fin H, ∑ j:Fin B, χ ((N+(i.val:ZMod p))-(a:ZMod p)*sh (p:=p) j) := by
  classical
  simp only [avg,sum_product,win]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ => ∑ j:Fin B, χ (N-((a*j.val:ℕ):ZMod p)+(i:ZMod p))) H]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  simp only [sh,Nat.cast_mul];ring
end
end PetrowYoungGeneral
#print axioms PetrowYoungGeneral.amplifiedQ
#print axioms PetrowYoungGeneral.momentQ
