import PetrowYoungBlueLocal
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset Function Polynomial
open scoped Classical
namespace PetrowYoungMoment
noncomputable section
abbrev Positions (r : ℕ) := Fin r ⊕ Fin r
/-- An exceptional tuple has no solitary (multiplicity one) shift. -/
def exceptional {r B : ℕ} (v : Positions r → Fin B) : Prop :=
  ∀ i, ∃ j, i ≠ j ∧ v i = v j

private lemma image_card_le {r B : ℕ} (v : Positions r → Fin B) (hv : exceptional v) :
    (Finset.univ.image v).card ≤ r := by
  classical
  let I := Finset.univ.image v
  have htwo (b : Fin B) (hb : b ∈ I) : 2 ≤ (Finset.univ.filter (fun i => v i=b)).card := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j,hn,he⟩ := hv i
    exact Finset.one_lt_card.mpr ⟨i,by simp,j,by simp [he],hn⟩
  have ht : ∑ b ∈ I, (Finset.univ.filter (fun i => v i=b)).card = 2*r := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp [I,Positions,two_mul]
  have hc : I.card*2 ≤ 2*r := by
    calc
      _ = ∑ _b ∈ I, (2:ℕ) := by simp
      _ ≤ _ := (Finset.sum_le_sum htwo).trans_eq ht
  change I.card ≤ r
  omega

/-- All tuples without a solitary mark are encoded by r values and a choice of
one of r labels for each of the 2r positions. This counts all collision patterns;
it does not assume that the two lists may merely be matched by a permutation. -/
theorem exceptional_count (r B : ℕ) (hr : 0 < r) :
    (Finset.univ.filter (fun v : Positions r → Fin B => exceptional v)).card ≤
      r^(2*r)*B^r := by
  classical
  let decode := fun (c : (Positions r → Fin r) × (Fin r → Fin B)) (i : Positions r) => c.2 (c.1 i)
  have hsub : Finset.univ.filter (fun v : Positions r → Fin B => exceptional v) ⊆
      Finset.univ.image decode := by
    intro v hv
    have hexc := (Finset.mem_filter.mp hv).2
    let I := Finset.univ.image v
    have hcard : Fintype.card I ≤ Fintype.card (Fin r) := by simpa only [Fintype.card_coe,Fintype.card_fin,I] using image_card_le v hexc
    obtain ⟨e : I ↪ Fin r⟩ := Function.Embedding.nonempty_of_card_le hcard
    let ι : Positions r → I := fun i => ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
    let g : Fin r → Fin B := Function.extend e (fun y : I => y.1) (fun _ => v (.inl ⟨0,hr⟩))
    refine Finset.mem_image.mpr ⟨(fun i => e (ι i), g),Finset.mem_univ _,?_⟩
    funext i
    exact e.injective.extend_apply (fun y : I => y.1) (fun _ => v (.inl ⟨0,hr⟩)) (ι i)
  have hn := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa [Positions,Fintype.card_prod,Fintype.card_fun,two_mul] using hn

open PetrowYoungLocal
open scoped ComplexConjugate

private lemma inv_val_eq_conj {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (u : ZMod n) :
    (χ u)⁻¹ = conj (χ u) := by
  by_cases h : IsUnit u
  · obtain ⟨a,rfl⟩ := h
    exact Complex.inv_eq_conj (χ.unit_norm_eq_one a)
  · simp [χ.map_nonunit h]

private lemma swap_norm {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (F G : (ZMod n)[X]) :
    ‖∑ x : ZMod n, χ (F.eval x)/χ (G.eval x)‖ = ‖∑ x : ZMod n, χ (G.eval x)/χ (F.eval x)‖ := by
  rw [← Complex.norm_conj (∑ x : ZMod n, χ (F.eval x)/χ (G.eval x)),map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [map_div₀, ← inv_val_eq_conj χ, ← inv_val_eq_conj χ]
  simp [div_eq_mul_inv,mul_comm]

def shift {p B : ℕ} (i : Fin B) : ZMod (p^2) := i.val
def corr {p r B : ℕ} [NeZero (p^2)] (χ : DirichletCharacter ℂ (p^2))
    (v : Positions r → Fin B) : ℂ :=
  ∑ x : ZMod (p^2), χ ((shiftedProd (fun i : Fin r => shift (p:=p) (v (.inl i)))).eval x) /
    χ ((shiftedProd (fun i : Fin r => shift (p:=p) (v (.inr i)))).eval x)

private lemma red_shift_inj {p B : ℕ} (hb : B ≤ p) :
    Injective (fun i : Fin B => red p (shift (p:=p) i)) := by
  intro i j h
  change red p (i.val : ZMod (p^2)) = red p (j.val : ZMod (p^2)) at h
  rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff'] at h
  apply Fin.ext
  simpa only [Nat.mod_eq_of_lt (i.isLt.trans_le hb),Nat.mod_eq_of_lt (j.isLt.trans_le hb)] using h

private lemma good_est {r p B : ℕ} [Fact p.Prime] [NeZero (p^2)] (hB : B ≤ p)
    (χ : DirichletCharacter ℂ (p^2)) (hc : χ.IsPrimitive) (v : Positions r → Fin B)
    (hn : ¬ exceptional v) : ‖corr χ v‖ ≤ (4:ℝ)*r*p := by
  classical
  have hx : ∃ i, ∀ j, j≠i → v j ≠ v i := by
    by_contra! h
    apply hn
    intro i
    obtain ⟨j,hj,hh⟩ := h i
    exact ⟨j,hj.symm,hh.symm⟩
  obtain ⟨i,hi⟩ := hx
  have hred (j) (hj : j≠i) :
      red p (shift (p:=p) (v j)) ≠ red p (shift (p:=p) (v i)) :=
    fun h => hi j hj (red_shift_inj hB h)
  cases i with
  | inl i =>
      apply complete_prime_square_of_solitary χ hc _ _ i
      · intro j hj
        exact hred (.inl j) (fun h => hj (Sum.inl.inj h))
      · intro j
        exact hred (.inr j) (by simp)
  | inr i =>
      unfold corr
      rw [swap_norm]
      apply complete_prime_square_of_solitary χ hc _ _ i
      · intro j hj
        exact hred (.inr j) (fun h => hj (Sum.inr.inj h))
      · intro j
        exact hred (.inl j) (by simp)

lemma trivial_est {r p B : ℕ} [NeZero (p^2)] (χ : DirichletCharacter ℂ (p^2))
    (v : Positions r → Fin B) : ‖corr χ v‖ ≤ (p:ℝ)^2 := by
  have ratio (A D : ZMod (p^2)) : ‖χ A / χ D‖ ≤ 1 := by
    by_cases h : IsUnit D
    · obtain ⟨u,rfl⟩ := h
      rw [norm_div,χ.unit_norm_eq_one,div_one]
      exact χ.norm_le_one _
    · simp [χ.map_nonunit h]
  unfold corr
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x : ZMod (p^2), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      exact ratio _ _
    _ = _ := by simp [ZMod.card]

set_option maxHeartbeats 900000 in
/-- Complete balanced Burgess correlation term, including all repeated and
degenerate tuples, when the amplifier length B does not exceed p. -/
theorem square_correlation_budget {r p B : ℕ} [Fact p.Prime] [NeZero (p^2)]
    (hr : 0<r) (hB : B≤p) (χ : DirichletCharacter ℂ (p^2)) (hc : χ.IsPrimitive) :
    (∑ v : Positions r → Fin B, ‖corr χ v‖) ≤
      (B:ℝ)^(2*r)*(4*r*p) + ((r:ℝ)^(2*r)*(B:ℝ)^r)*(p:ℝ)^2 := by
  classical
  let X : ℝ := 4*r*p
  let E := Finset.univ.filter (fun v : Positions r → Fin B => exceptional v)
  have hx : 0≤X := by dsimp [X];positivity
  have hsum : ∑ v : Positions r → Fin B, (if exceptional v then (p:ℝ)^2 else 0) =
      (E.card:ℝ)*(p:ℝ)^2 := by rw [←Finset.sum_filter];simp [E]
  have hcnt : (E.card:ℝ) ≤ (r:ℝ)^(2*r)*(B:ℝ)^r := by exact_mod_cast exceptional_count r B hr
  calc
    _ ≤ ∑ v : Positions r → Fin B, (X + if exceptional v then (p:ℝ)^2 else 0) := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : exceptional v
      · rw [if_pos hv]
        exact (trivial_est χ v).trans (le_add_of_nonneg_left hx)
      · rw [if_neg hv,add_zero]
        exact good_est hB χ hc v hv
    _ = (B:ℝ)^(2*r)*X + (E.card:ℝ)*(p:ℝ)^2 := by
      rw [Finset.sum_add_distrib,hsum]
      simp [Positions,Fintype.card_fun,two_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hcnt (sq_nonneg (p:ℝ))) _


/-- Expand the even moment of an arbitrary short complex sum, with no assumption
on the values or on r (in particular no inversion of zero terms). -/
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
theorem moment_le_corr {r p B : ℕ} [NeZero (p^2)] (χ : DirichletCharacter ℂ (p^2)) :
    (∑ x : ZMod (p^2), ‖∑ j : Fin B, χ (x-shift (p:=p) j)‖^(2*r)) ≤
      ∑ v : Positions r → Fin B, ‖corr χ v‖ := by
  classical
  let M := ∑ x : ZMod (p^2), ‖∑ j : Fin B, χ (x-shift (p:=p) j)‖^(2*r)
  have M0 : 0 ≤ M := sum_nonneg fun x _ => pow_nonneg (norm_nonneg _) _
  have h : (M : ℂ) = ∑ v : Positions r → Fin B, corr χ v := by
    dsimp [M]
    push_cast
    simp_rw [← Complex.ofReal_pow, expand_norm]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro v _
    unfold corr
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

theorem complete_short_shift_moment {r p B : ℕ} [Fact p.Prime] [NeZero (p^2)]
    (hr : 0<r) (hB : B≤p) (χ : DirichletCharacter ℂ (p^2)) (hc : χ.IsPrimitive) :
    (∑ x : ZMod (p^2), ‖∑ j : Fin B, χ (x-shift (p:=p) j)‖^(2*r)) ≤
      (B:ℝ)^(2*r)*(4*r*p) + ((r:ℝ)^(2*r)*(B:ℝ)^r)*(p:ℝ)^2 :=
  (moment_le_corr χ).trans (square_correlation_budget hr hB χ hc)

end
end PetrowYoungMoment
#print axioms PetrowYoungMoment.exceptional_count

#print axioms PetrowYoungMoment.square_correlation_budget

#print axioms PetrowYoungMoment.complete_short_shift_moment
