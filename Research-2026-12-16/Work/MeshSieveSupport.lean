import Mathlib

open Finset

/-- Compress nonnegative weights while preserving a finite list of
moments. The rows may have signed coefficients. -/
theorem mesh_moment_support {α : Type} [Fintype α]
    (d : ℕ) (A : α → Fin d → ℝ) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ v : α → ℝ, (∀ a, 0 ≤ v a) ∧
      (univ.filter (fun a => v a ≠ 0) |>.card) ≤ d+1 ∧
      (∀ j, ∑ a, v a * A a j = ∑ a, w a * A a j) := by
  classical
  let W : ℝ := ∑ a, w a
  have hW : 0 ≤ W := sum_nonneg (fun a _ => hw a)
  by_cases hz : W = 0
  · have hwz : ∀ a, w a = 0 :=
      fun a => (sum_eq_zero_iff_of_nonneg (fun a _ => hw a)).mp hz a (mem_univ _)
    exact ⟨0,by simp,by simp,by intro j; simp [hwz]⟩
  let x : Fin d → ℝ := ∑ a, (w a/W) • A a
  have hx : x ∈ convexHull ℝ (Set.range A) := by
    apply (convex_convexHull ℝ (Set.range A)).sum_mem
    · intro a _
      exact div_nonneg (hw a) hW
    · rw [← sum_div]
      exact div_self hz
    · intro a _
      exact subset_convexHull ℝ _ ⟨a,rfl⟩
  obtain ⟨ι,inst,z,c,hzA,hind,hc,_,hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let b (i : ι) : α := Classical.choose (hzA ⟨i,rfl⟩)
  have hb (i : ι) : A (b i) = z i := Classical.choose_spec (hzA ⟨i,rfl⟩)
  let v (a : α) := W * ∑ i : ι, if b i = a then c i else 0
  refine ⟨v,fun a => mul_nonneg hW (sum_nonneg (fun i _ =>
    ite_nonneg (hc i).le le_rfl)),?_,?_⟩
  · have hsub : univ.filter (fun a => v a ≠ 0) ⊆ univ.image b := by
      intro a ha
      by_contra h
      have hne (i : ι) : b i ≠ a := fun he => h (mem_image.mpr ⟨i,mem_univ _,he⟩)
      exact (mem_filter.mp ha).2 (by simp [v,hne])
    have hdim := hind.card_le_finrank_succ
    have hdim' := hdim.trans (Nat.add_le_add_right
      (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
    exact (card_le_card hsub).trans (card_image_le.trans (by simpa using hdim'))
  · intro j
    have heval := congrArg (fun y : Fin d → ℝ => y j) hcomb
    simp only [x,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at heval
    calc
      _ = W * (∑ a : α, ∑ i : ι, (if b i = a then c i else 0)*A a j) := by
        simp only [v,mul_assoc,mul_sum,sum_mul]
      _ = W * (∑ i : ι, c i * A (b i) j) := by
        rw [sum_comm]
        simp [ite_mul, eq_comm]
      _ = W * (∑ i : ι, c i * z i j) := by simp only [hb]
      _ = _ := by
        rw [heval,mul_sum]
        apply sum_congr rfl
        intro a _
        field_simp

#print axioms mesh_moment_support

/-- Preserve the rough-mass row, every low-modulus row, and each
signed high-modulus block row with at most L + M + 2 atoms. -/
theorem mesh_sieve_support {α : Type} [Fintype α] (L M : ℕ)
    (rough : α → ℝ) (low : Fin L → α → ℝ) (high : Fin M → α → ℝ)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ v : α → ℝ, (∀ a, 0 ≤ v a) ∧
      (univ.filter (fun a => v a ≠ 0) |>.card) ≤ L+M+2 ∧
      (∑ a, v a * rough a) = ∑ a, w a * rough a ∧
      (∀ j, ∑ a, v a * low j a = ∑ a, w a * low j a) ∧
      (∀ j, ∑ a, v a * high j a = ∑ a, w a * high j a) := by
  classical
  let β := Option (Fin L ⊕ Fin M)
  let e := Fintype.equivFin β
  let F (a : α) : β → ℝ
    | none => rough a
    | some (Sum.inl j) => low j a
    | some (Sum.inr j) => high j a
  obtain ⟨v,hv,hcard,h⟩ := mesh_moment_support (Fintype.card β) (fun a j => F a (e.symm j)) w hw
  have h' (j : β) : ∑ a, v a * F a j = ∑ a, w a * F a j := by
    simpa only [Equiv.symm_apply_apply] using h (e j)
  refine ⟨v,hv,?_,h' none,fun j => h' (some (Sum.inl j)),fun j => h' (some (Sum.inr j))⟩
  simpa [β,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcard

#print axioms mesh_sieve_support

/-- The precise compression used by the narrow-strip test. It preserves
the entire low discrepancy vector and each signed high discrepancy. -/
theorem mesh_sieve_discrepancy_support {α : Type} [Fintype α]
    (D E : Finset ℕ) (value : α → ℕ) (M : ℕ) (P : Fin M → ℕ → ℝ)
    (rough : α → ℝ) (base : ℕ → ℝ) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    let δ := fun (v : α → ℝ) (j : ℕ) => base j - ∑ a, if j ∣ value a then v a else 0
    ∃ v : α → ℝ, (∀ a, 0 ≤ v a) ∧
      (univ.filter (fun a => v a ≠ 0) |>.card) ≤ D.card+M+2 ∧
      (∑ a, v a * rough a) = ∑ a, w a * rough a ∧
      (∀ j ∈ D, δ v j = δ w j) ∧
      (∀ i : Fin M, (∑ j ∈ E, P i j * δ v j) = ∑ j ∈ E, P i j * δ w j) := by
  classical
  dsimp only
  let e := D.equivFin
  let C (i : Fin M) (a : α) := ∑ j ∈ E, if j ∣ value a then P i j else 0
  obtain ⟨v,hv,hcard,hr,hl,hh⟩ := mesh_sieve_support D.card M rough
    (fun j a => if (e.symm j).val ∣ value a then 1 else 0) C w hw
  refine ⟨v,hv,hcard,hr,?_,?_⟩
  · intro j hj
    have h := hl (e ⟨j,hj⟩)
    simp only [Equiv.symm_apply_apply,mul_ite,mul_one,mul_zero] at h
    rw [h]
  · intro i
    have expand (u : α → ℝ) :
        (∑ j ∈ E, P i j * (base j - ∑ a, if j ∣ value a then u a else 0)) =
          (∑ j ∈ E, P i j * base j) - ∑ a, u a * C i a := by
      simp only [mul_sub,sum_sub_distrib,mul_sum,C]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro j _
      split_ifs <;> simp [mul_comm]
    rw [expand v,expand w,hh i]

#print axioms mesh_sieve_discrepancy_support

/-- Checking the frozen support cap is equivalent to checking all
nonnegative measures for the same cost and threshold. -/
theorem mesh_sieve_sparse_test_iff {α : Type} [Fintype α]
    (D E : Finset ℕ) (value : α → ℕ) (M : ℕ) (P : Fin M → ℕ → ℝ)
    (rough : α → ℝ) (base B : ℕ → ℝ) (c : ℝ) :
    let δ := fun (v : α → ℝ) (j : ℕ) => base j - ∑ a, if j ∣ value a then v a else 0
    let lowError := fun v => ∑ j ∈ D, B j * |δ v j|
    let cost := fun v => (∑ a, v a * rough a) +
      (lowError v + ∑ i : Fin M, |∑ j ∈ E, P i j * δ v j|)
    (∀ w : α → ℝ, (∀ a, 0 ≤ w a) →
      (univ.filter (fun a => w a ≠ 0) |>.card) ≤ D.card+M+2 →
      lowError w < c → c ≤ cost w) ↔
    (∀ w : α → ℝ, (∀ a, 0 ≤ w a) → lowError w < c → c ≤ cost w) := by
  dsimp only
  constructor
  · intro hs w hw hlow
    obtain ⟨v,hv,hcard,hr,hl,hh⟩ := mesh_sieve_discrepancy_support D E value M P rough base w hw
    dsimp only at hl hh
    have hL : (∑ j ∈ D, B j * |base j - ∑ a, if j ∣ value a then v a else 0|) =
        ∑ j ∈ D, B j * |base j - ∑ a, if j ∣ value a then w a else 0| :=
      sum_congr rfl (fun j hj => by rw [hl j hj])
    have hH : (∑ i : Fin M, |∑ j ∈ E, P i j * (base j - ∑ a, if j ∣ value a then v a else 0)|) =
      (∑ i : Fin M, |∑ j ∈ E, P i j * (base j - ∑ a, if j ∣ value a then w a else 0)|) :=
      sum_congr rfl (fun i _ => by rw [hh i])
    have h := hs v hv hcard (hL.trans_lt hlow)
    rw [hr,hL,hH] at h
    exact h
  · intro h w hw _ hlow
    exact h w hw hlow

#print axioms mesh_sieve_sparse_test_iff
