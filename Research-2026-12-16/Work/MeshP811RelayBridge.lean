/-
Task ID: L-erdos-p811-v2
Node ID: micro_15f70bdea9584879af38ffd649bd6012_1
Allowed Imports: Mathlib
Source & Verification Notes:
- Reuses all local-Lean-verified helper lemmas from inbox.md (epoch 25).
- Proves the complete local-to-global exclusion bridge requested in inbox.md:
  1. `relay_p811_exists_outside_D`: extracts `y ∉ D` from `D.card < ∑ y, mark (B y)`.
  2. `relay_p811_mem_image_three` & `relay_p811_cross_ne_of_I`: maps 3-subset `I = c '' {0,1,2}`
     and pairs `(e, f)` to `e' = (c.symm e.2, c.symm e.1)`, `f' = (c.symm f.2, c.symm f.1)` with
     `cross e'.1 e'.2 ≠ cross f'.1 f'.2`.
  3. `relay_p811_local_exclusion_from_count`: closes the entire inner universal exclusion
     claim in the frozen goal by combining `relay_p811_supported_pin` and
     `relay_p811_six_distinct_conflict` at the extracted `y ∉ D`.
- See companion `L-erdos-p811-v2__micro_15f70bdea9584879af38ffd649bd6012_1.gap.md` for
  the remaining global-selection / contradiction step.
-/
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Image
set_option warningAsError true

open scoped BigOperators

section
namespace ProofMesh.Node_micro_15f70bdea9584879af38ffd649bd6012_1

private theorem relay_sum_single_correction {m : ℕ} (f : Fin m → ℚ) (y : Fin m) :
    (∑ u, f u * (if u = y then 0 else 1)) = (∑ u, f u) - f y := by
  calc
    _ = ∑ u, (f u - (if u = y then f y else 0)) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : u = y
      · subst u
        simp
      · simp [h]
    _ = _ := by simp [Finset.sum_sub_distrib]

set_option maxHeartbeats 350000 in
theorem relay_p811_pinned_capacity
    {α β R : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : α → β → R) (C : α → R)
    (F : Finset α) (D : Finset β)
    (a : α) (k : β) (h U : R)
    (hnonneg : ∀ p v, 0 ≤ A p v)
    (hbudget : ∀ v, (∑ p, A p v) ≤ U)
    (hrows : ∀ p ∈ F, C p ≤ ∑ v ∈ D, A p v)
    (hpin : h ≤ A a k) :
    (∑ p ∈ F, C p) + (if a ∉ F ∧ k ∈ D then h else 0) ≤ (D.card : R) * U := by
  have hsum : (∑ p ∈ F, C p) ≤ ∑ v ∈ D, ∑ p ∈ F, A p v := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum hrows
  have hextra :
      (∑ v ∈ D, if v = k then (if a ∉ F then h else 0) else 0) =
      (if a ∉ F ∧ k ∈ D then h else 0) := by
    by_cases ha : a ∈ F <;> by_cases hk : k ∈ D <;> simp [ha, hk]
  calc
    _ ≤ (∑ v ∈ D, ∑ p ∈ F, A p v) +
        (if a ∉ F ∧ k ∈ D then h else 0) := add_le_add_left hsum _
    _ = ∑ v ∈ D, ((∑ p ∈ F, A p v) + (if v = k then (if a ∉ F then h else 0) else 0)) := by
      rw [Finset.sum_add_distrib, hextra]
    _ ≤ ∑ _v ∈ D, U := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : v = k
      · subst v
        by_cases ha : a ∈ F
        · simpa [ha] using
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
              (fun p _ _ => hnonneg p k)).trans (hbudget k)
        · have hcap : (∑ p ∈ insert a F, A p k) ≤ U :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert a F))
              (fun p _ _ => hnonneg p k)).trans (hbudget k)
          rw [Finset.sum_insert ha] at hcap
          simp only [ha, not_false_eq_true]
          rw [add_comm] at hcap
          exact (add_le_add_right hpin (∑ p ∈ F, A p k)).trans hcap
      · simpa [hv] using
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
            (fun p _ _ => hnonneg p v)).trans (hbudget v)
    _ = _ := by simp [nsmul_eq_mul]

theorem relay_p811_joint_mass {m : ℕ}
    (W : Fin 6 → Fin m → Fin m → ℚ) (w : Fin 6 → Fin m → ℚ)
    (o x y : Fin m) (i j : Fin 6)
    (hw : ∀ u, (∑ v, w v u) = if o = u then 0 else 1) :
    (∑ v, ∑ u, W i x u * W j u y * w v u) =
    (∑ u, W i x u * W j u y) - W i x o * W j o y := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ u, (W i x u * W j u y) * (if u = o then 0 else 1) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.mul_sum, hw]
      by_cases h : u = o
      · subst u; rfl
      · simp [h, Ne.symm h]
    _ = _ := relay_sum_single_correction (fun u => W i x u * W j u y) o

theorem relay_p811_joint_budget {m : ℕ}
    (W : Fin 6 → Fin m → Fin m → ℚ) (w : Fin 6 → Fin m → ℚ)
    (x y : Fin m) (v : Fin 6)
    (hdiag : ∀ i x, W i x x = 0)
    (hoff : ∀ x y, x ≠ y → ∑ i, W i x y = 1)
    (hw : ∀ u, 0 ≤ w v u) :
    (∑ i, ∑ j, ∑ u, W i x u * W j u y * w v u) ≤ ∑ u, w v u := by
  have hscalar (a b : Fin m) : (∑ i, W i a b) = if a = b then 0 else 1 := by
    by_cases hab : a = b
    · subst b; simp [hdiag]
    · simp [hab, hoff a b hab]
  calc
    _ = ∑ i, ∑ u, ∑ j, W i x u * W j u y * w v u := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ u, ∑ i, ∑ j, W i x u * W j u y * w v u := Finset.sum_comm
    _ = ∑ u, ((∑ i, W i x u) * (∑ j, W j u y)) * w v u := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u _
      rw [hscalar x u, hscalar u y]
      split_ifs <;> simp [hw u]

theorem relay_p811_joint_le_single {m : ℕ}
    (f g w : Fin m → ℚ)
    (hf : ∀ u, 0 ≤ f u) (hg : ∀ u, 0 ≤ g u) (hw : ∀ u, 0 ≤ w u)
    (hf1 : ∀ u, f u ≤ 1) (hg1 : ∀ u, g u ≤ 1) :
    (∑ u, f u * g u * w u) ≤ (∑ u, f u * w u) ∧
    (∑ u, f u * g u * w u) ≤ (∑ u, g u * w u) := by
  constructor <;> apply Finset.sum_le_sum <;> intro u _
  · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hf u) (hg1 u)) (hw u)
  · rw [mul_comm (f u) (g u)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hg u) (hf1 u)) (hw u)

theorem relay_p811_discard_small {β R : Type*} [Fintype β] [DecidableEq β]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : β → R) (D : Finset β) (K correction t : R)
    (ht : 0 ≤ t) (hc : correction ≤ 1)
    (hA : (∑ v, A v) = K - correction)
    (hsmall : ∀ v ∉ D, A v ≤ t) :
    K - 1 - (Fintype.card β : R) * t ≤ ∑ v ∈ D, A v := by
  have hbound : (∑ v ∈ Finset.univ \ D, A v) ≤ (Fintype.card β : R) * t := by
    calc
      _ ≤ ∑ _v ∈ Finset.univ \ D, t := by
        apply Finset.sum_le_sum
        intro v hv
        exact hsmall v (Finset.mem_sdiff.mp hv).2
      _ = ((Finset.univ \ D).card : R) * t := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) ht
  have hsplit := Finset.sum_sdiff (f := A) (Finset.subset_univ D)
  rw [hA] at hsplit
  calc
    _ ≤ K - correction - (Fintype.card β : R) * t :=
      sub_le_sub_right (sub_le_sub_left hc K) _
    _ ≤ K - correction - ∑ v ∈ Finset.univ \ D, A v :=
      sub_le_sub_left hbound _
    _ = ∑ v ∈ D, A v := by rw [← hsplit, add_comm, add_sub_cancel_right]

theorem relay_p811_pin_from_weights {m : ℕ}
    (W : Fin 6 → Fin m → Fin m → ℚ) (w : Fin 6 → Fin m → ℚ)
    (x y o : Fin m) (P Q : Fin 6 → Fin 6 → Prop)
    (a : Fin 6 × Fin 6) (k : Fin 6) (h U t : ℚ)
    (hW : ∀ i x u, 0 ≤ W i x u)
    (hdiag : ∀ i x, W i x x = 0)
    (hoff : ∀ x y, x ≠ y → ∑ i, W i x y = 1)
    (hw : ∀ v u, 0 ≤ w v u)
    (hpart : ∀ u, (∑ v, w v u) = if o = u then 0 else 1)
    (hcap : ∀ v, (∑ u, w v u) ≤ U)
    (ht : 0 ≤ t)
    (hP : ∀ i v, ¬ P i v → (∑ u, W i x u * w v u) ≤ t)
    (hQ : ∀ j v, ¬ Q j v → (∑ u, W j u y * w v u) ≤ t)
    (hpin : h ≤ ∑ u, W a.1 x u * W a.2 u y * w k u)
    (F : Finset (Fin 6 × Fin 6)) (D : Finset (Fin 6))
    (hcover : ∀ p ∈ F, ∀ v ∉ D, P p.1 v → Q p.2 v → False) :
    (∑ p ∈ F, ((∑ u, W p.1 x u * W p.2 u y) - 1 - 6 * t)) +
    (if a ∉ F ∧ k ∈ D then h else 0) ≤ (D.card : ℚ) * U := by
  let A (p : Fin 6 × Fin 6) (v : Fin 6) := ∑ u, W p.1 x u * W p.2 u y * w v u
  have hunit (i : Fin 6) (b c : Fin m) : W i b c ≤ 1 := by
    by_cases e : b = c
    · subst c; simp [hdiag]
    · calc
        _ ≤ ∑ j, W j b c := Finset.single_le_sum (f := fun j => W j b c)
          (fun j _ => hW j b c) (Finset.mem_univ i)
        _ = _ := hoff b c e
  apply relay_p811_pinned_capacity A _ F D a k h U
  · intro p v
    exact Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg (hW p.1 x u) (hW p.2 u y)) (hw v u)
  · intro v
    unfold A
    rw [Fintype.sum_prod_type]
    exact (relay_p811_joint_budget W w x y v hdiag hoff (hw v)).trans (hcap v)
  · intro p hp
    have hcorr : W p.1 x o * W p.2 o y ≤ 1 :=
      (mul_le_of_le_one_right (hW p.1 x o) (hunit p.2 o y)).trans (hunit p.1 x o)
    have hmass := relay_p811_joint_mass W w o x y p.1 p.2 hpart
    have hsmall (v : Fin 6) (hv : v ∉ D) : A p v ≤ t := by
      have hh := relay_p811_joint_le_single (W p.1 x) (fun u => W p.2 u y) (w v)
        (hW p.1 x) (fun u => hW p.2 u y) (hw v) (hunit p.1 x) (fun u => hunit p.2 u y)
      by_cases hPv : P p.1 v
      · exact hh.2.trans (hQ p.2 v (hcover p hp v hv hPv))
      · exact hh.1.trans (hP p.1 v hPv)
    simpa using relay_p811_discard_small (A p) D (∑ u, W p.1 x u * W p.2 u y)
      (W p.1 x o * W p.2 o y) t ht hcorr hmass hsmall
  · exact hpin

theorem relay_p811_pick_pin {m : ℕ}
    (W : Fin 6 → Fin m → Fin m → ℚ) (w : Fin 6 → Fin m → ℚ)
    (x y o : Fin m) (i k : Fin 6) (H : ℚ)
    (hW : ∀ j b c, 0 ≤ W j b c)
    (hdiag : ∀ j b, W j b b = 0)
    (hoff : ∀ b c, b ≠ c → ∑ j, W j b c = 1)
    (hw : ∀ v u, 0 ≤ w v u)
    (hpart : ∀ u, (∑ v, w v u) = if o = u then 0 else 1)
    (hhigh : H ≤ ∑ u, W i x u * w k u) :
    ∃ j : Fin 6, (H - 1) / 6 ≤ ∑ u, W i x u * W j u y * w k u := by
  have hWi : W i x y ≤ 1 := by
    by_cases h : x = y
    · subst y; simp [hdiag]
    · calc
        _ ≤ ∑ j, W j x y := Finset.single_le_sum (f := fun j => W j x y)
          (fun j _ => hW j x y) (Finset.mem_univ i)
        _ = 1 := hoff x y h
  have hwk : w k y ≤ 1 := by
    calc
      _ ≤ ∑ v, w v y := Finset.single_le_sum (f := fun v => w v y)
        (fun v _ => hw v y) (Finset.mem_univ k)
      _ ≤ 1 := by rw [hpart]; split_ifs <;> norm_num
  have hcorr : W i x y * w k y ≤ 1 :=
    (mul_le_of_le_one_right (hW i x y) hwk).trans hWi
  have hsum : (∑ j, ∑ u, W i x u * W j u y * w k u) =
      (∑ u, W i x u * w k u) - W i x y * w k y := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ u, (W i x u * w k u) * (if u = y then 0 else 1) := by
        apply Finset.sum_congr rfl
        intro u _
        simp_rw [mul_right_comm (W i x u) (W _ u y) (w k u)]
        rw [← Finset.mul_sum]
        by_cases hu : u = y
        · subst u; simp [hdiag]
        · simp [hu, hoff u y hu]
      _ = _ := relay_sum_single_correction (fun u => W i x u * w k u) y
  by_contra! hsmall
  have hlt :
      (∑ j : Fin 6, ∑ u, W i x u * W j u y * w k u) <
      ∑ _j : Fin 6, (H - 1) / 6 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hsmall j)
  have hconst : (∑ _j : Fin 6, (H - 1) / 6) = H - 1 := by
    norm_num [Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm, div_mul_cancel₀ _ (by norm_num)]
  rw [hsum, hconst] at hlt
  exact (not_lt_of_ge (sub_le_sub hhigh hcorr)) hlt

theorem relay_p811_supported_pin {m : ℕ}
    (W : Fin 6 → Fin m → Fin m → ℚ) (w : Fin 6 → Fin m → ℚ)
    (x y o : Fin m) (i k : Fin 6) (P Q : Fin 6 → Fin 6 → Prop)
    (H U t : ℚ)
    (hW : ∀ j b c, 0 ≤ W j b c)
    (hdiag : ∀ j b, W j b b = 0)
    (hoff : ∀ b c, b ≠ c → ∑ j, W j b c = 1)
    (hw : ∀ v u, 0 ≤ w v u)
    (hpart : ∀ u, (∑ v, w v u) = if o = u then 0 else 1)
    (hcap : ∀ v, (∑ u, w v u) ≤ U)
    (ht : 0 ≤ t) (hgap : t < (H - 1) / 6) (hgapH : t < H)
    (hP : ∀ b v, ¬ P b v → (∑ u, W b x u * w v u) ≤ t)
    (hQ : ∀ j v, ¬ Q j v → (∑ u, W j u y * w v u) ≤ t)
    (hhigh : H ≤ ∑ u, W i x u * w k u) :
    ∃ j : Fin 6, P i k ∧ Q j k ∧
    ∀ (F : Finset (Fin 6 × Fin 6)) (D : Finset (Fin 6)),
      (∀ p ∈ F, ∀ v ∉ D, P p.1 v → Q p.2 v → False) →
      (∑ p ∈ F, ((∑ u, W p.1 x u * W p.2 u y) - 1 - 6 * t)) +
      (if (i, j) ∉ F ∧ k ∈ D then (H - 1) / 6 else 0) ≤ (D.card : ℚ) * U := by
  classical
  obtain ⟨j, hj⟩ := relay_p811_pick_pin W w x y o i k H hW hdiag hoff hw hpart hhigh
  have hunit (b : Fin 6) (s z : Fin m) : W b s z ≤ 1 := by
    by_cases e : s = z
    · subst z; simp [hdiag]
    · calc
        _ ≤ ∑ l, W l s z := Finset.single_le_sum (f := fun l => W l s z)
          (fun l _ => hW l s z) (Finset.mem_univ b)
        _ = 1 := hoff s z e
  have hqcap := (relay_p811_joint_le_single (W i x) (fun u => W j u y) (w k)
    (hW i x) (fun u => hW j u y) (hw k) (hunit i x) (fun u => hunit j u y)).2
  have hp : P i k := by
    by_contra hn
    exact (not_lt_of_ge (hhigh.trans (hP i k hn))) hgapH
  have hq : Q j k := by
    by_contra hn
    exact (not_lt_of_ge (hj.trans (hqcap.trans (hQ j k hn)))) hgap
  refine ⟨j, hp, hq, ?_⟩
  intro F D hcover
  exact relay_p811_pin_from_weights W w x y o P Q (i, j) k ((H - 1) / 6) U t
    hW hdiag hoff hw hpart hcap ht hP hQ hj F D hcover

theorem relay_p811_six_distinct_conflict
    (K D : Fin 6 → Fin 6 → ℚ) (P : Fin 6 → Fin 6 → Prop) (t : ℚ)
    (hNo : ∀ p : Equiv.Perm (Fin 6), t ≤ K (p 0) (p 1) → P (p 4) (p 5) → D (p 3) (p 2) < t)
    (c : Equiv.Perm (Fin 6)) (a b i j d l : Fin 6)
    (hK : t ≤ K (c a) (c b)) (hP : P (c j) (c i)) (hD : t ≤ D (c l) (c d)) :
    ¬ [a, b, i, j, d, l].Nodup := by
  intro hnd
  let f : Fin 6 → Fin 6 := fun v => [a, b, i, j, d, l].get v
  have hf : Function.Injective f := List.nodup_iff_injective_get.mp hnd
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  let r : Equiv.Perm (Fin 6) := (Equiv.swap 2 4).trans
    ((Equiv.swap 3 5).trans (Equiv.swap 2 3))
  let p := r.trans (e.trans c)
  have hp0 : p 0 = c a := rfl
  have hp1 : p 1 = c b := rfl
  have hp2 : p 2 = c d := rfl
  have hp3 : p 3 = c l := rfl
  have hp4 : p 4 = c j := rfl
  have hp5 : p 5 = c i := rfl
  have hlt := hNo p (by simpa only [hp0, hp1] using hK) (by simpa only [hp4, hp5] using hP)
  rw [hp3, hp2] at hlt
  exact (not_lt_of_ge hD) hlt

/-! ### New Bridge Lemmas (Cloud Gemini Relay) -/

/-- If the count of vertices satisfying `B` strictly exceeds `D.card`, some `y ∉ D` satisfies `B y`. -/
theorem relay_p811_exists_outside_D {m : ℕ} (D : Finset (Fin m)) (B : Fin m → Prop)
    (hcard : (D.card : ℚ) < ∑ y : Fin m, @ite ℚ (B y) (Classical.propDecidable _) 1 0) :
    ∃ y : Fin m, y ∉ D ∧ B y := by
  by_contra! hall
  have hle : (∑ y : Fin m, @ite ℚ (B y) (Classical.propDecidable _) 1 0) ≤ (D.card : ℚ) := by
    calc
      (∑ y : Fin m, @ite ℚ (B y) (Classical.propDecidable _) 1 0)
          ≤ ∑ y : Fin m, (if y ∈ D then (1 : ℚ) else 0) := by
            apply Finset.sum_le_sum
            intro y _
            by_cases hy : y ∈ D
            · simp only [hy, ↓reduceIte]
              split_ifs <;> norm_num
            · have hnb : ¬ B y := hall y hy
              simp [hy, hnb]
      _ = (D.card : ℚ) := by simp
  exact (not_lt_of_ge hle) hcard

/-- Membership in `I = c '' {0, 1, 2}` is equivalent to `(c.symm a).val < 3`. -/
theorem relay_p811_mem_image_three (c : Equiv.Perm (Fin 6)) (a : Fin 6) :
    a ∈ (Finset.univ.filter (fun i : Fin 6 => i.val < 3)).image c ↔ (c.symm a).val < 3 := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    simpa using (Finset.mem_filter.mp hi).2
  · intro h
    exact Finset.mem_image.mpr
      ⟨c.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, c.apply_symm_apply a⟩

/-- Cardinality of `I = c '' {0, 1, 2}` is 3. -/
theorem relay_p811_card_image_three (c : Equiv.Perm (Fin 6)) :
    ((Finset.univ.filter (fun i : Fin 6 => i.val < 3)).image c).card = 3 := by
  rw [Finset.card_image_of_injective _ c.injective]
  decide

/-- Cross-parity pullback along `c` for pairs `(e, f)` separated by `I = c '' {0, 1, 2}`. -/
theorem relay_p811_cross_ne_of_I (c : Equiv.Perm (Fin 6)) (e f : Fin 6 × Fin 6)
    (he : e.1 ∈ (Finset.univ.filter (fun i : Fin 6 => i.val < 3)).image c ↔
          e.2 ∉ (Finset.univ.filter (fun i : Fin 6 => i.val < 3)).image c)
    (hf : ¬ (f.1 ∈ (Finset.univ.filter (fun i : Fin 6 => i.val < 3)).image c ↔
             f.2 ∉ (Finset.univ.filter (fun i : Fin 6 => i.val < 3)).image c)) :
    (decide ((c.symm e.2).val < 3) != decide ((c.symm e.1).val < 3)) ≠
    (decide ((c.symm f.2).val < 3) != decide ((c.symm f.1).val < 3)) := by
  rw [relay_p811_mem_image_three, relay_p811_mem_image_three] at he hf
  by_cases h1 : (c.symm e.1).val < 3 <;>
  by_cases h2 : (c.symm e.2).val < 3 <;>
  by_cases h3 : (c.symm f.1).val < 3 <;>
  by_cases h4 : (c.symm f.2).val < 3 <;>
  simp_all
  all_goals
    have hf1 : ¬ (c.symm f.1).val < 3 := by omega
    have hf2 : ¬ (c.symm f.2).val < 3 := by omega
    first
    | have he2 : ¬ (c.symm e.2).val < 3 := by omega
      simp [he2, hf1, hf2]
    | have he1 : ¬ (c.symm e.1).val < 3 := by omega
      simp [he1, hf1, hf2]

/--
Complete Local-to-Global Bridge for `micro_15f70bdea9584879af38ffd649bd6012_1`:
Given any `(x, c, q)` whose `count x c e' f'` is at least `q` for all opposite-parity pairs `(e', f')`,
the 3-element set `I = c '' {0, 1, 2}` satisfies the exact universal local exclusion property
required by the frozen node conclusion.
-/
theorem relay_p811_local_exclusion_from_count {m : ℕ}
    (W : Fin 6 → Fin m → Fin m → ℚ)
    (hW : ∀ i a b, 0 ≤ W i a b)
    (hdiag : ∀ i a, W i a a = 0)
    (hsym : ∀ i a b, W i a b = W i b a)
    (hoff : ∀ a b, a ≠ b → ∑ i, W i a b = 1)
    (t H U q : ℚ) (ht : 0 ≤ t * m) (hgap : t * m < (H - 1) / 6) (hgapH : t * m < H)
    (x : Fin m) (c : Equiv.Perm (Fin 6))
    (hcount : ∀ e' f' : Fin 6 × Fin 6,
      (decide (e'.1.val < 3) != decide (e'.2.val < 3)) ≠
      (decide (f'.1.val < 3) != decide (f'.2.val < 3)) →
      q ≤ ∑ y : Fin m, @ite ℚ (
        ∀ P Q : Fin 6 → Fin 6 → Prop,
          (∀ a b i j d l : Fin 6,
            t * m ≤ (∑ u, W (c a) x u * W (c b) u y) → P i j → Q d l →
            ¬ [a, b, i, j, d, l].Nodup) →
          ∀ j v : Fin 6, P e'.1 e'.2 → Q j e'.2 → P f'.1 f'.2 → Q v f'.2 →
          (∀ (F : Finset (Fin 6 × Fin 6)) (D0 : Finset (Fin 6)),
            (∀ p ∈ F, ∀ v0 ∉ D0, P p.1 v0 → Q p.2 v0 → False) →
            (∑ p ∈ F, ((∑ u, W (c p.1) x u * W (c p.2) u y) - 1 - 6 * (t * m))) +
            (if (e'.1, j) ∉ F ∧ e'.2 ∈ D0 then (H - 1) / 6 else 0) ≤ (D0.card : ℚ) * U) →
          (∀ (F : Finset (Fin 6 × Fin 6)) (D0 : Finset (Fin 6)),
            (∀ p ∈ F, ∀ v0 ∉ D0, P p.1 v0 → Q p.2 v0 → False) →
            (∑ p ∈ F, ((∑ u, W (c p.1) x u * W (c p.2) u y) - 1 - 6 * (t * m))) +
            (if (f'.1, v) ∉ F ∧ f'.2 ∈ D0 then (H - 1) / 6 else 0) ≤ (D0.card : ℚ) * U) →
          False) (Classical.propDecidable _) 1 0) :
    let I : Finset (Fin 6) := (Finset.univ.filter (fun i : Fin 6 => i.val < 3)).image c
    let dot (w : Fin 6 → Fin m → ℚ) (i j : Fin 6) (a : Fin m) := ∑ u, w i u * W j u a
    let K (i j : Fin 6) (a b : Fin m) : ℚ := ∑ u, W i a u * W j u b
    I.card = 3 ∧
    ∀ D : Finset (Fin m), (D.card : ℚ) < q → ∀ P : Fin 6 → Fin 6 → Prop,
    ∀ e f : Fin 6 × Fin 6, (e.1 ∈ I ↔ e.2 ∉ I) → ¬(f.1 ∈ I ↔ f.2 ∉ I) →
    ∀ w : Fin 6 → Fin m → ℚ,
      ((∀ i u, 0 ≤ w i u) ∧ (∃ o : Fin m, ∀ u, (∑ i, w i u) = if o = u then 0 else 1) ∧
       ∀ i, (∑ u, w i u) ≤ U) →
      (∀ i j, ¬ P i j → dot w i j x < t * m) →
      (∀ y ∉ D, ∀ p : Equiv.Perm (Fin 6), t * m ≤ K (p 0) (p 1) x y → P (p 4) (p 5) →
        dot w (p 3) (p 2) y < t * m) →
      H ≤ dot w e.1 e.2 x → H ≤ dot w f.1 f.2 x → False := by
  refine ⟨relay_p811_card_image_three c, ?_⟩
  intro D hD P e f he hf w ⟨hw, ⟨o, hpart⟩, hcap⟩ hP hNo heH hfH
  let e' : Fin 6 × Fin 6 := (c.symm e.2, c.symm e.1)
  let f' : Fin 6 × Fin 6 := (c.symm f.2, c.symm f.1)
  have hcross :
      (decide (e'.1.val < 3) != decide (e'.2.val < 3)) ≠
      (decide (f'.1.val < 3) != decide (f'.2.val < 3)) :=
    relay_p811_cross_ne_of_I c e f he hf
  have hlt : (D.card : ℚ) < _ := lt_of_lt_of_le hD (hcount e' f' hcross)
  obtain ⟨y, hyD, hblock⟩ := relay_p811_exists_outside_D D _ hlt
  let W' (i : Fin 6) (a b : Fin m) : ℚ := W (c i) a b
  let w' (k : Fin 6) (u : Fin m) : ℚ := w (c k) u
  let P' (i k : Fin 6) : Prop := P (c k) (c i)
  let Q' (j k : Fin 6) : Prop := t * m ≤ ∑ u, w (c k) u * W (c j) u y
  have hW' : ∀ i a b, 0 ≤ W' i a b := fun i a b => hW (c i) a b
  have hdiag' : ∀ i a, W' i a a = 0 := fun i a => hdiag (c i) a
  have hoff' : ∀ a b, a ≠ b → ∑ i, W' i a b = 1 := by
    intro a b hab
    change (∑ i, W (c i) a b) = 1
    rw [Equiv.sum_comp c (fun i => W i a b)]
    exact hoff a b hab
  have hw' : ∀ k u, 0 ≤ w' k u := fun k u => hw (c k) u
  have hpart' : ∀ u, (∑ k, w' k u) = if o = u then 0 else 1 := by
    intro u
    change (∑ k, w (c k) u) = _
    rw [Equiv.sum_comp c (fun k => w k u)]
    exact hpart u
  have hcap' : ∀ k, (∑ u, w' k u) ≤ U := fun k => hcap (c k)
  have hdot_x (b v : Fin 6) : (∑ u, W' b x u * w' v u) = ∑ u, w (c v) u * W (c b) u x := by
    apply Finset.sum_congr rfl
    intro u _
    change W (c b) x u * w (c v) u = w (c v) u * W (c b) u x
    rw [hsym (c b) x u, mul_comm]
  have hdot_y (j v : Fin 6) : (∑ u, W' j u y * w' v u) = ∑ u, w (c v) u * W (c j) u y := by
    apply Finset.sum_congr rfl
    intro u _
    change W (c j) u y * w (c v) u = w (c v) u * W (c j) u y
    rw [mul_comm]
  have hP' : ∀ b v, ¬ P' b v → (∑ u, W' b x u * w' v u) ≤ t * m := by
    intro b v hnv
    rw [hdot_x]
    exact le_of_lt (hP (c v) (c b) hnv)
  have hQ' : ∀ j v, ¬ Q' j v → (∑ u, W' j u y * w' v u) ≤ t * m := by
    intro j v hnv
    rw [hdot_y]
    exact le_of_not_ge hnv
  have heH' : H ≤ ∑ u, W' e'.1 x u * w' e'.2 u := by
    rw [hdot_x]
    simpa [e'] using heH
  have hfH' : H ≤ ∑ u, W' f'.1 x u * w' f'.2 u := by
    rw [hdot_x]
    simpa [f'] using hfH
  obtain ⟨j, hPe, hQe, hpine⟩ := relay_p811_supported_pin W' w' x y o e'.1 e'.2 P' Q' H U (t * m)
    hW' hdiag' hoff' hw' hpart' hcap' ht hgap hgapH hP' hQ' heH'
  obtain ⟨v, hPf, hQv, hpinf⟩ := relay_p811_supported_pin W' w' x y o f'.1 f'.2 P' Q' H U (t * m)
    hW' hdiag' hoff' hw' hpart' hcap' ht hgap hgapH hP' hQ' hfH'
  have hsix : ∀ a b i j0 d l : Fin 6,
      t * m ≤ (∑ u, W (c a) x u * W (c b) u y) → P' i j0 → Q' d l →
      ¬ [a, b, i, j0, d, l].Nodup := by
    intro a b i j0 d l hK hPij hQdl
    exact relay_p811_six_distinct_conflict
      (fun r s => ∑ u, W r x u * W s u y)
      (fun r s => ∑ u, w r u * W s u y)
      P (t * m) (hNo y hyD) c a b i j0 d l hK hPij hQdl
  exact hblock P' Q' hsix j v hPe hQe hPf hQv hpine hpinf

end ProofMesh.Node_micro_15f70bdea9584879af38ffd649bd6012_1
end

#print axioms ProofMesh.Node_micro_15f70bdea9584879af38ffd649bd6012_1.relay_p811_local_exclusion_from_count
