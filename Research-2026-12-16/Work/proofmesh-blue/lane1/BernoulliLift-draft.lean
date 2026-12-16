import Mathlib

theorem blue856_multiaffine : ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)) (a C : ℝ),
  (∀ S ∈ F, S ⊆ X) →
  (∀ U : Finset ℕ, U ⊆ X →
    ((F.filter (fun S => S ⊆ U)).card : ℝ) ≤ C*(1+a)^U.card) →
  ∀ w : ℕ → ℝ, (∀ i ∈ X, 0 ≤ w i ∧ w i ≤ 1) →
    (∑ S ∈ F, ∏ i ∈ S, w i) ≤ C * ∏ i ∈ X, (1+a*w i) := by
  classical
  intro X F a C hin hcap
  suffices HH : ∀ Y : Finset ℕ, Y ⊆ X → ∀ w : ℕ → ℝ,
      (∀ i ∈ X, 0 ≤ w i ∧ w i ≤ 1) →
      (∀ i ∈ X, i ∉ Y → w i = 0 ∨ w i = 1) →
      (∑ S ∈ F, ∏ i ∈ S, w i) ≤ C * ∏ i ∈ X, (1+a*w i) by
    intro w hw
    exact HH X (Finset.Subset.refl _) w hw (by intro i hi hn; exact (hn hi).elim)
  intro Y
  induction Y using Finset.induction_on with
  | empty =>
    intro _ w hw hbin
    let U := X.filter (fun i => w i = 1)
    have hzero (i : ℕ) (hi : i ∈ X) (hne : w i ≠ 1) : w i = 0 :=
      (hbin i hi (by simp)).resolve_right hne
    have hL : (∑ S ∈ F, ∏ i ∈ S, w i) = ((F.filter (fun S => S ⊆ U)).card : ℝ) := by
      calc
        _ = ∑ S ∈ F, if S ⊆ U then (1:ℝ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro S hS
          split
          next h => exact Finset.prod_eq_one (fun i hi => (Finset.mem_filter.mp (h hi)).2)
          next h =>
            obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp h
            have hiX := hin S hS hi
            exact Finset.prod_eq_zero hi (hzero i hiX (fun e => hni (Finset.mem_filter.mpr ⟨hiX,e⟩)))
        _ = _ := by rw [← Finset.sum_filter]; simp
    have hR : (∏ i ∈ X, (1+a*w i)) = (1+a)^U.card := by
      calc
        _ = ∏ i ∈ X, if w i = 1 then 1+a else 1 := by
          refine Finset.prod_congr rfl ?_
          intro i hi
          by_cases he : w i = 1
          · simp [he]
          · simp [hzero i hi he]
        _ = _ := by rw [← Finset.prod_filter,Finset.prod_const]
    rw [hL,hR]
    exact hcap U (Finset.filter_subset _ _)
  | @insert i Y hi ih =>
    intro hY w hw hbin
    let v (t : ℝ) (j : ℕ) := if j = i then t else w j
    have hv (t : ℝ) (ht : t = 0 ∨ t = 1) :
        (∑ S ∈ F, ∏ j ∈ S, v t j) ≤ C * ∏ j ∈ X, (1+a*v t j) := by
      refine ih (fun _ h => hY (Finset.mem_insert_of_mem h)) (v t) ?_ ?_
      · intro j hj
        by_cases he : j = i
        · rcases ht with rfl|rfl <;> simp [v,he]
        · simpa [v,he] using hw j hj
      · intro j hj hn
        by_cases he : j = i
        · simpa [v,he] using ht
        · simpa [v,he] using hbin j hj (by simp [he,hn])
    have pr (S : Finset ℕ) (A B : ℝ) :
        (∏ j ∈ S, (A+B*w j)) =
        (1-w i)*(∏ j ∈ S, (A+B*v 0 j)) + w i*(∏ j ∈ S, (A+B*v 1 j)) := by
      have same (T : Finset ℕ) (hn : i ∉ T) (t : ℝ) :
          (∏ j ∈ T, (A+B*v t j)) = ∏ j ∈ T, (A+B*w j) := by
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hne : j ≠ i := by rintro rfl; contradiction
        simp [v,hne]
      by_cases h : i ∈ S
      · rw [← Finset.mul_prod_erase S (fun j => A+B*w j) h,
            ← Finset.mul_prod_erase S (fun j => A+B*v 0 j) h,
            ← Finset.mul_prod_erase S (fun j => A+B*v 1 j) h,
            same _ (Finset.notMem_erase _ _) 0, same _ (Finset.notMem_erase _ _) 1]
        simp only [v, if_true]
        ring
      · rw [same S h 0,same S h 1]
        ring
    have hL : (∑ S ∈ F, ∏ j ∈ S, w j) =
        (1-w i)*(∑ S ∈ F, ∏ j ∈ S, v 0 j) + w i*(∑ S ∈ F, ∏ j ∈ S, v 1 j) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun S _ => by simpa using pr S 0 1)
    obtain ⟨hp,hq⟩ := hw i (hY (Finset.mem_insert_self _ _))
    rw [hL,pr X 1 a]
    have h0 := mul_le_mul_of_nonneg_left (hv 0 (Or.inl rfl)) (sub_nonneg.mpr hq)
    have h1 := mul_le_mul_of_nonneg_left (hv 1 (Or.inr rfl)) hp
    linarith only [h0,h1]
