import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
theorem rosserGlueAudit (rosser_lower_level_length : ∀ (n D : ℕ) (G : ℕ → ℕ → Prop),
    (∀ d, G 0 d ↔ d = 1) → (∀ j d, G (j+1) d ↔ 2 ≤ d ∧ d.minFac ^ 4 < n ∧
      (d/d.minFac = 1 ∨ d.minFac < (d/d.minFac).minFac) ∧
      (Even (j+1) → d * d.minFac ^ 2 < D) ∧ G j (d/d.minFac)) →
    1 ≤ D → (∀ r : ℕ, r^4 < n → r ≤ D) →
    ∀ j d, G j d → (1 ≤ d ∧ d ≤ D) ∧ (∀ k, G k d → j = k))
    (rosser_lower_toggle_closure : ∀ (n D : ℕ) (G : ℕ → ℕ → Prop),
    (∀ d, G 0 d ↔ d = 1) → (∀ j d, G (j+1) d ↔ 2 ≤ d ∧ d.minFac ^ 4 < n ∧
      (d/d.minFac = 1 ∨ d.minFac < (d/d.minFac).minFac) ∧
      (Even (j+1) → d * d.minFac ^ 2 < D) ∧ G j (d/d.minFac)) →
    ∀ j d, Even j → G j d → ∀ r : ℕ, r.Prime → r^4 < n → (d = 1 ∨ r ≤ d.minFac) →
      if r ∣ d then (∃ i, Odd i ∧ G i (d/r)) ∧ ¬ r ∣ d/r else ∃ i, Odd i ∧ G i (d*r))
    (rosser_lower_floor_margin : ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, let D := ⌊(1/16:ℝ)*(n:ℝ)/Real.log n⌋₊; 1 ≤ D ∧
    (∀ r : ℕ, r^4 < n → r ≤ D) ∧
    (∀ x : ℝ, 2 * Real.log 3 - 1/25 ≤ Real.log n * x → (69/32:ℝ) / Real.log n ≤ x))
    (rosser_lower_beta_two_mass : (by
  classical
  exact ∃ N : ℕ, ∀ n ≥ N,
    let D := ⌊(1/16:ℝ)*(n:ℝ)/Real.log n⌋₊
    let G : ℕ → ℕ → Prop := Nat.rec (motive := fun _ => ℕ → Prop) (fun d => d = 1)
      (fun j prev d => 2 ≤ d ∧ d.minFac ^ 4 < n ∧
      (d/d.minFac = 1 ∨ d.minFac < (d/d.minFac).minFac) ∧
      (Even (j+1) → d * d.minFac ^ 2 < D) ∧ prev (d/d.minFac))
    let P := @Finset.filter ℕ (fun d : ℕ => ∃ j : ℕ, Even j ∧ G j d) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D)
    let M := @Finset.filter ℕ (fun d : ℕ => ∃ j : ℕ, Odd j ∧ G j d) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D)
    2 * Real.log 3 - 1/25 ≤ Real.log n * ((∑ d ∈ P, 1/(d:ℝ)) - ∑ d ∈ M, 1/(d:ℝ)))) : ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∃ P M : Finset ℕ,
    Disjoint P M ∧ P ∪ M ⊆ Finset.Icc 1 ⌊(1/16:ℝ) * (n:ℝ) / Real.log (n:ℝ)⌋₊ ∧
    1 ∈ P ∧ (∀ d ∈ M, 2 ≤ d ∧ d.minFac ^ 4 < n) ∧ (∀ d ∈ P, 0 < d ∧ (d = 1 ∨ d.minFac ^ 4 < n)) ∧
    (∀ d ∈ P, ∀ r : ℕ, r.Prime → r ^ 4 < n → (d = 1 ∨ r ≤ d.minFac) →
      (if r ∣ d then d/r ∈ M ∧ ¬ r ∣ d/r else d*r ∈ M)) ∧
    (69/32:ℝ) / Real.log (n:ℝ) ≤ (∑ d ∈ P, 1 / (d:ℝ)) - ∑ d ∈ M, 1 / (d:ℝ) := by
  classical
  obtain ⟨A,hA,ha⟩ := rosser_lower_floor_margin
  obtain ⟨B,hb⟩ := rosser_lower_beta_two_mass
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro n hn
  let D := ⌊(1/16:ℝ)*(n:ℝ)/Real.log n⌋₊
  let G : ℕ → ℕ → Prop := Nat.rec (motive := fun _ => ℕ → Prop) (fun d => d = 1)
      (fun j prev d => 2 ≤ d ∧ d.minFac ^ 4 < n ∧
      (d/d.minFac = 1 ∨ d.minFac < (d/d.minFac).minFac) ∧
      (Even (j+1) → d * d.minFac ^ 2 < D) ∧ prev (d/d.minFac))
  let P := @Finset.filter ℕ (fun d : ℕ => ∃ j : ℕ, Even j ∧ G j d) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D)
  let M := @Finset.filter ℕ (fun d : ℕ => ∃ j : ℕ, Odd j ∧ G j d) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D)
  obtain ⟨hd,hr,hx⟩ := ha n ((le_max_left _ _).trans hn)
  have bound := rosser_lower_level_length n D G (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) hd hr
  have toggle := rosser_lower_toggle_closure n D G (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  have step (j d : ℕ) (h : G (j+1) d) : 2 ≤ d ∧ d.minFac ^ 4 < n := ⟨h.1,h.2.1⟩
  have neg (d : ℕ) (h : ∃ i : ℕ, Odd i ∧ G i d) : d ∈ M := by
    obtain ⟨i,hi,hi'⟩ := h
    simp only [M, Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr (bound i d hi').1,i,hi,hi'⟩
  refine ⟨P,M,?_,?_,?_,?_,?_,?_,hx _ (hb n ((le_max_right _ _).trans hn))⟩
  · apply Finset.disjoint_left.mpr
    intro d hp hm
    simp only [P, Finset.mem_filter] at hp
    obtain ⟨_,j,hj,hj'⟩ := hp
    simp only [M, Finset.mem_filter] at hm
    obtain ⟨_,k,hk,hk'⟩ := hm
    have e := (bound j d hj').2 k hk'
    exact (Nat.not_even_iff_odd.mpr hk) (e ▸ hj)
  · intro d hd'
    simp only [P,M, Finset.mem_union, Finset.mem_filter] at hd'
    exact hd'.elim And.left And.left
  · simp only [P, Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr ⟨le_rfl,hd⟩,0,⟨0,rfl⟩,rfl⟩
  · intro d hm
    simp only [M, Finset.mem_filter] at hm
    obtain ⟨_,i,hi,h⟩ := hm
    cases i with
    | zero => exact ((Nat.not_even_iff_odd.mpr hi) (show Even 0 from ⟨0,rfl⟩)).elim
    | succ i => exact step i d h
  · intro d hp
    simp only [P, Finset.mem_filter] at hp
    obtain ⟨h0,i,_,h⟩ := hp
    refine ⟨(Finset.mem_Icc.mp h0).1,?_⟩
    cases i with
    | zero => exact Or.inl h
    | succ i => exact Or.inr (step i d h).2
  · intro d hp r hpr hsmall hmin
    simp only [P, Finset.mem_filter] at hp
    obtain ⟨_,i,hi,h⟩ := hp
    have ht := toggle i d hi h r hpr hsmall hmin
    split <;> rename_i e
    · rw [ite_eq_left e] at ht
      exact ⟨neg _ ht.1,ht.2⟩
    · rw [ite_eq_right e] at ht
      exact neg _ ht
#print axioms rosserGlueAudit
