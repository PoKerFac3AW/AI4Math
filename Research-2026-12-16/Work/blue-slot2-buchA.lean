import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
theorem rosser_prime_euler_identity : ∀ (S : Finset ℕ),
  let V := fun d : ℕ =>
    ∏ p ∈ S.filter (fun p => d = 1 ∨ p < d.minFac), (1 - 1/(p:ℝ));
  (∀ p ∈ S, p.Prime) → ∀ d : ℕ,
    V d + ∑ p ∈ S.filter (fun p => d = 1 ∨ p < d.minFac), V p / (p:ℝ) = 1 := by
  intro S V hprim d
  have aux (T : Finset ℕ) :
      (∏ p ∈ T, (1 - 1/(p:ℝ))) +
      (∑ p ∈ T, (∏ t ∈ T.filter (fun t => t < p), (1 - 1/(t:ℝ))) / (p:ℝ)) = 1 := by
    induction T using Finset.induction_on_max with
    | empty => simp
    | insert a T ht ih =>
      have hnot : a ∉ T := fun ha => (lt_irrefl a) (ht a ha)
      have hcut : (insert a T).filter (fun t => t < a) = T := by
        rw [Finset.filter_insert, ite_eq_right (lt_irrefl _)]
        exact Finset.filter_true_of_mem ht
      rw [Finset.prod_insert hnot, Finset.sum_insert hnot, hcut]
      have hh (p : ℕ) (hp : p ∈ T) :
          (insert a T).filter (fun t => t < p) = T.filter (fun t => t < p) := by
        rw [Finset.filter_insert, ite_eq_right (not_lt.mpr (ht p hp).le)]
      have hs : (∑ p ∈ T, (∏ t ∈ (insert a T).filter (fun t => t < p), (1 - 1/(t:ℝ))) / (p:ℝ)) =
          (∑ p ∈ T, (∏ t ∈ T.filter (fun t => t < p), (1 - 1/(t:ℝ))) / (p:ℝ)) :=
        Finset.sum_congr rfl fun p hp => by rw [hh p hp]
      rw [hs]
      refine Eq.trans ?_ ih
      ring
  let T := S.filter (fun p => d = 1 ∨ p < d.minFac)
  refine Eq.trans ?_ (aux T)
  apply congrArg ((V d) + ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hps,hcut⟩ := Finset.mem_filter.mp hp
  have hp' := hprim p hps
  have h : T.filter (fun t => t < p) = S.filter (fun t => p = 1 ∨ t < p.minFac) := by
    ext t
    simp only [T, Finset.mem_filter, hp'.minFac_eq, hp'.ne_one, false_or]
    exact ⟨fun e => ⟨e.1.1,e.2⟩, fun e => ⟨⟨e.1,hcut.imp_right (lt_trans e.2)⟩,e.2⟩⟩
  rw [h]
#print axioms rosser_prime_euler_identity

