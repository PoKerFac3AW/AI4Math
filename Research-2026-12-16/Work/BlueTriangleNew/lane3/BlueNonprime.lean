import BlueUnionTarget
open Finset BlueCenteredPhysical ArithmeticFunction
namespace TriangleSharp
noncomputable section

def nonprimeTop (N n : ℕ) : ℝ :=
  if N/2 < n ∧ ¬ Nat.Prime n then Real.log ((N:ℝ)/n)/Real.log n * vonMangoldt n else 0

lemma nonprime_top_row (N n : ℕ) (hn : 16 ≤ N) (h : n ≤ N) :
    0 ≤ nonprimeTop N n ∧ nonprimeTop N n ≤ loss 0 n := by
  unfold nonprimeTop
  split
  next q =>
    have a : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    have b : (0:ℝ) < n := by linarith
    have l := Real.log_pos a
    have x : (1:ℝ) ≤ N/n := (one_le_div b).mpr (by exact_mod_cast h)
    have y : (N:ℝ)/n ≤ n := by
      rw [div_le_iff₀ b]
      exact_mod_cast (show N ≤ n*n by nlinarith [show N ≤ 2*n by omega,show 2 ≤ n by omega])
    have u := Real.log_nonneg x
    have w : Real.log ((N:ℝ)/n)/Real.log n ≤ 1 :=
      (div_le_one l).mpr (Real.log_le_log (by linarith) y)
    have p : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have e : loss 0 n = vonMangoldt n := by simp [loss,raw,core,q.2]
    rw [e]
    exact ⟨by positivity,mul_le_of_le_one_left p w⟩
  next => exact ⟨le_rfl,loss_pos _ _⟩

theorem nonprime_top_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ N X h : ℕ, 16 ≤ N →
    power2 (fun i => if X < i then haar (nonprimeTop N) h i else 0) N ≤ C*N*h := by
  obtain ⟨A,ha,he⟩ := loss_mass
  refine ⟨4*A^2,by positivity,?_⟩
  intro N X h hn
  let g := fun i => if i ≤ N then nonprimeTop N i else 0
  have p (i : ℕ) : 0 ≤ g i := by
    unfold g
    split
    next q => exact (nonprime_top_row N i hn q).1
    next => exact le_rfl
  have a : (∑ i ∈ Icc 1 N, g i) ≤ A*Real.sqrt N := by
    rw [show Icc 1 N = Ioc 0 N by ext; simp; omega]
    apply le_trans _ (show (∑ i ∈ Ioc 0 N, loss 0 i) ≤ A*Real.sqrt N by simpa using he N 0)
    refine sum_le_sum fun i hi => ?_
    have u := (mem_Ioc.mp hi).2
    unfold g
    rw [ite_eq_left u]
    exact (nonprime_top_row N i hn u).2
  have e : energy (nonprimeTop N) N h = energy g N h := by
    unfold energy
    refine sum_congr rfl fun i _ => ?_
    congr 1
    unfold win
    exact sum_congr rfl fun j hj => by simp [g,(mem_Icc.mp hj).2]
  have t := pow_le_pow_left₀ (sum_nonneg fun i _ => p i) a 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at t
  apply le_trans (b:=power2 (haar (nonprimeTop N) h) N)
  · refine sum_le_sum fun i _ => ?_
    by_cases q : X < i <;> simp [q,sq_nonneg]
  apply (power_haar _ _ _).trans
  rw [e]
  linarith only [mass_energy N h g p,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) h)]

end
end TriangleSharp
#print axioms TriangleSharp.nonprime_top_cost
