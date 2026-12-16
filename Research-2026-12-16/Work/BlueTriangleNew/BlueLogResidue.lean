import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Ring
open Finset ArithmeticFunction
namespace BlueLogResidue
noncomputable section

def energy (N d : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ r ∈ range d, (∑ i ∈ range N, if i % d = r then u i else 0)^2

theorem expand (N d : ℕ) (hd : 0 < d) (u : ℕ → ℝ) :
    energy N d u = ∑ i ∈ range N, ∑ j ∈ range N,
      if i % d = j % d then u i * u j else 0 := by
  unfold energy
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (i % d) (mem_range.mpr (Nat.mod_lt i hd))]
  · simp [eq_comm, mul_comm]
  · intro r _ hr
    simp [Ne.symm hr]

lemma log_dist (N i j : ℕ) (hi : i < N) (hj : j < N) :
    Real.log (Nat.dist i j) = ∑ d ∈ Icc 1 N,
      if i % d = j % d ∧ i ≠ j then vonMangoldt d else 0 := by
  rw [← sum_filter, ← vonMangoldt_sum]
  suffices h : (Icc 1 N).filter (fun d => i % d = j % d ∧ i ≠ j) =
      (Nat.dist i j).divisors by rw [h]
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  have he : i % d = j % d ↔ d ∣ Nat.dist i j := by
    rcases le_total i j with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      exact Nat.modEq_iff_dvd' h
    · rw [Nat.dist_eq_sub_of_le_right h, eq_comm]
      exact Nat.modEq_iff_dvd' h
  rw [he]
  have hp : Nat.dist i j ≠ 0 ↔ i ≠ j := by unfold Nat.dist; omega
  have hN : Nat.dist i j ≤ N := by unfold Nat.dist; omega
  constructor
  · intro h
    exact ⟨h.2.1,hp.mpr h.2.2⟩
  · rintro ⟨h, hn⟩
    have hpos := Nat.pos_of_ne_zero hn
    exact ⟨⟨Nat.pos_of_dvd_of_pos h hpos, (Nat.le_of_dvd hpos h).trans hN⟩,
      h,hp.mp hn⟩

theorem log_residue (N : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ range N, ∑ j ∈ range N, Real.log (Nat.dist i j) * (u i * u j)) =
    ∑ d ∈ Icc 1 N, vonMangoldt d * (energy N d u - ∑ i ∈ range N, (u i)^2) := by
  calc
    _ = ∑ i ∈ range N, ∑ j ∈ range N, ∑ d ∈ Icc 1 N,
        (if i % d = j % d ∧ i ≠ j then vonMangoldt d else 0) * (u i * u j) := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      rw [log_dist N i j (mem_range.mp hi) (mem_range.mp hj), sum_mul]
    _ = _ := by
      conv_lhs => enter [2,i]; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [expand N d (mem_Icc.mp hd).1, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [show u i ^ 2 = ∑ j ∈ range N, if i = j then u i * u j else 0 by
        simp [hi, sq], ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases he : i = j
      · subst j; simp
      · simp [he, ite_mul, mul_ite]

#print axioms log_residue
end
end BlueLogResidue
