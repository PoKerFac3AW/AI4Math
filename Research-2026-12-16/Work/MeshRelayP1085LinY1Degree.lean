import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Instances.Real.Lemmas

open MvPolynomial

theorem relay_linY1_degree (u v w : ℝ) :
    ((C u * X 1 - C v * X 0 - C w : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 1 := by
  have subBound (p q : MvPolynomial (Fin 2) ℝ) :
      (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
    rw [sub_eq_add_neg]
    have hneg : (-q).totalDegree = q.totalDegree := by
      unfold totalDegree
      have hs : (-q).support = q.support := by
        ext d
        simp [mem_support_iff]
      rw [hs]
    rw [← hneg]
    exact totalDegree_add p (-q)
  refine (subBound _ _).trans (max_le ?_ (by simp))
  refine (subBound _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X, zero_add, le_refl])
  · exact (totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X, zero_add, le_refl])

#print axioms relay_linY1_degree