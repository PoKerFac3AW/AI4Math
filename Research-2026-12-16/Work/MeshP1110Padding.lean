import Lean

namespace MeshP1110Padding

universe u
variable {α : Type u}

private def best (edges : List α) (cost : α → Nat) (cap : Nat) : Nat :=
  edges.foldr (fun edge rest => min (cost edge) rest) cap

private theorem best_le_add_one (edges : List α) (base padded : α → Nat)
    (cap : Nat) (h : ∀ edge ∈ edges, padded edge ≤ base edge + 1) :
    best edges padded cap ≤ best edges base cap + 1 := by
  induction edges with
  | nil => simp [best]
  | cons edge edges ih =>
    simp only [best, List.foldr_cons]
    have hEdge := h edge (by simp)
    have hTail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change best edges padded cap ≤ best edges base cap + 1 at hTail
    change min (padded edge) (best edges padded cap) ≤
      min (base edge) (best edges base cap) + 1
    omega

private theorem best_le_of_mem (edges : List α) (cost : α → Nat) (cap : Nat)
    (edge : α) (h : edge ∈ edges) : best edges cost cap ≤ cost edge := by
  induction edges with
  | nil => simp at h
  | cons first rest ih =>
    change min (cost first) (best rest cost cap) ≤ cost edge
    rcases List.mem_cons.mp h with heq | hrest
    · subst edge
      exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih hrest)

theorem padding_branch (edges : List α) (base padded : α → Nat) (cap : Nat)
    (unchanged : best edges base cap = cap ∨
      ∃ edge ∈ edges, padded edge ≤ best edges base cap) :
    best edges padded cap ≤ best edges base cap := by
  rcases unchanged with hcap | ⟨edge, hmem, hcost⟩
  · rw [hcap]
    clear hcap
    induction edges with
    | nil => exact Nat.le_refl _
    | cons first rest ih =>
      exact Nat.le_trans (Nat.min_le_right _ _) ih
  · exact Nat.le_trans (best_le_of_mem edges padded cap edge hmem) hcost

theorem padding_four_branches {a b c d p q r s : Nat}
    (ha : p ≤ a + 1) (hb : q ≤ b) (hc : r ≤ c) (hd : s ≤ d)
    (hmod : (a + b + c + d) % 4 ≤ 2) :
    (p + q + r + s) / 4 ≤ (a + b + c + d) / 4 := by
  omega

theorem branch_increment_bound (edges : List α) (base padded : α → Nat)
    (cap : Nat) (h : ∀ edge ∈ edges, padded edge ≤ base edge + 1) :
    best edges padded cap ≤ best edges base cap + 1 :=
  best_le_add_one edges base padded cap h

theorem branch_eq_of_unchanged (edges : List α) (base padded : α → Nat)
    (cap : Nat) (h : ∀ edge ∈ edges, padded edge = base edge) :
    best edges padded cap = best edges base cap := by
  induction edges with
  | nil => rfl
  | cons edge edges ih =>
    have hEdge := h edge (List.mem_cons_self ..)
    have hTail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change min (padded edge) (best edges padded cap) =
      min (base edge) (best edges base cap)
    rw [hEdge, hTail]

theorem padding_sum_le (branches : List α) (base padded : α → Nat)
    (touches : α → Bool)
    (h : ∀ u ∈ branches, padded u ≤ base u + (if touches u then 1 else 0)) :
    (branches.map padded).sum ≤ (branches.map base).sum + (branches.filter touches).length := by
  induction branches with
  | nil => simp
  | cons u branches ih =>
    have hu := h u (List.mem_cons_self ..)
    have hTail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    cases hTouch : touches u <;>
      simp [hTouch, List.sum_cons] at hu ⊢ <;> omega

theorem split_coordinate (c : Fin 4) (i : Fin 524288) :
    (4 * i.val + c.val) % 4 = c.val ∧
      (4 * i.val + c.val) / 4 = i.val ∧ 4 * i.val + c.val < 2097152 := by
  have hc := c.isLt
  have hi := i.isLt
  omega

end MeshP1110Padding

#print axioms MeshP1110Padding.padding_branch
#print axioms MeshP1110Padding.padding_four_branches
#print axioms MeshP1110Padding.branch_increment_bound
#print axioms MeshP1110Padding.branch_eq_of_unchanged
#print axioms MeshP1110Padding.padding_sum_le
#print axioms MeshP1110Padding.split_coordinate
