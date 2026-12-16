import Init
theorem blue4b : let R : Nat := 5^11
let step := fun (a x : Nat) => x ||| ((x <<< a) &&& ((1 <<< R)-1)) ||| (x >>> (R-a))
∀ (L : List Nat) (w : Nat → Nat) (z k : Nat), (∀ i ∈ L, w i < R) →
  (L.foldr (fun i x => step (w i) x) z).testBit k = true →
  ∃ (J : List Nat) (j : Nat), J.Sublist L ∧ z.testBit j = true ∧
    ∃ a : Nat, j + (J.map w).sum = k + R*a := by
  intro R step L w z
  induction L with
  | nil =>
    intro k _ h
    exact ⟨[],k,List.Sublist.refl _,h,0,by simp⟩
  | cons i L ih =>
    intro k hw h
    have hi := hw i (by simp)
    have ih' := fun l => ih l (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    simp only [List.foldr_cons,step,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.testBit_and,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with (h | ⟨⟨hk,h⟩,_⟩) | h
    · obtain ⟨J,j,hJ,hz,a,e⟩ := ih' k h
      exact ⟨J,j,hJ.cons i,hz,a,e⟩
    · obtain ⟨J,j,hJ,hz,a,e⟩ := ih' (k-w i) h
      exact ⟨i::J,j,hJ.cons₂ i,hz,a,by rw [List.map_cons,List.sum_cons]; omega⟩
    · obtain ⟨J,j,hJ,hz,a,e⟩ := ih' (R-w i+k) h
      exact ⟨i::J,j,hJ.cons₂ i,hz,a+1,by rw [List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]; omega⟩
#print axioms blue4b
