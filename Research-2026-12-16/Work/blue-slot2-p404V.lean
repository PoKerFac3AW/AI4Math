import Mathlib
theorem blue4b : let R : ℕ := 5^11
let step := fun (a x : ℕ) => x ||| ((x <<< a) &&& ((1 <<< R)-1)) ||| (x >>> (R-a))
∀ (L : List ℕ) (w : ℕ → ℕ) (z k : ℕ), (∀ i ∈ L, w i < R) →
  (L.foldr (fun i x => step (w i) x) z).testBit k = true →
  ∃ (J : List ℕ) (j : ℕ), J.Sublist L ∧ z.testBit j = true ∧
    ∃ a : ℕ, j + (J.map w).sum = k + R*a := by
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
      exact ⟨i::J,j,hJ.cons_cons i,hz,a,by rw [List.map_cons,List.sum_cons]; omega⟩
    · obtain ⟨J,j,hJ,hz,a,e⟩ := ih' (R-w i+k) h
      exact ⟨i::J,j,hJ.cons_cons i,hz,a+1,by rw [List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]; omega⟩
#print axioms blue4b
theorem blue4v : (let R : ℕ := 5^11
let step := fun (a x : ℕ) => x ||| ((x <<< a) &&& ((1 <<< R)-1)) ||| (x >>> (R-a))
∀ (L : List ℕ) (w : ℕ → ℕ) (z k : ℕ), (∀ i ∈ L, w i < R) →
  (L.foldr (fun i x => step (w i) x) z).testBit k = true →
  ∃ (J : List ℕ) (j : ℕ), J.Sublist L ∧ z.testBit j = true ∧
    ∃ a : ℕ, j + (J.map w).sum = k + R*a) →
(let M : ℕ := 5^17
let H : ℕ := 5^16
let c : ℕ → ZMod M := fun i => ((M-44).ascFactorial i : ℕ)
let d : ℕ → ZMod M := fun i => ((M+H-44).ascFactorial i : ℕ) - c i
let R : ℕ := 5^11
let step := fun (a x : ℕ) => x ||| ((x <<< a) &&& ((1 <<< R)-1)) ||| (x >>> (R-a))
let T := (List.range 20).map (fun i => 25+i)
let w := fun i : ℕ => ((M-44).ascFactorial i % M) / 15625
∀ r : ℕ, (r = 2747 ∨ r = 3372 ∨ r = 7747 ∨ r = 8372) →
  ∃ z : ℕ, (∀ j : ℕ, z.testBit j = true →
    ∃ I : List ℕ, I.Sublist (List.range 25) ∧ (I.map c).sum = ((r + 15625*j : ℕ) : ZMod M) ∧
      (I.map d).sum = if r = 7747 then (H : ZMod M) else 0) ∧
    T.foldr (fun i x => step (w i) x) z = (1 <<< R)-1) →
let M : ℕ := 5^17
let H : ℕ := 5^16
let c : ℕ → ZMod M := fun i => ((M-44).ascFactorial i : ℕ)
let d : ℕ → ZMod M := fun i => ((M+H-44).ascFactorial i : ℕ) - c i
∀ u : ℕ, u < M → (u % 15625 = 2747 ∨ u % 15625 = 3372 ∨ u % 15625 = 7747 ∨ u % 15625 = 8372) →
  ∃ L : List ℕ, L.Sublist (List.range 45) ∧ (L.map c).sum = (u : ZMod M) ∧
  (L.map d).sum = if u % 15625 = 7747 then (H : ZMod M) else 0 := by
  intro hbits hcvr M H c d u hu hr
  let R : ℕ := 5^11
  let step := fun (a x : ℕ) => x ||| ((x <<< a) &&& ((1 <<< R)-1)) ||| (x >>> (R-a))
  let T := (List.range 20).map (fun i => 25+i)
  let w := fun i : ℕ => ((M-44).ascFactorial i % M) / 15625
  have ht : ∀ i ∈ T, w i < R ∧ c i = ((15625 * w i : ℕ) : ZMod M) ∧ d i = 0 := by
    have hk : ∀ i ∈ T, w i < R ∧ (M-44).ascFactorial i % M = (15625*w i)%M ∧
        (M+H-44).ascFactorial i % M = (M-44).ascFactorial i % M := by decide +kernel
    intro i hi
    obtain ⟨h,e,g⟩ := hk i hi
    exact ⟨h, (ZMod.natCast_eq_natCast_iff _ _ _).2 e,
      sub_eq_zero.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).2 g)⟩
  obtain ⟨z,hz,he⟩ := hcvr (u%15625) hr
  have hk : u / 15625 < R := by unfold M at hu; unfold R; omega
  have hp : (T.foldr (fun i x => step (w i) x) z).testBit (u/15625) = true := by
    rw [he,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hk
  obtain ⟨J,j,hJ,hj,a,ha⟩ := hbits T w z (u/15625) (fun i hi => (ht i hi).1) hp
  obtain ⟨I,hI,hi,hd⟩ := hz j hj
  have hsum : (J.map c).sum = ((15625 * (J.map w).sum : ℕ) : ZMod M) ∧ (J.map d).sum = 0 := by
    have hJT : ∀ i ∈ J, i ∈ T := fun _ h => hJ.subset h
    clear hJ ha
    induction J with
    | nil => simp
    | cons i J ih =>
      obtain ⟨h1,h2⟩ := ih (fun x h => hJT x (List.mem_cons_of_mem _ h))
      obtain ⟨_,h3,h4⟩ := ht i (hJT i (by simp))
      simp only [List.map_cons,List.sum_cons,h1,h2,h3,h4,Nat.mul_add,Nat.cast_add,add_zero,and_self]
  refine ⟨I++J, ?_, ?_, ?_⟩
  · rw [show 45 = 25+20 from rfl,List.range_add]
    exact hI.append hJ
  · rw [List.map_append,List.sum_append,hi,hsum.1,← Nat.cast_add]
    have h : u % 15625 + 15625*j + 15625*(J.map w).sum = u + M*a := by
      rw [Nat.add_assoc,← Nat.mul_add,ha,Nat.mul_add,← Nat.add_assoc,Nat.mod_add_div,← Nat.mul_assoc]
      rfl
    rw [h,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
  · rw [List.map_append,List.sum_append,hd,hsum.2,add_zero]
#print axioms blue4v
