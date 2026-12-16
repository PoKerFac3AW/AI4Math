import Mathlib
theorem p404_b45_affine : let M : ℕ := 5^17
let H : ℕ := 5^16
let c : ℕ → ZMod M := fun i => ((M-44).ascFactorial i : ℕ)
let d : ℕ → ZMod M := fun i => ((M+H-44).ascFactorial i : ℕ) - c i
∀ (n k : ℕ), 75 < n → n = k * H → ∀ L : List ℕ,
  (((L.map (n-45+1).ascFactorial).sum : ℕ) : ZMod M) =
    (L.map c).sum + k * (L.map d).sum := by
  intro M H c d n k hn hk
  have hsq : (H : ZMod M)^2 = 0 := by
    change (((5^16 : ℕ) : ZMod (5^17)))^2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    decide
  have hz : ((M-44 : ℕ) : ZMod M) = -44 := by
    rw [Nat.cast_sub (show 44 ≤ M by decide), ZMod.natCast_self]
    norm_num
  have hw : ((M+H-44 : ℕ) : ZMod M) = H-44 := by
    rw [Nat.cast_sub (show 44 ≤ M+H by decide), Nat.cast_add, ZMod.natCast_self]
    norm_num
  have hx : ((n-45+1 : ℕ) : ZMod M) = k*(H : ZMod M)-44 := by
    rw [Nat.cast_add,Nat.cast_sub (by omega),hk,Nat.cast_mul]
    norm_num
    ring
  have hl : ∀ i : ℕ, H * d i = 0 ∧
      (((n-45+1).ascFactorial i : ℕ) : ZMod M) = c i + k * d i := by
    intro i
    induction i with
    | zero => simp [c,d]
    | succ i ih =>
      have hc : c (i+1) = (-44 + i) * c i := by
        unfold c
        rw [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, hz]
      have hd : d (i+1) = (H-44+i)*(d i+c i)-c (i+1) := by
        unfold d
        rw [Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,hw,sub_add_cancel]
      rw [hd,hc,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,hx,ih.2]
      constructor
      · linear_combination (d i+c i)*hsq + (i-44 : ZMod M)*ih.1
      · linear_combination ((k : ZMod M)^2-k)*ih.1
  intro L
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih,(hl i).2]
    ring
#print axioms p404_b45_affine
theorem p404_b45_rotate : let R : ℕ := 5^11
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
#print axioms p404_b45_rotate
theorem p404_b45_glue (p404_b45_seeds : let M : ℕ := 5^17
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
    T.foldr (fun i x => step (w i) x) z = (1 <<< R)-1) : (∀ n : ℕ, 75 < n → 5^16 ∣ n → ∀ t : ℕ, (t % 15625 = 2747 ∨ t % 15625 = 3372 ∨ t % 15625 = 7747 ∨ t % 15625 = 8372) → ∃ S : List ℕ, S.Sublist ((List.range 45).map ((n-45+1).ascFactorial)) ∧ S.sum ≡ t [MOD 5^17]) := by
  have hf :
    let M : ℕ := 5^17
    let H : ℕ := 5^16
    let c : ℕ → ZMod M := fun i => ((M-44).ascFactorial i : ℕ)
    let d : ℕ → ZMod M := fun i => ((M+H-44).ascFactorial i : ℕ) - c i
    ∀ u : ℕ, u < M → (u % 15625 = 2747 ∨ u % 15625 = 3372 ∨ u % 15625 = 7747 ∨ u % 15625 = 8372) →
      ∃ L : List ℕ, L.Sublist (List.range 45) ∧ (L.map c).sum = (u : ZMod M) ∧
      (L.map d).sum = if u % 15625 = 7747 then (H : ZMod M) else 0 := by
    have hbits := p404_b45_rotate
    have hcvr := p404_b45_seeds
    intro M H c d u hu hr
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
      have mask : ∀ (m i : ℕ), i < m → ((1 <<< m)-1 : ℕ).testBit i = true := by
        intro m i h
        rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
        exact h
      rw [he]
      exact mask R _ hk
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
  have ha := p404_b45_affine
  intro n hn hd t ht
  let H : ℕ := 5^16
  let M : ℕ := 5^17
  obtain ⟨k,hk⟩ := hd
  have hnk : n = k*H := hk.trans (Nat.mul_comm _ _)
  let b := if t % 15625 = 7747 then 4 else 0
  let u := (t + b*n) % M
  have hu : u % 15625 = t % 15625 := by
    have h : 15625 ∣ n := dvd_trans (by decide : 15625 ∣ 5^16) (by exact ⟨k,hk⟩)
    unfold u
    rw [Nat.mod_mod_of_dvd _ (by decide : 15625 ∣ M), Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h b), Nat.add_zero,Nat.mod_mod]
  obtain ⟨L,hL,hc,he⟩ := hf u (Nat.mod_lt _ (by decide)) (by rw [hu]; exact ht)
  refine ⟨_,hL.map (n-45+1).ascFactorial,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,ha n k hn hnk L,hc,he,hu]
  have hcast : (u : ZMod M) = (t : ZMod M) + (b : ZMod M) * n := by
    unfold u
    rw [← ZMod.val_natCast,ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_mul]
  have hM : 5*(H : ZMod M) = 0 := by
    have hm : 5*H = M := by decide
    change ((5 : ℕ) : ZMod M) * H = 0
    rw [← Nat.cast_mul, hm, ZMod.natCast_self]
  rw [hcast, hnk, Nat.cast_mul]
  unfold b
  split
  · norm_num
    change (t : ZMod M) + 4 * (k * (H : ZMod M)) + k * (H : ZMod M) = t
    linear_combination (k : ZMod M)*hM
  · simp
#print axioms p404_b45_glue
