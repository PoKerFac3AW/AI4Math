import Mathlib
theorem blue4a : let M : ℕ := 5^17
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
#print axioms blue4a
theorem blue4g : (let M : ℕ := 5^17
let H : ℕ := 5^16
let c : ℕ → ZMod M := fun i => ((M-44).ascFactorial i : ℕ)
let d : ℕ → ZMod M := fun i => ((M+H-44).ascFactorial i : ℕ) - c i
∀ (n k : ℕ), 75 < n → n = k * H → ∀ L : List ℕ,
  (((L.map (n-45+1).ascFactorial).sum : ℕ) : ZMod M) =
    (L.map c).sum + k * (L.map d).sum) →
(let M : ℕ := 5^17
let H : ℕ := 5^16
let c : ℕ → ZMod M := fun i => ((M-44).ascFactorial i : ℕ)
let d : ℕ → ZMod M := fun i => ((M+H-44).ascFactorial i : ℕ) - c i
∀ u : ℕ, u < M → (u % 15625 = 2747 ∨ u % 15625 = 3372 ∨ u % 15625 = 7747 ∨ u % 15625 = 8372) →
  ∃ L : List ℕ, L.Sublist (List.range 45) ∧ (L.map c).sum = (u : ZMod M) ∧
  (L.map d).sum = if u % 15625 = 7747 then (H : ZMod M) else 0) →
(∀ n : ℕ, 75 < n → 5^16 ∣ n → ∀ t : ℕ, (t % 15625 = 2747 ∨ t % 15625 = 3372 ∨ t % 15625 = 7747 ∨ t % 15625 = 8372) → ∃ S : List ℕ, S.Sublist ((List.range 45).map ((n-45+1).ascFactorial)) ∧ S.sum ≡ t [MOD 5^17]) := by
  intro ha hf n hn hd t ht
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
#print axioms blue4g
example : ((1 : ℕ) <<< 48828125) >>> 48828125 = 1 := by decide +kernel
