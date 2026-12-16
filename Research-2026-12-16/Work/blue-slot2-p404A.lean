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
#check List.Sublist.map
#check ZMod.natCast_eq_natCast_iff
#check ZMod.natCast_zmod_val
#check ZMod.val_natCast
#check ZMod.val_modEq
#check ZMod.val_add
#check ZMod.val_natCast_of_lt
