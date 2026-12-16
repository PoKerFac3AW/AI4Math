import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
theorem sieve_count : ∀ a h d : ℕ, 0 < d →
    |((((Finset.Ioc a (a+h)).filter (fun m => d ∣ m)).card:ℕ):ℝ) - (h:ℝ)/d| ≤ 1 := by
  intro a h d hd
  have hi : ((Finset.Ioc a (a+h)).filter (fun m => d ∣ m)).card =
      (Finset.Ioc (a/d) ((a+h)/d)).card := by
    symm
    apply Finset.card_bij (fun i _ => i*d)
    · intro i hi
      obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp l,
        (Nat.le_div_iff_mul_le hd).mp u⟩,dvd_mul_left _ _⟩
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_right hd e
    · intro m hm
      obtain ⟨hm,hdiv⟩ := Finset.mem_filter.mp hm
      obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hm
      have e := Nat.div_mul_cancel hdiv
      exact ⟨m/d, Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by rwa [e]),
        Nat.div_le_div_right u⟩,e⟩
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [hi, Nat.card_Ioc, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right a h))]
  have hh (b : ℕ) : (((b/d:ℕ):ℝ) * d ≤ (b:ℝ)) ∧
      (b:ℝ) < ((b/d:ℕ):ℝ) * d + d := by
    constructor
    · exact_mod_cast Nat.div_mul_le_self b d
    · have e := Nat.lt_mul_div_succ b hd
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d] at e
      exact_mod_cast e
  obtain ⟨l,u⟩ := hh a
  obtain ⟨l',u'⟩ := hh (a+h)
  rw [Nat.cast_add] at l' u'
  rw [abs_le]
  constructor <;> field_simp <;> linarith
#print axioms sieve_count
