import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
theorem cofactor : ∀ n q : ℕ, 2 ≤ n → q.Prime → q ≤ n → n ≤ q^4 → (((Finset.Ioc (n^2) (n^2+2*n)).filter (fun m => n ≤ m.minFac ^ 4)).filter (fun m => q ∣ m)).card = ((Finset.Ioc (n^2/q) ((n^2+2*n)/q)).filter (fun t => n ≤ t.minFac ^ 4)).card := by
  intro n q hn hq hqn hrough
  have aux (t : ℕ) (ht : 1 < t) (ht' : n ≤ t.minFac ^ 4) :
      n ≤ (t*q).minFac ^ 4 := by
    let p := (t*q).minFac
    have hp : p.Prime := Nat.minFac_prime (show t*q ≠ 1 by nlinarith [hq.two_le])
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (t*q)) with hd|hd
    · exact ht'.trans (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd) _)
    · have he : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
      exact hrough.trans (Nat.pow_le_pow_left he.ge _)
  have big (t : ℕ) (ht : n^2 < t*q) : 1 < t := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right q h]
  symm
  apply Finset.card_bij (fun i _ => i*q)
  · intro t ht
    obtain ⟨hi,hh⟩ := Finset.mem_filter.mp ht
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hi
    have ll := (Nat.div_lt_iff_lt_mul hq.pos).mp l
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨ll, (Nat.le_div_iff_mul_le hq.pos).mp u⟩, aux t (big t ll) hh⟩, dvd_mul_left _ _⟩
  · intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_right hq.pos e
  · intro m hm
    obtain ⟨hm,hdiv⟩ := Finset.mem_filter.mp hm
    obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hm
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hi
    have e := Nat.div_mul_cancel hdiv
    have ht := big (m/q) (by rwa [e])
    have hp := Nat.minFac_prime (show m/q ≠ 1 by omega)
    have hd : (m/q).minFac ∣ m := (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hdiv)
    exact ⟨m/q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hq.pos).mpr (by rwa [e]),Nat.div_le_div_right u⟩,
      hh.trans (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd) _)⟩,e⟩
#print axioms cofactor
#check ArithmeticFunction.vonMangoldt_sum
#check Nat.mem_divisors
#check Real.log_le_sub_one_of_pos
#check Real.sqrt_lt
#check Real.lt_sqrt
#check Real.sqrt_lt'
