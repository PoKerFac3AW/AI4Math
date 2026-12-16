import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
namespace BlueOrderFive
theorem bound (a b q v k Q S : ℕ) (hq : 5 ≤ q) (ha : q < a) (hv : 0 < v)
    (hs : 0 < S) (hs' : S < 2*v) (hk : 0 < k)
    (hd : Q ∣ (a^2+a+1)*S) (hb : b < 6*Q)
    (hl : 4*a^2*(q^4*v)^7*k^5 < b^8)
    (hu : b^3 ≤ 24*(q*Q)^2*(k+1)^2) :
    a^4*q^46*v^3 < 6262062317568*(Q.gcd (a^2+a+1))^11 := by
  let G := Q.gcd (a^2+a+1)
  have hg : 0 < G := Nat.gcd_pos_of_pos_right _ (by omega)
  have hq' : 0 < q := by omega
  have h1 : Q ≤ G*(2*v) := (Nat.le_of_dvd (show 0 < G*S by positivity)
    (Nat.dvd_gcd_mul_iff_dvd_mul.mpr hd)).trans (Nat.mul_le_mul_left _ hs'.le)
  have h2 : b ≤ 12*G*v := calc
    b ≤ 6*Q := hb.le
    _ ≤ 6*(G*(2*v)) := Nat.mul_le_mul_left _ h1
    _ = _ := by ring
  have h3 : b^3 ≤ 384*q^2*G^2*v^2*k^2 := calc
    _ ≤ 24*(q*Q)^2*(k+1)^2 := hu
    _ ≤ 24*(q*(G*(2*v)))^2*(2*k)^2 := by gcongr <;> omega
    _ = _ := by ring
  apply (Nat.mul_lt_mul_right (show 0 < 16*q^10*v^11*k^10 by positivity)).mp
  change _ < 6262062317568*G^11 * _
  calc
    _ = (4*a^2*(q^4*v)^7*k^5)^2 := by ring
    _ < (b^8)^2 := Nat.pow_lt_pow_left hl (by decide)
    _ = (b^3)^5*b := by ring
    _ ≤ (384*q^2*G^2*v^2*k^2)^5*(12*G*v) := by gcongr
    _ = _ := by ring
theorem small : ((List.range 20).all fun q => decide (q < 5) ||
    (List.range 708).all (fun a => decide ((a^2+a+1)%q^4 ≠ 0))) = true := by
  decide +kernel
theorem force (a q v Q e : ℕ) (hp : Nat.Prime q) (hq : 5 ≤ q) (ha : q < a)
    (h3d : q^3 ∣ a^2+a+1) (hv : 0 < v) (hd : Q ∣ q^e)
    (h : a^4*q^46*v^3 < 6262062317568*(Q.gcd (a^2+a+1))^11) :
    q^5 ∣ Q.gcd (a^2+a+1) := by
  let G := Q.gcd (a^2+a+1)
  have hg : G ∣ a^2+a+1 := Nat.gcd_dvd_right _ _
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp (dvd_trans (Nat.gcd_dvd_left Q (a^2+a+1)) hd)
  change G = q^j at he
  change _ < 6262062317568*G^11 at h
  by_cases h5 : 5 ≤ j
  · rw [show Q.gcd (a^2+a+1) = q^j from he]
    exact Nat.pow_dvd_pow _ h5
  have h0 : 0 < q := by omega
  by_cases h4 : j = 4
  · rw [h4] at he
    rw [he] at hg h
    have hlo : q^2 ≤ a := by
      have hj' := Nat.le_of_dvd (by positivity) hg
      by_contra! bad
      have ht : (a+1)^2 ≤ (q^2)^2 := Nat.pow_le_pow_left bad 2
      nlinarith
    have hlim : a^4*q^2 < 6262062317568 := by
      apply (Nat.mul_lt_mul_right (show 0 < q^44 by positivity)).mp
      calc
        _ = a^4*q^46*1 := by ring
        _ ≤ a^4*q^46*v^3 := by gcongr; exact Nat.one_le_pow _ _ hv
        _ < _ := by simpa only [← pow_mul] using h
    have hqa : q < 20 := by
      by_contra! bad
      have : 20^4 * 20^6 ≤ a^4*q^2 := by
        calc
          _ = ((20:ℕ)^2)^4*20^2 := by norm_num
          _ ≤ (q^2)^4*q^2 := by gcongr
          _ ≤ _ := by gcongr
      omega
    have haa : a < 708 := by
      by_contra! bad
      have : 708^4 * 5^2 ≤ a^4*q^2 := by gcongr
      omega
    have hu := List.all_eq_true.mp small q (List.mem_range.mpr hqa)
    simp [Nat.not_lt.mpr hq] at hu
    exact False.elim ((hu a haa) (Nat.mod_eq_zero_of_dvd hg))
  have h3 : G ≤ q^3 := he.le.trans (Nat.pow_le_pow_right h0 (by omega))
  have h6 : 7 ≤ q := by
    by_contra! hh
    interval_cases q
    · have he5 := dvd_trans (Nat.pow_dvd_pow 5 (show 1 ≤ 3 by decide)) h3d
      rw [pow_one] at he5
      have hh5 := Nat.mod_eq_zero_of_dvd he5
      rw [Nat.add_mod, Nat.add_mod (a^2) a 5, Nat.pow_mod a 2 5] at hh5
      have hu5 := Nat.mod_lt a (show 0<5 by decide)
      interval_cases a % 5 <;> norm_num at hh5
    · exact absurd hp (by decide)
  apply False.elim
  have hl : 6262062317568 * G^11 ≤ a^4*q^46*v^3 := by
    calc
      _ ≤ 6262062317568 * (q^3)^11 := by gcongr
      _ ≤ (7^4*7^13) * (q^3)^11 := by gcongr; norm_num
      _ ≤ (a^4*q^13) * (q^3)^11 := by gcongr <;> omega
      _ = a^4*q^46*1 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ hv
  exact (not_lt.mpr hl) h
end BlueOrderFive

