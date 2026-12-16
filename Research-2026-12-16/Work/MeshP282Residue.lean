import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.Basic

set_option warningAsError true

def relayP282D (a b : ℕ) : ℕ :=
  2 * (b / (2 * a)) + 1 + (if b % (2 * a) ≤ a then 0 else 2)

def relayP282First (a b : ℕ) : ℕ :=
  let d := relayP282D a b
  let u := a * d - b
  u / Nat.gcd u (a * (d % u)^2)

theorem relay_p282_no_numerator_one (b : ℕ) : ¬ (1 < b % (2 * 1)) := by
  have h := Nat.mod_lt b (by decide : 0 < 2)
  omega

theorem relay_p282_descent_two_residue_three (b : ℕ) (hb : b % 12 = 3) :
    relayP282First 2 (b % 24) < 2 := by
  have hlt : b % 24 < 24 := Nat.mod_lt b (by decide)
  have hmod : b % 24 % 12 = 3 := by
    rw [Nat.mod_mod_of_dvd b (by decide : 12 ∣ 24)]
    exact hb
  have h : b % 24 = 3 ∨ b % 24 = 15 := by omega
  rcases h with h | h <;> rw [h] <;> decide

#print axioms relay_p282_no_numerator_one
#print axioms relay_p282_descent_two_residue_three

def relayP282Period : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
  (fun _ prev a => if a = 0 then 1 else
    2*a*(Finset.range (2*a)).lcm (fun u => if u = 0 then prev 0 else u*u.divisors.lcm prev))

def relayP282Test : ℕ → ℕ × ℕ → ℕ := Nat.rec (motive := fun _ => ℕ × ℕ → ℕ) (fun z => z.1)
  (fun k prev z =>
    let w := if z.1 = 0 then z else
      let m := relayP282D z.1 z.2
      let u := z.1*m-z.2
      let g := Nat.gcd u (z.1*(Nat.mod m u)^2)
      (u/g,z.2*m/g)
    prev (w.1,Nat.mod w.2 (relayP282Period k w.1)))

theorem relay_p282_frozen_test_two_residue_three (b : ℕ) (hb : b % 12 = 3) :
    relayP282Test 1 (2, b % relayP282Period 1 2) < 2 := by
  have hperiod : relayP282Period 1 2 = 24 := by decide
  rw [hperiod]
  exact relay_p282_descent_two_residue_three b hb

#print axioms relay_p282_frozen_test_two_residue_three

theorem relay_p282_one_step_two_iff (b : ℕ) (hb : b % 4 = 3) :
    relayP282Test 1 (2, b % relayP282Period 1 2) < 2 ↔ b % 12 = 3 := by
  have hp : relayP282Period 1 2 = 24 := by decide
  rw [hp]
  have hlt : b % 24 < 24 := Nat.mod_lt b (by decide)
  have h4 : b % 24 % 4 = 3 := by
    rw [Nat.mod_mod_of_dvd b (by decide : 4 ∣ 24)]
    exact hb
  rw [← Nat.mod_mod_of_dvd b (by decide : 12 ∣ 24)]
  generalize hn : b % 24 = r at *
  interval_cases r <;> norm_num at h4 <;> decide

#print axioms relay_p282_one_step_two_iff
theorem relay_p282_two_descent_class_violates_gcd (b : ℕ) (hb : b % 12 = 3) :
    Nat.gcd (2 * relayP282D 2 b - b) (b * relayP282D 2 b) ≠ 1 := by
  have hb4 : b % 4 = 3 := by omega
  have hnum : 2 * relayP282D 2 b - b = 3 := by
    unfold relayP282D
    change 2 * (2 * (b / 4) + 1 + (if b % 4 ≤ 2 then 0 else 2)) - b = 3
    rw [hb4]
    norm_num
    omega
  have hb3 : 3 ∣ b := by omega
  have h3 : 3 ∣ Nat.gcd (2 * relayP282D 2 b - b) (b * relayP282D 2 b) :=
    Nat.dvd_gcd (by rw [hnum]) (dvd_mul_of_dvd_left hb3 _)
  intro h
  rw [h] at h3
  exact (by decide : ¬ 3 ∣ 1) h3

theorem relay_p282_two_no_one_step_of_frozen_gcd (b : ℕ) (hb : 2 < b % 4)
    (hg : Nat.gcd (2 * relayP282D 2 b - b) (b * relayP282D 2 b) = 1) :
    ¬ relayP282Test 1 (2, b % relayP282Period 1 2) < 2 := by
  intro hs
  have hb4 : b % 4 = 3 := by omega
  exact relay_p282_two_descent_class_violates_gcd b
    ((relay_p282_one_step_two_iff b hb4).mp hs) hg

#print axioms relay_p282_two_no_one_step_of_frozen_gcd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
theorem relay_p282_two_eleven_depth_five :
    relayP282Test 5 (2, 11 % relayP282Period 5 2) < 2 := by
  decide

#print axioms relay_p282_two_eleven_depth_five

set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
theorem relay_p282_two_depth_five_examples (b : ℕ)
    (hb : b = 11 ∨ b = 19 ∨ b = 23 ∨ b = 31 ∨ b = 59) :
    relayP282Test 5 (2, b % relayP282Period 5 2) < 2 := by
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide

#print axioms relay_p282_two_depth_five_examples

set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
theorem relay_p282_two_surviving_mod180 (b : ℕ)
    (hmod4 : 2 < b % 4)
    (hgcd : Nat.gcd (2 * relayP282D 2 b - b) (b * relayP282D 2 b) = 1)
    (h60 : ¬ (b % 60 = 7 ∨ b % 60 = 35 ∨ b % 60 = 47 ∨ b % 60 = 55))
    (h459 : ¬ (b % 4 = 3 ∧ (b % 5 = 1 ∨ b % 5 = 3 ∨ b % 5 = 4) ∧
      (b % 9 = 1 ∨ b % 9 = 2 ∨ b % 9 = 4 ∨ b % 9 = 5))) :
    b % 180 = 43 ∨ b % 180 = 71 ∨ b % 180 = 79 ∨
      b % 180 = 143 ∨ b % 180 = 151 ∨ b % 180 = 179 := by
  have hc : ∀ r : Fin 180, 2 < r.val % 4 → r.val % 12 ≠ 3 →
      (¬ (r.val % 60 = 7 ∨ r.val % 60 = 35 ∨ r.val % 60 = 47 ∨ r.val % 60 = 55)) →
      (¬ (r.val % 4 = 3 ∧ (r.val % 5 = 1 ∨ r.val % 5 = 3 ∨ r.val % 5 = 4) ∧
        (r.val % 9 = 1 ∨ r.val % 9 = 2 ∨ r.val % 9 = 4 ∨ r.val % 9 = 5))) →
      r.val = 43 ∨ r.val = 71 ∨ r.val = 79 ∨ r.val = 143 ∨ r.val = 151 ∨ r.val = 179 := by decide
  let r : Fin 180 := ⟨b % 180, Nat.mod_lt b (by decide)⟩
  have m4 : r.val % 4 = b % 4 := Nat.mod_mod_of_dvd b (by decide)
  have m12 : r.val % 12 = b % 12 := Nat.mod_mod_of_dvd b (by decide)
  have m60 : r.val % 60 = b % 60 := Nat.mod_mod_of_dvd b (by decide)
  have m5 : r.val % 5 = b % 5 := Nat.mod_mod_of_dvd b (by decide)
  have m9 : r.val % 9 = b % 9 := Nat.mod_mod_of_dvd b (by decide)
  exact hc r (m4 ▸ hmod4) (fun e => relay_p282_two_descent_class_violates_gcd b
    (m12.symm.trans e) hgcd) (by simpa only [m60] using h60)
    (by simpa only [m4, m5, m9] using h459)

#print axioms relay_p282_two_surviving_mod180

set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
theorem relay_p282_depth_five_twelve_representatives (b : ℕ)
    (hb : b = 151 ∨ b = 179 ∨ b = 259 ∨ b = 403 ∨ b = 431 ∨ b = 511 ∨
      b = 539 ∨ b = 683 ∨ b = 763 ∨ b = 791 ∨ b = 1043 ∨ b = 1159) :
    relayP282Test 5 (2, b % relayP282Period 5 2) = 1 := by
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

#print axioms relay_p282_depth_five_twelve_representatives

theorem relay_p282_period_dvd_step (k a u d : ℕ)
    (ha : 0 < a) (hu : 0 < u) (hult : u < 2 * a) (hdu : d ∣ u) :
    2 * a * (u * relayP282Period k d) ∣ relayP282Period (k + 1) a := by
  have ha0 : a ≠ 0 := Nat.ne_of_gt ha
  have hu0 : u ≠ 0 := Nat.ne_of_gt hu
  change 2 * a * (u * relayP282Period k d) ∣
    (if a = 0 then 1 else
      2 * a * (Finset.range (2 * a)).lcm
        (fun v => if v = 0 then relayP282Period k 0 else v * v.divisors.lcm (relayP282Period k)))
  rw [ite_eq_right ha0]
  apply Nat.mul_dvd_mul_left
  have hdmem : d ∈ u.divisors := Nat.mem_divisors.mpr ⟨hdu, hu0⟩
  have h1 : relayP282Period k d ∣ u.divisors.lcm (relayP282Period k) :=
    Finset.dvd_lcm hdmem
  have h2 : u * relayP282Period k d ∣ u * u.divisors.lcm (relayP282Period k) :=
    Nat.mul_dvd_mul_left u h1
  have h3 : (if u = 0 then relayP282Period k 0 else u * u.divisors.lcm (relayP282Period k)) ∣
      (Finset.range (2 * a)).lcm
        (fun v => if v = 0 then relayP282Period k 0 else v * v.divisors.lcm (relayP282Period k)) :=
    Finset.dvd_lcm (Finset.mem_range.mpr hult)
  rw [ite_eq_right hu0] at h3
  exact dvd_trans h2 h3

theorem relay_p282_dvd_P1_6 : 84 ∣ relayP282Period 1 6 := by
  have h := relay_p282_period_dvd_step 0 6 7 1 (by decide) (by decide) (by decide) (by decide)
  have h0 : relayP282Period 0 1 = 1 := rfl
  rw [h0] at h
  simpa using h

theorem relay_p282_dvd_P2_5 : 210 ∣ relayP282Period 2 5 := by
  have h := relay_p282_period_dvd_step 1 5 6 6 (by decide) (by decide) (by decide) (by decide)
  have hmul : 2 * 5 * (6 * 84) ∣ 2 * 5 * (6 * relayP282Period 1 6) :=
    Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ relay_p282_dvd_P1_6)
  exact dvd_trans (by decide : 210 ∣ 2 * 5 * (6 * 84)) (dvd_trans hmul h)

theorem relay_p282_dvd_P3_4 : 840 ∣ relayP282Period 3 4 := by
  have h := relay_p282_period_dvd_step 2 4 5 5 (by decide) (by decide) (by decide) (by decide)
  have hmul : 2 * 4 * (5 * 210) ∣ 2 * 4 * (5 * relayP282Period 2 5) :=
    Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ relay_p282_dvd_P2_5)
  exact dvd_trans (by decide : 840 ∣ 2 * 4 * (5 * 210)) (dvd_trans hmul h)

theorem relay_p282_dvd_P4_3 : 630 ∣ relayP282Period 4 3 := by
  have h := relay_p282_period_dvd_step 3 3 4 4 (by decide) (by decide) (by decide) (by decide)
  have hmul : 2 * 3 * (4 * 840) ∣ 2 * 3 * (4 * relayP282Period 3 4) :=
    Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ relay_p282_dvd_P3_4)
  exact dvd_trans (by decide : 630 ∣ 2 * 3 * (4 * 840)) (dvd_trans hmul h)

theorem relay_p282_dvd_P5_2 : 1260 ∣ relayP282Period 5 2 := by
  have h := relay_p282_period_dvd_step 4 2 3 3 (by decide) (by decide) (by decide) (by decide)
  have hmul : 2 * 2 * (3 * 630) ∣ 2 * 2 * (3 * relayP282Period 4 3) :=
    Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ relay_p282_dvd_P4_3)
  exact dvd_trans (by decide : 1260 ∣ 2 * 2 * (3 * 630)) (dvd_trans hmul h)


theorem relay_p282_depth_five_preserves_mod1260 (b : ℕ) :
    b % relayP282Period 5 2 % 1260 = b % 1260 :=
  Nat.mod_mod_of_dvd b relay_p282_dvd_P5_2

#print axioms relay_p282_period_dvd_step
#print axioms relay_p282_depth_five_preserves_mod1260

theorem relay_p282_step_congruence (a b c M : ℕ)
    (h : b % ((2*a)*M) = c % ((2*a)*M)) :
    relayP282D a b % M = relayP282D a c % M ∧
      (b * relayP282D a b) % M = (c * relayP282D a c) % M := by
  have hr : b % (2*a) = c % (2*a) := by
    have hdiv : 2*a ∣ (2*a)*M := dvd_mul_right _ _
    rw [← Nat.mod_mod_of_dvd b hdiv, ← Nat.mod_mod_of_dvd c hdiv, h]
  have hq : b / (2*a) % M = c / (2*a) % M := by
    rw [← Nat.mod_mul_right_div_self b (2*a) M, ← Nat.mod_mul_right_div_self c (2*a) M, h]
  have hb : b % M = c % M := by
    have hd : M ∣ (2*a)*M := dvd_mul_left _ _
    rw [← Nat.mod_mod_of_dvd b hd, ← Nat.mod_mod_of_dvd c hd, h]
  have hmul : (2 * (b / (2*a))) % M = (2 * (c / (2*a))) % M := by
    rw [Nat.mul_mod 2 (b/(2*a)) M, hq, ← Nat.mul_mod]
  have hd : relayP282D a b % M = relayP282D a c % M := by
    unfold relayP282D
    rw [hr]
    set k := if c % (2*a) ≤ a then 0 else 2
    rw [Nat.add_mod (2 * (b/(2*a)) + 1) k M, Nat.add_mod (2 * (c/(2*a)) + 1) k M]
    rw [Nat.add_mod (2 * (b/(2*a))) 1 M, Nat.add_mod (2 * (c/(2*a))) 1 M, hmul]
  refine ⟨hd, ?_⟩
  rw [Nat.mul_mod b (relayP282D a b) M, Nat.mul_mod c (relayP282D a c) M, hb, hd]

theorem relay_p282_step_raw_numerator (a b : ℕ) (h : a < b % (2*a)) :
    a * relayP282D a b - b = 3*a - b % (2*a) := by
  unfold relayP282D
  rw [ite_eq_right (not_le.mpr h)]
  have hscale : a * (2*(b/(2*a)) + 1 + 2) = 2*a*(b/(2*a)) + 3*a := by ring
  rw [hscale]
  have hb := Nat.mod_add_div b (2*a)
  omega

#print axioms relay_p282_step_congruence
#print axioms relay_p282_step_raw_numerator

theorem relay_p282_reduced_step_congruence (a b c u M : ℕ)
    (h : b % ((2*a)*(u*M)) = c % ((2*a)*(u*M))) :
    let g := Nat.gcd u (a * (relayP282D a b % u)^2)
    let g' := Nat.gcd u (a * (relayP282D a c % u)^2)
    g = g' ∧ u/g = u/g' ∧
      (b*relayP282D a b/g) % M = (c*relayP282D a c/g') % M := by
  dsimp only
  obtain ⟨hd, hb⟩ := relay_p282_step_congruence a b c (u*M) h
  have hud : u ∣ u*M := dvd_mul_right _ _
  have hmod : relayP282D a b % u = relayP282D a c % u := by
    rw [← Nat.mod_mod_of_dvd (relayP282D a b) hud,
      ← Nat.mod_mod_of_dvd (relayP282D a c) hud, hd]
  simp only [hmod, true_and]
  let g := Nat.gcd u (a * (relayP282D a c % u)^2)
  have hg : g ∣ u := Nat.gcd_dvd_left _ _
  have hgM : g*M ∣ u*M := Nat.mul_dvd_mul_right hg M
  have hb' : (b*relayP282D a b) % (g*M) = (c*relayP282D a c) % (g*M) := by
    rw [← Nat.mod_mod_of_dvd (b*relayP282D a b) hgM,
      ← Nat.mod_mod_of_dvd (c*relayP282D a c) hgM, hb]
  change (b*relayP282D a b/g) % M = (c*relayP282D a c/g) % M
  rw [← Nat.mod_mul_right_div_self (b*relayP282D a b) g M,
    ← Nat.mod_mul_right_div_self (c*relayP282D a c) g M, hb']

#print axioms relay_p282_reduced_step_congruence
