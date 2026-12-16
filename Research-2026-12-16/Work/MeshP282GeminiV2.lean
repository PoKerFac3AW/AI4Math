/-
Task ID: L-erdos-p282
Node ID: p282_residue_cover_outside_odd_mod8_7_quadratic
Version: v2 (修复原稿任意分母同余类传递编译错误，并补全通用周期定理)
Allowed Imports: ["Mathlib"]
Source Check:
  - 复用本机 Codex 已严格核验的 relayP282D / relayP282Period / relayP282Test、
    relay_p282_two_surviving_mod180、relay_p282_period_dvd_step、
    relay_p282_dvd_P1_6 ~ relay_p282_dvd_P5_2、relay_p282_step_congruence、
    relay_p282_step_raw_numerator。
Proof Summary:
  1. 通用任意步周期定理 relay_p282_test_periodic：
     对任意 k, a, b, c : ℕ，若 b % P(k, a) = c % P(k, a)，则
     relayP282Test k (a, b) = relayP282Test k (a, c)。
     （按 k 归纳，完整保留约分 gcd 并通过 Nat.mod_mul_right_div_self 接到下一层周期 P(k, u / g)。）
  2. 彻底修复原稿中 5 步同余传递的编译问题：
     引入 relay_p282_D_linear，并将每一步的 (b * m) % M_out 全部改为显式二次多项式 ring 恒等式
     + Nat.mul_add_mod，完全避免非线性 omega 与乘积取模歧义，严格闭合：
       - Step 5 (a = 6, b % 84 = 35) → 1
       - Step 4 (a = 5, b % 210 = 119) → 1
       - Step 3 (a = 4, b % 840 = 119) → 1
       - Step 2 (a = 3, b % 1260 ∈ {287, 539, 917, 1169}) → 1
       - Step 1 (a = 2, 全部 12 条模 1260 幸存算术级数) → 1
  3. 主定理 relay_p282_two_depth5_of_frozen_mod7：
     对任意满足冻结 a = 2 条件且 b % 7 ∈ {0, 4} 的分母 b，严格证明
       ∃ k : ℕ, relayP282Test k (2, b % relayP282Period k 2) < 2。
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.Basic
set_option warningAsError true

section
namespace ProofMesh.Node_p282_residue_cover_outside_odd_mod8_7_quadratic

def relayP282D (a b : ℕ) : ℕ :=
  2 * (b / (2 * a)) + 1 + (if b % (2 * a) ≤ a then 0 else 2)

def relayP282Period : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev a => if a = 0 then 1 else
      2 * a * (Finset.range (2 * a)).lcm (fun u => if u = 0 then prev 0 else u * u.divisors.lcm prev))

def relayP282Test : ℕ → ℕ × ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ → ℕ) (fun z => z.1)
    (fun k prev z =>
      let w := if z.1 = 0 then z else
        let m := relayP282D z.1 z.2
        let u := z.1 * m - z.2
        let g := Nat.gcd u (z.1 * (Nat.mod m u) ^ 2)
        (u / g, z.2 * m / g)
      prev (w.1, Nat.mod w.2 (relayP282Period k w.1)))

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
      r.val = 43 ∨ r.val = 71 ∨ r.val = 79 ∨ r.val = 143 ∨ r.val = 151 ∨ r.val = 179 := by
    decide
  let r : Fin 180 := ⟨b % 180, Nat.mod_lt b (by decide)⟩
  have m4 : r.val % 4 = b % 4 := Nat.mod_mod_of_dvd b (by decide)
  have m12 : r.val % 12 = b % 12 := Nat.mod_mod_of_dvd b (by decide)
  have m60 : r.val % 60 = b % 60 := Nat.mod_mod_of_dvd b (by decide)
  have m5 : r.val % 5 = b % 5 := Nat.mod_mod_of_dvd b (by decide)
  have m9 : r.val % 9 = b % 9 := Nat.mod_mod_of_dvd b (by decide)
  exact hc r (m4 ▸ hmod4) (fun e => relay_p282_two_descent_class_violates_gcd b
    (m12.symm.trans e) hgcd) (by simpa only [m60] using h60)
    (by simpa only [m4, m5, m9] using h459)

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

theorem relay_p282_dvd_P4_3 : 1260 ∣ relayP282Period 4 3 := by
  have h := relay_p282_period_dvd_step 3 3 4 4 (by decide) (by decide) (by decide) (by decide)
  have hmul : 2 * 3 * (4 * 840) ∣ 2 * 3 * (4 * relayP282Period 3 4) :=
    Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ relay_p282_dvd_P3_4)
  exact dvd_trans (by decide : 1260 ∣ 2 * 3 * (4 * 840)) (dvd_trans hmul h)

theorem relay_p282_dvd_P5_2 : 1260 ∣ relayP282Period 5 2 := by
  have h := relay_p282_period_dvd_step 4 2 3 3 (by decide) (by decide) (by decide) (by decide)
  have hmul : 2 * 2 * (3 * 1260) ∣ 2 * 2 * (3 * relayP282Period 4 3) :=
    Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ relay_p282_dvd_P4_3)
  exact dvd_trans (by decide : 1260 ∣ 2 * 2 * (3 * 1260)) (dvd_trans hmul h)

theorem relay_p282_step_congruence (a b c M : ℕ)
    (h : b % ((2 * a) * M) = c % ((2 * a) * M)) :
    relayP282D a b % M = relayP282D a c % M ∧
      (b * relayP282D a b) % M = (c * relayP282D a c) % M := by
  have hr : b % (2 * a) = c % (2 * a) := by
    have hdiv : 2 * a ∣ (2 * a) * M := dvd_mul_right _ _
    rw [← Nat.mod_mod_of_dvd b hdiv, ← Nat.mod_mod_of_dvd c hdiv, h]
  have hq : b / (2 * a) % M = c / (2 * a) % M := by
    rw [← Nat.mod_mul_right_div_self b (2 * a) M, ← Nat.mod_mul_right_div_self c (2 * a) M, h]
  have hb : b % M = c % M := by
    have hd : M ∣ (2 * a) * M := dvd_mul_left _ _
    rw [← Nat.mod_mod_of_dvd b hd, ← Nat.mod_mod_of_dvd c hd, h]
  have hmul : (2 * (b / (2 * a))) % M = (2 * (c / (2 * a))) % M := by
    rw [Nat.mul_mod 2 (b / (2 * a)) M, hq, ← Nat.mul_mod]
  have hd : relayP282D a b % M = relayP282D a c % M := by
    unfold relayP282D
    rw [hr]
    set k := if c % (2 * a) ≤ a then 0 else 2
    rw [Nat.add_mod (2 * (b / (2 * a)) + 1) k M, Nat.add_mod (2 * (c / (2 * a)) + 1) k M]
    rw [Nat.add_mod (2 * (b / (2 * a))) 1 M, Nat.add_mod (2 * (c / (2 * a))) 1 M, hmul]
  refine ⟨hd, ?_⟩
  rw [Nat.mul_mod b (relayP282D a b) M, Nat.mul_mod c (relayP282D a c) M, hb, hd]

theorem relay_p282_step_raw_numerator (a b : ℕ) (h : a < b % (2 * a)) :
    a * relayP282D a b - b = 3 * a - b % (2 * a) := by
  unfold relayP282D
  rw [ite_eq_right (not_le.mpr h)]
  have hscale : a * (2 * (b / (2 * a)) + 1 + 2) = 2 * a * (b / (2 * a)) + 3 * a := by ring
  rw [hscale]
  have hb := Nat.mod_add_div b (2 * a)
  omega

theorem relay_p282_step_raw_numerator_le (a b : ℕ) (h : b % (2 * a) ≤ a) :
    a * relayP282D a b - b = a - b % (2 * a) := by
  unfold relayP282D
  rw [ite_eq_left h]
  have hscale : a * (2 * (b / (2 * a)) + 1 + 0) = 2 * a * (b / (2 * a)) + a := by ring
  rw [hscale]
  have hb := Nat.mod_add_div b (2 * a)
  omega

theorem relay_p282_period_zero (k : ℕ) : relayP282Period k 0 = 1 := by
  cases k <;> rfl

/-- 通用任意步周期定理：test k (a, b) 仅依赖 b mod P(k, a)，完整保留约分 gcd 并递推至下一层周期。 -/
theorem relay_p282_test_periodic (k : ℕ) :
    ∀ a b c : ℕ, b % relayP282Period k a = c % relayP282Period k a →
      relayP282Test k (a, b) = relayP282Test k (a, c) := by
  induction k with
  | zero =>
    intro a b c _
    rfl
  | succ k ih =>
    intro a b c h
    change
      relayP282Test k
        (let w := if a = 0 then (a, b) else
            let m := relayP282D a b
            let u := a * m - b
            let g := Nat.gcd u (a * (m % u) ^ 2)
            (u / g, b * m / g); (w.1, w.2 % relayP282Period k w.1)) =
      relayP282Test k
        (let w := if a = 0 then (a, c) else
            let m := relayP282D a c
            let u := a * m - c
            let g := Nat.gcd u (a * (m % u) ^ 2)
            (u / g, c * m / g); (w.1, w.2 % relayP282Period k w.1))
    dsimp only
    by_cases ha0 : a = 0
    · subst ha0
      simp [relay_p282_period_zero, Nat.mod_one]
    · have ha : 0 < a := Nat.pos_of_ne_zero ha0
      rw [ite_eq_right ha0, ite_eq_right ha0]
      have h2a_dvd : 2 * a ∣ relayP282Period (k + 1) a := by
        change 2 * a ∣ (if a = 0 then 1 else
          2 * a * (Finset.range (2 * a)).lcm
            (fun v => if v = 0 then relayP282Period k 0 else v * v.divisors.lcm (relayP282Period k)))
        rw [ite_eq_right ha0]
        exact dvd_mul_right _ _
      have hmod2a : b % (2 * a) = c % (2 * a) := by
        rw [← Nat.mod_mod_of_dvd b h2a_dvd, ← Nat.mod_mod_of_dvd c h2a_dvd, h]
      have hu_eq : a * relayP282D a b - b = a * relayP282D a c - c := by
        by_cases hle : b % (2 * a) ≤ a
        · rw [relay_p282_step_raw_numerator_le a b hle,
            relay_p282_step_raw_numerator_le a c (hmod2a ▸ hle), hmod2a]
        · have hgt : a < b % (2 * a) := not_le.mp hle
          rw [relay_p282_step_raw_numerator a b hgt,
            relay_p282_step_raw_numerator a c (hmod2a ▸ hgt), hmod2a]
      have hu_lt : a * relayP282D a b - b < 2 * a := by
        by_cases hle : b % (2 * a) ≤ a
        · rw [relay_p282_step_raw_numerator_le a b hle]
          omega
        · have hgt : a < b % (2 * a) := not_le.mp hle
          rw [relay_p282_step_raw_numerator a b hgt]
          omega
      set u := a * relayP282D a b - b
      by_cases hu0 : u = 0
      · rw [← hu_eq, hu0]
        simp only [Nat.zero_div, relay_p282_period_zero, Nat.mod_one]
      · let M := u * u.divisors.lcm (relayP282Period k)
        have h2aM : 2 * a * M ∣ relayP282Period (k + 1) a := by
          change 2 * a * M ∣ (if a = 0 then 1 else
            2 * a * (Finset.range (2 * a)).lcm
              (fun v => if v = 0 then relayP282Period k 0 else v * v.divisors.lcm (relayP282Period k)))
          rw [ite_eq_right ha0]
          apply Nat.mul_dvd_mul_left
          have hmem : u ∈ Finset.range (2 * a) := Finset.mem_range.mpr hu_lt
          have hlcm := Finset.dvd_lcm (f := fun v =>
            if v = 0 then relayP282Period k 0 else v * v.divisors.lcm (relayP282Period k)) hmem
          rw [ite_eq_right hu0] at hlcm
          exact hlcm
        have hM : b % ((2 * a) * M) = c % ((2 * a) * M) := by
          rw [← Nat.mod_mod_of_dvd b h2aM, ← Nat.mod_mod_of_dvd c h2aM, h]
        obtain ⟨hdM, hbmM⟩ := relay_p282_step_congruence a b c M hM
        have hdu : relayP282D a b % u = relayP282D a c % u := by
          have hudvd : u ∣ M := dvd_mul_right _ _
          exact (Nat.mod_mod_of_dvd (relayP282D a b) hudvd).symm.trans ((congrArg (· % u) hdM).trans (Nat.mod_mod_of_dvd (relayP282D a c) hudvd))
        have hg_eq :
            Nat.gcd u (a * (relayP282D a b % u) ^ 2) =
            Nat.gcd u (a * (relayP282D a c % u) ^ 2) := by
          rw [hdu]
        set g := Nat.gcd u (a * (relayP282D a b % u) ^ 2)
        set a' := u / g
        have hg_dvd : g ∣ u := Nat.gcd_dvd_left _ _
        have ha'_dvd : a' ∣ u := Nat.div_dvd_of_dvd hg_dvd
        have hP_dvd : relayP282Period k a' ∣ u.divisors.lcm (relayP282Period k) :=
          Finset.dvd_lcm (Nat.mem_divisors.mpr ⟨ha'_dvd, hu0⟩)
        have hgP_dvd : g * relayP282Period k a' ∣ M :=
          Nat.mul_dvd_mul hg_dvd hP_dvd
        have hbm_gP :
            (b * relayP282D a b) % (g * relayP282Period k a') =
            (c * relayP282D a c) % (g * relayP282Period k a') := by
          exact (Nat.mod_mod_of_dvd (b * relayP282D a b) hgP_dvd).symm.trans ((congrArg (· % (g * relayP282Period k a')) hbmM).trans (Nat.mod_mod_of_dvd (c * relayP282D a c) hgP_dvd))
        have hnext :
            (b * relayP282D a b / g) % relayP282Period k a' =
            (c * relayP282D a c / g) % relayP282Period k a' := by
          rw [← Nat.mod_mul_right_div_self (b * relayP282D a b) g (relayP282Period k a'),
            ← Nat.mod_mul_right_div_self (c * relayP282D a c) g (relayP282Period k a'),
            hbm_gP]
        rw [← hu_eq, ← hg_eq]
        apply ih a'
        rw [Nat.mod_mod, Nat.mod_mod]
        exact hnext

/-- 线性表示下的单步 d(a, b) 精确公式。 -/
theorem relay_p282_D_linear (a c r q : ℕ) (ha : 0 < a) (hgt : a < r % (2 * a)) :
    relayP282D a (2 * a * c * q + r) = 2 * (c * q + r / (2 * a)) + 3 := by
  unfold relayP282D
  have h2a : 0 < 2 * a := by omega
  have hmod : (2 * a * c * q + r) % (2 * a) = r % (2 * a) := by
    rw [mul_assoc, Nat.mul_add_mod]
  have hdiv : (2 * a * c * q + r) / (2 * a) = c * q + r / (2 * a) := by
    rw [mul_assoc, Nat.mul_add_div h2a]
  rw [hmod, hdiv, ite_eq_right (not_le.mpr hgt)]

/-- 第 5 步（a = 6 → 1）：任意 b ≡ 35 (mod 84) 一步直降至 1。 -/
theorem relay_p282_step_a6_mod84 (b : ℕ) (hb : b % 84 = 35) :
    relayP282Test 1 (6, b) = 1 := by
  set q := b / 84
  have hb_eq : b = 2 * 6 * 7 * q + 35 := by omega
  have hd : relayP282D 6 b = 14 * q + 7 := by
    rw [hb_eq, relay_p282_D_linear 6 7 35 q (by decide) (by decide)]
    omega
  have hu : 6 * relayP282D 6 b - b = 7 := by omega
  have hm7 : relayP282D 6 b % 7 = 0 := by omega
  change (let w := if (6 : ℕ) = 0 then (6, b) else
      let m := relayP282D 6 b
      let u := 6 * m - b
      let g := Nat.gcd u (6 * (m % u) ^ 2)
      (u / g, b * m / g)
    w.1) = 1
  dsimp only
  rw [ite_eq_right (by decide : (6 : ℕ) ≠ 0), hu, hm7]
  rfl

/-- 第 4 步（a = 5 → 6 → 1）：任意 b ≡ 119 (mod 210) 两步降至 1。 -/
theorem relay_p282_step_a5_mod210 (b : ℕ) (hb : b % 210 = 119) :
    relayP282Test 2 (5, b) = 1 := by
  set q := b / 210
  have hb_eq : b = 2 * 5 * 21 * q + 119 := by omega
  have hd : relayP282D 5 b = 42 * q + 25 := by
    rw [hb_eq, relay_p282_D_linear 5 21 119 q (by decide) (by decide)]
    omega
  have hu : 5 * relayP282D 5 b - b = 6 := by omega
  have hm6 : relayP282D 5 b % 6 = 1 := by omega
  have hg : Nat.gcd 6 (5 * (relayP282D 5 b % 6) ^ 2) = 1 := by rw [hm6]; decide
  have hbm_poly : b * relayP282D 5 b = 84 * (105 * q ^ 2 + 122 * q + 35) + 35 := by
    rw [hd, hb_eq]; ring
  have hbm84 : (b * relayP282D 5 b) % 84 = 35 := by
    rw [hbm_poly, Nat.mul_add_mod]
  have hred : (b * relayP282D 5 b % relayP282Period 1 6) % 84 = 35 := by
    rw [Nat.mod_mod_of_dvd _ relay_p282_dvd_P1_6]; exact hbm84
  change relayP282Test 1
    (let w := if (5 : ℕ) = 0 then (5, b) else
        let m := relayP282D 5 b
        let u := 5 * m - b
        let g := Nat.gcd u (5 * (m % u) ^ 2)
        (u / g, b * m / g); (w.1, w.2 % relayP282Period 1 w.1)) = 1
  dsimp only
  rw [ite_eq_right (by decide : (5 : ℕ) ≠ 0), hu, hg]
  simpa using relay_p282_step_a6_mod84 (b * relayP282D 5 b % relayP282Period 1 6) hred

/-- 第 3 步（a = 4 → 5 → 6 → 1）：任意 b ≡ 119 (mod 840) 三步降至 1。 -/
theorem relay_p282_step_a4_mod840 (b : ℕ) (hb : b % 840 = 119) :
    relayP282Test 3 (4, b) = 1 := by
  set q := b / 840
  have hb_eq : b = 2 * 4 * 105 * q + 119 := by omega
  have hd : relayP282D 4 b = 210 * q + 31 := by
    rw [hb_eq, relay_p282_D_linear 4 105 119 q (by decide) (by decide)]
    omega
  have hu : 4 * relayP282D 4 b - b = 5 := by omega
  have hm5 : relayP282D 4 b % 5 = 1 := by omega
  have hg : Nat.gcd 5 (4 * (relayP282D 4 b % 5) ^ 2) = 1 := by rw [hm5]; decide
  have hbm_poly : b * relayP282D 4 b = 210 * (840 * q ^ 2 + 243 * q + 17) + 119 := by
    rw [hd, hb_eq]; ring
  have hbm210 : (b * relayP282D 4 b) % 210 = 119 := by
    rw [hbm_poly, Nat.mul_add_mod]
  have hred : (b * relayP282D 4 b % relayP282Period 2 5) % 210 = 119 := by
    rw [Nat.mod_mod_of_dvd _ relay_p282_dvd_P2_5]; exact hbm210
  change relayP282Test 2
    (let w := if (4 : ℕ) = 0 then (4, b) else
        let m := relayP282D 4 b
        let u := 4 * m - b
        let g := Nat.gcd u (4 * (m % u) ^ 2)
        (u / g, b * m / g); (w.1, w.2 % relayP282Period 2 w.1)) = 1
  dsimp only
  rw [ite_eq_right (by decide : (4 : ℕ) ≠ 0), hu, hg]
  simpa using relay_p282_step_a5_mod210 (b * relayP282D 4 b % relayP282Period 2 5) hred

/-- 第 2 步（a = 3 → 4 → 5 → 6 → 1）：覆盖模 1260 的全部 4 个中间类 {287, 539, 917, 1169}。 -/
theorem relay_p282_step_a3_mod1260 (b : ℕ)
    (hb : b % 1260 = 287 ∨ b % 1260 = 539 ∨ b % 1260 = 917 ∨ b % 1260 = 1169) :
    relayP282Test 4 (3, b) = 1 := by
  set q := b / 1260
  have hstep : 3 * relayP282D 3 b - b = 4 ∧
      Nat.gcd 4 (3 * (relayP282D 3 b % 4) ^ 2) = 1 ∧
      (b * relayP282D 3 b) % 840 = 119 := by
    rcases hb with h | h | h | h
    · have hb_eq : b = 2 * 3 * 210 * q + 287 := by omega
      have hd : relayP282D 3 b = 420 * q + 97 := by
        rw [hb_eq, relay_p282_D_linear 3 210 287 q (by decide) (by decide)]; omega
      have hm4 : relayP282D 3 b % 4 = 1 := by omega
      have hpoly : b * relayP282D 3 b = 840 * (630 * q ^ 2 + 289 * q + 33) + 119 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm4]; decide, by rw [hpoly, Nat.mul_add_mod]⟩
    · have hb_eq : b = 2 * 3 * 210 * q + 539 := by omega
      have hd : relayP282D 3 b = 420 * q + 181 := by
        rw [hb_eq, relay_p282_D_linear 3 210 539 q (by decide) (by decide)]; omega
      have hm4 : relayP282D 3 b % 4 = 1 := by omega
      have hpoly : b * relayP282D 3 b = 840 * (630 * q ^ 2 + 541 * q + 116) + 119 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm4]; decide, by rw [hpoly, Nat.mul_add_mod]⟩
    · have hb_eq : b = 2 * 3 * 210 * q + 917 := by omega
      have hd : relayP282D 3 b = 420 * q + 307 := by
        rw [hb_eq, relay_p282_D_linear 3 210 917 q (by decide) (by decide)]; omega
      have hm4 : relayP282D 3 b % 4 = 3 := by omega
      have hpoly : b * relayP282D 3 b = 840 * (630 * q ^ 2 + 919 * q + 335) + 119 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm4]; decide, by rw [hpoly, Nat.mul_add_mod]⟩
    · have hb_eq : b = 2 * 3 * 210 * q + 1169 := by omega
      have hd : relayP282D 3 b = 420 * q + 391 := by
        rw [hb_eq, relay_p282_D_linear 3 210 1169 q (by decide) (by decide)]; omega
      have hm4 : relayP282D 3 b % 4 = 3 := by omega
      have hpoly : b * relayP282D 3 b = 840 * (630 * q ^ 2 + 1171 * q + 544) + 119 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm4]; decide, by rw [hpoly, Nat.mul_add_mod]⟩
  obtain ⟨hu, hg, hbm840⟩ := hstep
  have hred : (b * relayP282D 3 b % relayP282Period 3 4) % 840 = 119 := by
    rw [Nat.mod_mod_of_dvd _ relay_p282_dvd_P3_4]; exact hbm840
  change relayP282Test 3
    (let w := if (3 : ℕ) = 0 then (3, b) else
        let m := relayP282D 3 b
        let u := 3 * m - b
        let g := Nat.gcd u (3 * (m % u) ^ 2)
        (u / g, b * m / g); (w.1, w.2 % relayP282Period 3 w.1)) = 1
  dsimp only
  rw [ite_eq_right (by decide : (3 : ℕ) ≠ 0), hu, hg]
  simpa using relay_p282_step_a4_mod840 (b * relayP282D 3 b % relayP282Period 3 4) hred

/-- 第 1 步（a = 2 → 3 → 4 → 5 → 6 → 1）：覆盖全部 12 条模 1260 幸存算术级数。 -/
theorem relay_p282_step_a2_mod1260 (b : ℕ)
    (hb : b % 1260 = 151 ∨ b % 1260 = 179 ∨ b % 1260 = 259 ∨ b % 1260 = 403 ∨
      b % 1260 = 431 ∨ b % 1260 = 511 ∨ b % 1260 = 539 ∨ b % 1260 = 683 ∨
      b % 1260 = 763 ∨ b % 1260 = 791 ∨ b % 1260 = 1043 ∨ b % 1260 = 1159) :
    relayP282Test 5 (2, b % relayP282Period 5 2) = 1 := by
  set b0 := b % relayP282Period 5 2
  have hb0_mod : b0 % 1260 = b % 1260 := Nat.mod_mod_of_dvd b relay_p282_dvd_P5_2
  rw [← hb0_mod] at hb
  set q := b0 / 1260
  have hstep : 2 * relayP282D 2 b0 - b0 = 3 ∧
      Nat.gcd 3 (2 * (relayP282D 2 b0 % 3) ^ 2) = 1 ∧
      ((b0 * relayP282D 2 b0) % 630 = 287 ∨ (b0 * relayP282D 2 b0) % 630 = 539) := by
    rcases hb with h | h | h | h | h | h | h | h | h | h | h | h
    · have hb_eq : b0 = 2 * 2 * 315 * q + 151 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 77 := by
        rw [hb_eq, relay_p282_D_linear 2 315 151 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 2 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 305 * q + 18) + 287 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inl (by rw [hpoly, Nat.mul_add_mod])⟩
    · have hb_eq : b0 = 2 * 2 * 315 * q + 179 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 91 := by
        rw [hb_eq, relay_p282_D_linear 2 315 179 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 1 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 361 * q + 25) + 539 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inr (by rw [hpoly, Nat.mul_add_mod])⟩
    · have hb_eq : b0 = 2 * 2 * 315 * q + 259 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 131 := by
        rw [hb_eq, relay_p282_D_linear 2 315 259 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 2 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 521 * q + 53) + 539 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inr (by rw [hpoly, Nat.mul_add_mod])⟩
    · have hb_eq : b0 = 2 * 2 * 315 * q + 403 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 203 := by
        rw [hb_eq, relay_p282_D_linear 2 315 403 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 2 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 809 * q + 129) + 539 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inr (by rw [hpoly, Nat.mul_add_mod])⟩
    · have hb_eq : b0 = 2 * 2 * 315 * q + 431 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 217 := by
        rw [hb_eq, relay_p282_D_linear 2 315 431 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 1 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 865 * q + 148) + 287 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inl (by rw [hpoly, Nat.mul_add_mod])⟩
    · have hb_eq : b0 = 2 * 2 * 315 * q + 511 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 257 := by
        rw [hb_eq, relay_p282_D_linear 2 315 511 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 2 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 1025 * q + 208) + 287 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inl (by rw [hpoly, Nat.mul_add_mod])⟩
    · have hb_eq : b0 = 2 * 2 * 315 * q + 539 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 271 := by
        rw [hb_eq, relay_p282_D_linear 2 315 539 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 1 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 1081 * q + 231) + 539 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inr (by rw [hpoly, Nat.mul_add_mod])⟩
    · have hb_eq : b0 = 2 * 2 * 315 * q + 683 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 343 := by
        rw [hb_eq, relay_p282_D_linear 2 315 683 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 1 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 1369 * q + 371) + 539 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inr (by rw [hpoly, Nat.mul_add_mod])⟩
    · have hb_eq : b0 = 2 * 2 * 315 * q + 763 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 383 := by
        rw [hb_eq, relay_p282_D_linear 2 315 763 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 2 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 1529 * q + 463) + 539 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inr (by rw [hpoly, Nat.mul_add_mod])⟩
    · have hb_eq : b0 = 2 * 2 * 315 * q + 791 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 397 := by
        rw [hb_eq, relay_p282_D_linear 2 315 791 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 1 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 1585 * q + 498) + 287 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inl (by rw [hpoly, Nat.mul_add_mod])⟩
    · have hb_eq : b0 = 2 * 2 * 315 * q + 1043 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 523 := by
        rw [hb_eq, relay_p282_D_linear 2 315 1043 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 1 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 2089 * q + 865) + 539 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inr (by rw [hpoly, Nat.mul_add_mod])⟩
    · have hb_eq : b0 = 2 * 2 * 315 * q + 1159 := by omega
      have hd : relayP282D 2 b0 = 630 * q + 581 := by
        rw [hb_eq, relay_p282_D_linear 2 315 1159 q (by decide) (by decide)]; omega
      have hm3 : relayP282D 2 b0 % 3 = 2 := by omega
      have hpoly : b0 * relayP282D 2 b0 = 630 * (1260 * q ^ 2 + 2321 * q + 1068) + 539 := by
        rw [hd, hb_eq]; ring
      exact ⟨by omega, by rw [hm3]; decide, Or.inr (by rw [hpoly, Nat.mul_add_mod])⟩
  obtain ⟨hu, hg, hbm630⟩ := hstep
  have hred630 : (b0 * relayP282D 2 b0 % relayP282Period 4 3) % 630 = 287 ∨
      (b0 * relayP282D 2 b0 % relayP282Period 4 3) % 630 = 539 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 630 ∣ 1260) relay_p282_dvd_P4_3)]
    exact hbm630
  have hred1260 :
      (b0 * relayP282D 2 b0 % relayP282Period 4 3) % 1260 = 287 ∨
      (b0 * relayP282D 2 b0 % relayP282Period 4 3) % 1260 = 539 ∨
      (b0 * relayP282D 2 b0 % relayP282Period 4 3) % 1260 = 917 ∨
      (b0 * relayP282D 2 b0 % relayP282Period 4 3) % 1260 = 1169 := by
    set x := b0 * relayP282D 2 b0 % relayP282Period 4 3
    have hlt : x % 1260 < 1260 := Nat.mod_lt x (by decide)
    have h630 : (x % 1260) % 630 = x % 630 := Nat.mod_mod_of_dvd x (by decide)
    omega
  change relayP282Test 4
    (let w := if (2 : ℕ) = 0 then (2, b0) else
        let m := relayP282D 2 b0
        let u := 2 * m - b0
        let g := Nat.gcd u (2 * (m % u) ^ 2)
        (u / g, b0 * m / g); (w.1, w.2 % relayP282Period 4 w.1)) = 1
  dsimp only
  rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0), hu, hg]
  simpa using relay_p282_step_a3_mod1260 (b0 * relayP282D 2 b0 % relayP282Period 4 3) hred1260

/-- 主桥接定理：对分子 a = 2 满足冻结排除且 b % 7 ∈ {0, 4} 的全部整数，k = 5 即闭合目标。 -/
theorem relay_p282_two_depth5_of_frozen_mod7 (b : ℕ)
    (hmod4 : 2 < b % (2 * 2))
    (hgcd : Nat.gcd (2 * relayP282D 2 b - b) (b * relayP282D 2 b) = 1)
    (h60 : ¬ (b % 60 = 7 ∨ b % 60 = 35 ∨ b % 60 = 47 ∨ b % 60 = 55))
    (h459 : ¬ (b % 4 = 3 ∧ (b % 5 = 1 ∨ b % 5 = 3 ∨ b % 5 = 4) ∧
      (b % 9 = 1 ∨ b % 9 = 2 ∨ b % 9 = 4 ∨ b % 9 = 5)))
    (hb7 : b % 7 = 0 ∨ b % 7 = 4) :
    ∃ k : ℕ, relayP282Test k (2, b % relayP282Period k 2) < 2 := by
  have h180 := relay_p282_two_surviving_mod180 b hmod4 hgcd h60 h459
  have h1260 :
      b % 1260 = 151 ∨ b % 1260 = 179 ∨ b % 1260 = 259 ∨ b % 1260 = 403 ∨
      b % 1260 = 431 ∨ b % 1260 = 511 ∨ b % 1260 = 539 ∨ b % 1260 = 683 ∨
      b % 1260 = 763 ∨ b % 1260 = 791 ∨ b % 1260 = 1043 ∨ b % 1260 = 1159 := by
    have hlt : b % 1260 < 1260 := Nat.mod_lt b (by decide)
    have h180' : (b % 1260) % 180 = b % 180 := Nat.mod_mod_of_dvd b (by decide)
    have h7' : (b % 1260) % 7 = b % 7 := Nat.mod_mod_of_dvd b (by decide)
    omega
  refine ⟨5, ?_⟩
  rw [relay_p282_step_a2_mod1260 b h1260]
  decide

end ProofMesh.Node_p282_residue_cover_outside_odd_mod8_7_quadratic
end

#print axioms ProofMesh.Node_p282_residue_cover_outside_odd_mod8_7_quadratic.relay_p282_test_periodic
#print axioms ProofMesh.Node_p282_residue_cover_outside_odd_mod8_7_quadratic.relay_p282_two_depth5_of_frozen_mod7
