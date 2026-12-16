/-
Task ID: L-erdos-p282
Node ID: p282_residue_cover_outside_odd_mod8_7_quadratic
Allowed Imports: ["Mathlib"]
Source Check:
  - 检索 google-deepmind/formal-papers、anthropics/formal-math、openai/math、
    CGandGameEngineLearner/goldbach-proofs 及红蓝队成果库，未见可直接接入且满足
    Mathlib-only 范围的现成奇贪心埃及分数剩余覆盖定理。
  - 复用本机 Codex 已核验的 relayP282D / relayP282Period / relayP282Test 定义与
    relay_p282_no_numerator_one / relay_p282_two_descent_class_violates_gcd。
Proof Summary:
  1. 结构性证明周期整除链（无需展开 37 位整数）：
       84 ∣ P(1,6), 210 ∣ P(2,5), 840 ∣ P(3,4), 630 ∣ P(4,3), 1260 ∣ P(5,2)。
  2. 精确分类分子 a = 2 在冻结排除条件下的所有幸存剩余类：
       b % 180 ∈ {43, 71, 79, 143, 151, 179}（恰 6 类）。
  3. 完整证明上述全部 6 类中满足 b % 7 = 0 ∨ b % 7 = 4 的 12 条无穷算术级数（模 1260）
     均沿 2 → 3 → 4 → 5 → 6 → 1 在严格 5 步内满足冻结 test 下降：
       relayP282Test 5 (2, b % relayP282Period 5 2) < 2。
  4. 剩余缺口（a = 2 的 b % 7 ∈ {1,2,3,5,6} 以及任意分子 a ≥ 3 的统一覆盖）见同目录 .gap.md。
-/
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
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

theorem relay_p282_no_numerator_one (b : ℕ) : ¬ (1 < b % (2 * 1)) := by
  have h := Nat.mod_lt b (by decide : 0 < 2)
  omega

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

/-- 结构性周期整除引理：无需数值展开即可提取任意中间分支的整除因子。 -/
theorem relay_p282_period_dvd_step (k a u d : ℕ)
    (ha : 0 < a) (hu : 0 < u) (hult : u < 2 * a) (hdu : d ∣ u) :
    2 * a * (u * relayP282Period k d) ∣ relayP282Period (k + 1) a := by
  have ha0 : a ≠ 0 := Nat.ne_of_gt ha
  have hu0 : u ≠ 0 := Nat.ne_of_gt hu
  change 2 * a * (u * relayP282Period k d) ∣
    (if a = 0 then 1 else
      2 * a * (Finset.range (2 * a)).lcm
        (fun v => if v = 0 then relayP282Period k 0 else v * v.divisors.lcm (relayP282Period k)))
  rw [if_neg ha0]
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
  rw [if_neg hu0] at h3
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

/-- 分子 a = 2 在冻结排除条件与互素条件下，模 180 仅剩 6 个幸存剩余类。 -/
theorem relay_p282_two_surviving_mod180 (b : ℕ)
    (hmod4 : 2 < b % (2 * 2))
    (hgcd : Nat.gcd (2 * relayP282D 2 b - b) (b * relayP282D 2 b) = 1)
    (h60 : ¬ (b % 60 = 7 ∨ b % 60 = 35 ∨ b % 60 = 47 ∨ b % 60 = 55))
    (h459 : ¬ (b % 4 = 3 ∧ (b % 5 = 1 ∨ b % 5 = 3 ∨ b % 5 = 4) ∧
      (b % 9 = 1 ∨ b % 9 = 2 ∨ b % 9 = 4 ∨ b % 9 = 5))) :
    b % 180 = 43 ∨ b % 180 = 71 ∨ b % 180 = 79 ∨
      b % 180 = 143 ∨ b % 180 = 151 ∨ b % 180 = 179 := by
  have hb4 : b % 4 = 3 := by omega
  have hb12 : b % 12 ≠ 3 := fun h => relay_p282_two_descent_class_violates_gcd b h hgcd
  omega

/-- 第 5 步（a = 6 → 1）：b ≡ 11 (mod 12) 且 7 ∣ b 时一步直降至 1。 -/
theorem relay_p282_step_a6_mod84 (b : ℕ) (hb12 : b % 12 = 11) (hb7 : b % 7 = 0) :
    relayP282Test 1 (6, b) = 1 := by
  have hd : relayP282D 6 b = 2 * (b / 12) + 3 := by
    unfold relayP282D
    change 2 * (b / 12) + 1 + (if b % 12 ≤ 6 then 0 else 2) = 2 * (b / 12) + 3
    rw [hb12]
    decide
  have hu : 6 * relayP282D 6 b - b = 7 := by omega
  have hm7 : relayP282D 6 b % 7 = 0 := by omega
  change (let w := if (6 : ℕ) = 0 then (6, b) else
      let m := relayP282D 6 b
      let u := 6 * m - b
      let g := Nat.gcd u (6 * (m % u) ^ 2)
      (u / g, b * m / g)
    w.1) = 1
  dsimp only
  rw [if_neg (by decide : (6 : ℕ) ≠ 0), hu, hm7]
  decide

/-- 第 4 步（a = 5 → 6 → 1）：b ≡ 9 (mod 10), b ≡ 2 (mod 3), 7 ∣ b。 -/
theorem relay_p282_step_a5_mod210 (b : ℕ)
    (hb10 : b % 10 = 9) (hb3 : b % 3 = 2) (hb7 : b % 7 = 0) :
    relayP282Test 2 (5, b) = 1 := by
  have hd : relayP282D 5 b = 2 * (b / 10) + 3 := by
    unfold relayP282D
    change 2 * (b / 10) + 1 + (if b % 10 ≤ 5 then 0 else 2) = 2 * (b / 10) + 3
    rw [hb10]
    decide
  set m := relayP282D 5 b
  have hu : 5 * m - b = 6 := by omega
  have hm6 : m % 6 = 1 := by omega
  have hg : Nat.gcd 6 (5 * (m % 6) ^ 2) = 1 := by rw [hm6]; decide
  have hbm12 : (b * m) % 12 = 11 := by
    have hm12 : m % 12 = (b % 12 + 6) % 12 * 5 % 12 := by omega
    have hb12 : b % 12 = 5 ∨ b % 12 = 11 := by omega
    have hmul : (b * m) % 12 = (b % 12 * (m % 12)) % 12 := Nat.mul_mod b m 12
    rw [hmul]
    rcases hb12 with h | h <;> rw [h] at hm12 ⊢ <;> omega
  have hbm7 : (b * m) % 7 = 0 := by
    rw [Nat.mul_mod, hb7]
    norm_num
  have hred12 : (b * m % relayP282Period 1 6) % 12 = 11 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 12 ∣ 84) relay_p282_dvd_P1_6)]
    exact hbm12
  have hred7 : (b * m % relayP282Period 1 6) % 7 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 7 ∣ 84) relay_p282_dvd_P1_6)]
    exact hbm7
  change relayP282Test 1
    (let w := if (5 : ℕ) = 0 then (5, b) else
        let u := 5 * m - b
        let g := Nat.gcd u (5 * (m % u) ^ 2)
        (u / g, b * m / g)
      (w.1, w.2 % relayP282Period 1 w.1)) = 1
  dsimp only
  rw [if_neg (by decide : (5 : ℕ) ≠ 0), hu, hg]
  simpa using relay_p282_step_a6_mod84 (b * m % relayP282Period 1 6) hred12 hred7

/-- 第 3 步（a = 4 → 5 → 6 → 1）：b ≡ 7 (mod 8), b ≡ 2 (mod 3), b ≡ 4 (mod 5), 7 ∣ b。 -/
theorem relay_p282_step_a4_mod840 (b : ℕ)
    (hb8 : b % 8 = 7) (hb3 : b % 3 = 2) (hb5 : b % 5 = 4) (hb7 : b % 7 = 0) :
    relayP282Test 3 (4, b) = 1 := by
  have hd : relayP282D 4 b = 2 * (b / 8) + 3 := by
    unfold relayP282D
    change 2 * (b / 8) + 1 + (if b % 8 ≤ 4 then 0 else 2) = 2 * (b / 8) + 3
    rw [hb8]
    decide
  set m := relayP282D 4 b
  have hu : 4 * m - b = 5 := by omega
  have hm5 : m % 5 = 1 := by omega
  have hg : Nat.gcd 5 (4 * (m % 5) ^ 2) = 1 := by rw [hm5]; decide
  have hm2 : m % 2 = 1 := by omega
  have hm3 : m % 3 = 1 := by omega
  have hbm10 : (b * m) % 10 = 9 := by
    have h2 : (b * m) % 2 = 1 := by rw [Nat.mul_mod]; omega
    have h5 : (b * m) % 5 = 4 := by rw [Nat.mul_mod, hb5, hm5]; decide
    omega
  have hbm3 : (b * m) % 3 = 2 := by
    rw [Nat.mul_mod, hb3, hm3]
    decide
  have hbm7 : (b * m) % 7 = 0 := by
    rw [Nat.mul_mod, hb7]
    norm_num
  have hred10 : (b * m % relayP282Period 2 5) % 10 = 9 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 10 ∣ 210) relay_p282_dvd_P2_5)]
    exact hbm10
  have hred3 : (b * m % relayP282Period 2 5) % 3 = 2 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 3 ∣ 210) relay_p282_dvd_P2_5)]
    exact hbm3
  have hred7 : (b * m % relayP282Period 2 5) % 7 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 7 ∣ 210) relay_p282_dvd_P2_5)]
    exact hbm7
  change relayP282Test 2
    (let w := if (4 : ℕ) = 0 then (4, b) else
        let u := 4 * m - b
        let g := Nat.gcd u (4 * (m % u) ^ 2)
        (u / g, b * m / g)
      (w.1, w.2 % relayP282Period 2 w.1)) = 1
  dsimp only
  rw [if_neg (by decide : (4 : ℕ) ≠ 0), hu, hg]
  simpa using relay_p282_step_a5_mod210 (b * m % relayP282Period 2 5) hred10 hred3 hred7

/-- 第 2 步（a = 3 → 4 → 5 → 6 → 1）：b ≡ 5 (mod 6), b ≡ 8 (mod 9), b % 5 ∈ {2,4}, 7 ∣ b。 -/
theorem relay_p282_step_a3_mod630 (b : ℕ)
    (hb6 : b % 6 = 5) (hb9 : b % 9 = 8) (hb5 : b % 5 = 2 ∨ b % 5 = 4) (hb7 : b % 7 = 0) :
    relayP282Test 4 (3, b) = 1 := by
  have hd : relayP282D 3 b = 2 * (b / 6) + 3 := by
    unfold relayP282D
    change 2 * (b / 6) + 1 + (if b % 6 ≤ 3 then 0 else 2) = 2 * (b / 6) + 3
    rw [hb6]
    decide
  set m := relayP282D 3 b
  have hu : 3 * m - b = 4 := by omega
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
  have hg : Nat.gcd 4 (3 * (m % 4) ^ 2) = 1 := by
    rcases hm4 with h | h <;> rw [h] <;> decide
  have hbm8 : (b * m) % 8 = 7 := by
    have hb8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    rw [Nat.mul_mod]
    rcases hb8 with h | h | h | h <;>
      · have hm8 : m % 8 = (3 * (b % 8 + 4)) % 8 := by omega
        omega
  have hbm3 : (b * m) % 3 = 2 := by
    have hm3 : m % 3 = 1 := by omega
    have hb3 : b % 3 = 2 := by omega
    rw [Nat.mul_mod, hb3, hm3]
    decide
  have hbm5 : (b * m) % 5 = 4 := by
    rw [Nat.mul_mod]
    rcases hb5 with h | h
    · have hm5 : m % 5 = 2 := by omega
      rw [h, hm5]
      decide
    · have hm5 : m % 5 = 1 := by omega
      rw [h, hm5]
      decide
  have hbm7 : (b * m) % 7 = 0 := by
    rw [Nat.mul_mod, hb7]
    norm_num
  have hred8 : (b * m % relayP282Period 3 4) % 8 = 7 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 8 ∣ 840) relay_p282_dvd_P3_4)]
    exact hbm8
  have hred3 : (b * m % relayP282Period 3 4) % 3 = 2 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 3 ∣ 840) relay_p282_dvd_P3_4)]
    exact hbm3
  have hred5 : (b * m % relayP282Period 3 4) % 5 = 4 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 5 ∣ 840) relay_p282_dvd_P3_4)]
    exact hbm5
  have hred7 : (b * m % relayP282Period 3 4) % 7 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 7 ∣ 840) relay_p282_dvd_P3_4)]
    exact hbm7
  change relayP282Test 3
    (let w := if (3 : ℕ) = 0 then (3, b) else
        let u := 3 * m - b
        let g := Nat.gcd u (3 * (m % u) ^ 2)
        (u / g, b * m / g)
      (w.1, w.2 % relayP282Period 3 w.1)) = 1
  dsimp only
  rw [if_neg (by decide : (3 : ℕ) ≠ 0), hu, hg]
  simpa using relay_p282_step_a4_mod840 (b * m % relayP282Period 3 4) hred8 hred3 hred5 hred7

/-- 第 1 步（a = 2 → 3 → 4 → 5 → 6 → 1）：覆盖全部 12 条模 1260 幸存算术级数。 -/
theorem relay_p282_step_a2_mod1260 (b : ℕ)
    (hb4 : b % 4 = 3)
    (hb9 : b % 9 = 7 ∨ b % 9 = 8)
    (hb5 : b % 5 = 1 ∨ b % 5 = 3 ∨ b % 5 = 4)
    (hb7 : b % 7 = 0 ∨ b % 7 = 4) :
    relayP282Test 5 (2, b % relayP282Period 5 2) = 1 := by
  set b0 := b % relayP282Period 5 2
  have hb0_4 : b0 % 4 = 3 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 4 ∣ 1260) relay_p282_dvd_P5_2)]
    exact hb4
  have hb0_9 : b0 % 9 = 7 ∨ b0 % 9 = 8 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 9 ∣ 1260) relay_p282_dvd_P5_2)]
    exact hb9
  have hb0_5 : b0 % 5 = 1 ∨ b0 % 5 = 3 ∨ b0 % 5 = 4 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 5 ∣ 1260) relay_p282_dvd_P5_2)]
    exact hb5
  have hb0_7 : b0 % 7 = 0 ∨ b0 % 7 = 4 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 7 ∣ 1260) relay_p282_dvd_P5_2)]
    exact hb7
  have hd : relayP282D 2 b0 = 2 * (b0 / 4) + 3 := by
    unfold relayP282D
    change 2 * (b0 / 4) + 1 + (if b0 % 4 ≤ 2 then 0 else 2) = 2 * (b0 / 4) + 3
    rw [hb0_4]
    decide
  set m := relayP282D 2 b0
  have hu : 2 * m - b0 = 3 := by omega
  have hm3 : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hg : Nat.gcd 3 (2 * (m % 3) ^ 2) = 1 := by
    rcases hm3 with h | h <;> rw [h] <;> decide
  have hbm9 : (b0 * m) % 9 = 8 := by
    rw [Nat.mul_mod]
    rcases hb0_9 with h | h
    · have hm9 : m % 9 = 5 := by omega
      rw [h, hm9]
      decide
    · have hm9 : m % 9 = 1 := by omega
      rw [h, hm9]
      decide
  have hbm6 : (b0 * m) % 6 = 5 := by
    have h2 : (b0 * m) % 2 = 1 := by rw [Nat.mul_mod]; omega
    omega
  have hbm5 : (b0 * m) % 5 = 2 ∨ (b0 * m) % 5 = 4 := by
    rw [Nat.mul_mod]
    rcases hb0_5 with h | h | h
    · left; have hm5 : m % 5 = 2 := by omega; rw [h, hm5]; decide
    · right; have hm5 : m % 5 = 3 := by omega; rw [h, hm5]; decide
    · right; have hm5 : m % 5 = 1 := by omega; rw [h, hm5]; decide
  have hbm7 : (b0 * m) % 7 = 0 := by
    rw [Nat.mul_mod]
    rcases hb0_7 with h | h
    · rw [h]; norm_num
    · have hm7 : m % 7 = 0 := by omega
      rw [hm7]; norm_num
  have hred6 : (b0 * m % relayP282Period 4 3) % 6 = 5 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 6 ∣ 630) relay_p282_dvd_P4_3)]
    exact hbm6
  have hred9 : (b0 * m % relayP282Period 4 3) % 9 = 8 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 9 ∣ 630) relay_p282_dvd_P4_3)]
    exact hbm9
  have hred5 : (b0 * m % relayP282Period 4 3) % 5 = 2 ∨ (b0 * m % relayP282Period 4 3) % 5 = 4 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 5 ∣ 630) relay_p282_dvd_P4_3)]
    exact hbm5
  have hred7 : (b0 * m % relayP282Period 4 3) % 7 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 7 ∣ 630) relay_p282_dvd_P4_3)]
    exact hbm7
  change relayP282Test 4
    (let w := if (2 : ℕ) = 0 then (2, b0) else
        let u := 2 * m - b0
        let g := Nat.gcd u (2 * (m % u) ^ 2)
        (u / g, b0 * m / g)
      (w.1, w.2 % relayP282Period 4 w.1)) = 1
  dsimp only
  rw [if_neg (by decide : (2 : ℕ) ≠ 0), hu, hg]
  simpa using relay_p282_step_a3_mod630 (b0 * m % relayP282Period 4 3) hred6 hred9 hred5 hred7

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
  have hb4 : b % 4 = 3 := by omega
  have hb9 : b % 9 = 7 ∨ b % 9 = 8 := by omega
  have hb5 : b % 5 = 1 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  refine ⟨5, ?_⟩
  rw [relay_p282_step_a2_mod1260 b hb4 hb9 hb5 hb7]
  decide

end ProofMesh.Node_p282_residue_cover_outside_odd_mod8_7_quadratic
end

#print axioms ProofMesh.Node_p282_residue_cover_outside_odd_mod8_7_quadratic.relay_p282_two_depth5_of_frozen_mod7
