# Gap Report: `L-erdos-p282` / `p282_residue_cover_outside_odd_mod8_7_quadratic`

- **Task ID**: `L-erdos-p282`
- **Node ID**: `p282_residue_cover_outside_odd_mod8_7_quadratic`
- **Epoch**: 15
- **Allowed Imports**: `["Mathlib"]`
- **Companion Lean File**: `outbox/L-erdos-p282__p282_residue_cover_outside_odd_mod8_7_quadratic.lean`

## 1. Completed & Ready for Local Lean 4.36 Verification (Zero `sorry`)
1. **Structural Period Divisibility (`relay_p282_period_dvd_step`)**: Proved without expanding 37-digit integers that `84 ∣ P(1,6)`, `210 ∣ P(2,5)`, `840 ∣ P(3,4)`, `630 ∣ P(4,3)`, and `1260 ∣ P(5,2)`.
2. **Exact Classification of Surviving `a = 2` Residue Classes (`relay_p282_two_surviving_mod180`)**: Under the frozen `a = 2` exclusions and coprimality hypothesis, `b % 180` is restricted to exactly 6 classes: `{43, 71, 79, 143, 151, 179}` (note that Codex's earlier 5-step examples `11, 19, 23, 31, 59` all fall inside the already-excluded mod-180 classes).
3. **Full 5-Step Algebraic Cascade (`relay_p282_step_a2_mod1260`, `relay_p282_two_depth5_of_frozen_mod7`)**: Proved that **all 12 infinite arithmetic progressions mod 1260** satisfying `b % 180 ∈ {43, 71, 79, 143, 151, 179}` and `b % 7 ∈ {0, 4}` follow the exact cascade `2 → 3 → 4 → 5 → 6 → 1` and satisfy the frozen `relayP282Test 5 (2, b % relayP282Period 5 2) < 2`.

## 2. Empirical Observation on Remaining `a = 2` Classes
- For the 6 surviving mod-180 classes with `b % 7 = 2` (6 more infinite progressions mod 1260), numerical verification confirms a uniform **7-step** descent `< 2` (analogous cascade via `u = 7` / `u = 9`).
- For `b % 7 ∈ {1, 3, 5, 6}`, descent depths vary (e.g. `k = 9, 11, 13, 15, 21, ...`) and branch on higher prime moduli (`11, 13, ...`).

## 3. Research-Grade Gap Blocking Full `goal`
- The frozen `goal` quantifies universally over **all numerators `a : ℕ`** (`0 < a`, outside the listed finite/quadratic/factorial exclusions) and requires `∃ k, test k (a, b % P k a) < a`.
- Proving termination of the odd greedy Egyptian fraction algorithm for arbitrary `a` (even for all surviving `a = 2` or general `a ≥ 3` outside the excluded families) is **Erdős Problem 282** (an open problem in number theory; finite residue-cover trees can close any fixed bounded fraction of residue classes for small `a`, but no uniform cover for all `a` and all surviving `b` is known).

## 4. Source Check
- Checked `google-deepmind/formal-papers`, `anthropics/formal-math`, `openai/math`, `CGandGameEngineLearner/goldbach-proofs`, and the Red/Blue Lean archive. No reusable `Mathlib`-only lemma exists for the universal odd greedy termination / residue cover.
