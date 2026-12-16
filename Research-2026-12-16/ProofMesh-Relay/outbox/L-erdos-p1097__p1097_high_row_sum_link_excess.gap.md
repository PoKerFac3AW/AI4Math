# Gap Report: `L-erdos-p1097` / `p1097_high_row_sum_link_excess`

- **Task ID**: `L-erdos-p1097`
- **Node ID**: `p1097_high_row_sum_link_excess`
- **Epoch**: 13
- **Allowed Imports**: `["Mathlib"]`
- **Companion Lean File**: `outbox/L-erdos-p1097__p1097_high_row_sum_link_excess.lean`

## 1. Completed & Ready for Local Lean 4.36 Verification (Zero `sorry`)
Building directly on Codex's 5 verified lemmas (`relay_p1097_collision_edges_distinct`, `relay_p1097_link_pool_card`, `relay_p1097_choose_split`, `relay_p1097_link_le_available`, `relay_p1097_group_link_sum`), we proved:
1. **`relay_p1097_card_powersetCard_inter`**: Exact bijection showing that for any `P ⊆ G`, `L ⊆ G \ P`, `P.card = 4`, `4 ≤ f`, `i ≤ f - 4`, the number of `f`-subsets `F ∈ G.powersetCard f` containing `P` with `(F ∩ L).card = i` is `L.card.choose i * (G.card - 4 - L.card).choose (f - 4 - i)`.
2. **`relay_p1097_above_eq_card_subsets`**: Unconditional identity (covering both `4 ≤ f` and `f < 4`) showing the complementary binomial sum equals `((G.powersetCard f).filter (fun F => P ⊆ F ∧ T - 1 ≤ (F ∩ L).card)).card`.
3. **`relay_p1097_excess_double_count`**: Exact global double-counting identity:
   `U.card * mass = (∑ w ∈ U.image link, (U.filter (fun q => link q = w)).card * below w) + ∑ F ∈ G.powersetCard f, (U.filter (fun q => relayP1097Prescribed q ⊆ F ∧ T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card)).card`.
4. **`relay_p1097_goal_of_subset_excess_bound` & `relay_p1097_goal_of_pointwise_subset_bound`**: Direct reduction of the frozen `goal` inequality to bounding the total (or per-subset `F ∈ G.powersetCard f`) high-link collision count plus `h` by `Nat.nthRoot 5 (n ^ 16)`.

## 2. Remaining Mathematical Gap
- To close the full frozen `goal`, one must bound
  `∑ F ∈ G.powersetCard f, (U.filter (fun q => relayP1097Prescribed q ⊆ F ∧ T - 1 ≤ (F ∩ relayP1097LinkEdges A G q).card)).card + C * h ≤ C * Nat.nthRoot 5 (n ^ 16)`
  using the frozen structural hypotheses (`clean B`, `Set.InjOn d E`, the `s`-image expansion `n^6 < (F.image s).card^5`, the `K, H` top-frequency truncation defining `G` and `R = highRest G K H`, `h = min (R ∩ hits).card (16 * n^3)`, and the two lower-bound hypotheses on row-sum energy and `C * min (G.card^2) (h + f * (f - 1))`).
- Specifically, what remains is the local row-pair energy upper bound showing that for `F ∈ G.powersetCard f` (or on average over `F`), high-link collisions outside `K × H` and `hits` cannot exceed `Nat.nthRoot 5 (n ^ 16) - h`.

## 3. Source Check
- Checked `google-deepmind/formal-papers`, `anthropics/formal-math`, `openai/math`, `CGandGameEngineLearner/goldbach-proofs`, and the Red/Blue Lean archive. No existing Lean lemma covers this local row-pair energy bound for Erdős 1097.
