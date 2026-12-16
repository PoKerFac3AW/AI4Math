# Gap Report: `L-erdos-p1157` / `p1157_expanding_linear_triples_configuration`

- **Task ID**: `L-erdos-p1157`
- **Node ID**: `p1157_expanding_linear_triples_configuration`
- **Epoch**: 12
- **Allowed Imports**: `["Mathlib"]`
- **Companion Lean File**: `outbox/L-erdos-p1157__p1157_expanding_linear_triples_configuration.lean`

## 1. Completed & Ready for Local Lean 4.36 Verification (Zero `sorry`)
1. **`relay_p1157_filter_induced_eq` & `relay_p1157_induced_edges_lower`**: Setting `D = S` and using `e.card = 3` gives `(ε * n) * |S| ≤ |H[S]|`.
2. **`relay_p1157_vertex_degree_lower`**: Setting `D = {v}` for any `v ∈ S` gives uniform minimum induced degree `ε * n ≤ deg_{H[S]}(v)`.
3. **`relay_p1157_S_card_lower`**: Combining with the frozen antecedent `3 * |H[S]| ≤ C(|S|, 2)` and `S.Nonempty` proves `6 * ε * n + 1 ≤ |S|`.
4. **`relay_p1157_quadratic_density`**: Proves the induced linear 3-graph has quadratic edge density `|H[S]| ≥ 6 * ε^2 * n^2 + ε * n`.
5. **`relay_p1157_eventually_S_card_ge`**: Proves `s + 3 ≤ |S|` for all sufficiently large `n`.

## 2. Research-Grade Gap Blocking Full `goal`
- The frozen conclusion requires, for **every `s ≥ 4`** and `ε > 0`, finding a `(s + 3)`-vertex subset `T` spanning at least `s` edges in a linear 3-uniform hypergraph `H` whose induced subhypergraph `H[S]` satisfies the expansion condition `∀ D ⊆ S, ε n |D| ≤ |H[S] incident to D|`.
- **Equivalence to the open Brown–Erdős–Sós `(s + 3, s)` conjecture**:
  - For `s = 3`, `(6, 3)` is the Ruzsa–Szemerédi theorem (`f^{(3)}(n; 6, 3) = o(n^2)`).
  - For `s = 4`, `(7, 4)` (`f^{(3)}(n; 7, 4) = o(n^2)` in linear 3-graphs) is the famous **open Brown–Erdős–Sós `(7, 4)` conjecture** (Erdős Problem 1157 / 716).
  - The expansion hypothesis does not circumvent this open problem: by standard greedy peeling (repeatedly deleting any `D ⊆ S` with fewer than `ε n |D|` incident edges in `H[S]`), any linear 3-graph with `2 ε n^2` edges automatically contains a nonempty `S` satisfying `∀ D ⊆ S, ε n |D| ≤ |H[S] incident to D|`. Hence the frozen `goal` implies `f^{(3)}(n; s + 3, s) = o(n^2)` for all `s ≥ 4`, starting with `(7, 4)`.

## 3. Source Check
- Checked `google-deepmind/formal-papers`, `anthropics/formal-math`, `openai/math`, `CGandGameEngineLearner/goldbach-proofs`, and the Red/Blue Lean archive. No formalization of the `(s + 3, s)` configuration theorem for `s ≥ 4` exists (as it is open).
