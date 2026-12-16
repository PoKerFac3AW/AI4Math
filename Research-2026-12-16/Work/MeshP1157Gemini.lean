/-
Task ID: L-erdos-p1157
Node ID: p1157_expanding_linear_triples_configuration
Allowed Imports: ["Mathlib"]
Source Check:
  - 检索 google-deepmind/formal-papers、anthropics/formal-math、openai/math、
    CGandGameEngineLearner/goldbach-proofs 及红蓝队成果库，未见针对 (s + 3, s)（s ≥ 4）
    线性三一致超图构形定理的现成 Lean 形式化。
Proof Summary:
  1. relay_p1157_filter_induced_eq：利用三元边非空化简 D = S 时的诱导边集滤子。
  2. relay_p1157_induced_edges_lower：取 D = S 导出 (ε * n) * |S| ≤ |H[S]|。
  3. relay_p1157_vertex_degree_lower：对任意 v ∈ S 取 D = {v} 导出最小诱导度 ε * n ≤ deg_{H[S]}(v)。
  4. relay_p1157_S_card_lower：结合冻结前件 3 * |H[S]| ≤ C(|S|, 2) 导出 |S| ≥ 6 * ε * n + 1。
  5. relay_p1157_quadratic_density：导出诱导三元系统的二次密度下界 |H[S]| ≥ 6 * ε^2 * n^2 + ε * n。
  6. relay_p1157_eventually_S_card_ge：证明对充分大 n 必有 s + 3 ≤ |S|。
  7. 研究级缺口（s ≥ 4 时等价于公开的 Brown–Erdős–Sós (s + 3, s) 猜想，起自 (7, 4)）见同目录 .gap.md。
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
set_option warningAsError true

section
namespace ProofMesh.Node_p1157_expanding_linear_triples_configuration

/-- 三一致超图中，任意包含于 S 的边必与 S 不交的否定成立。 -/
theorem relay_p1157_filter_induced_eq {n : ℕ}
    (H : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (h3 : ∀ e ∈ H, e.card = 3) :
    H.filter (fun e => e ⊆ S ∧ ¬ Disjoint e S) = H.filter (· ⊆ S) := by
  classical
  ext e
  simp only [Finset.mem_filter]
  constructor
  · exact fun ⟨he, hsub, _⟩ => ⟨he, hsub⟩
  · intro ⟨he, hsub⟩
    refine ⟨he, hsub, ?_⟩
    intro hdisj
    have hne : e.Nonempty := Finset.card_pos.mp (by rw [h3 e he]; decide)
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp hdisj hx (hsub hx)

/-- 取 D = S 得到诱导子超图边数下界 (ε * n) * |S| ≤ |H[S]|。 -/
theorem relay_p1157_induced_edges_lower {n : ℕ} {ε : ℝ}
    (H : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (h3 : ∀ e ∈ H, e.card = 3)
    (hexp : ∀ D : Finset (Fin n), D ⊆ S →
        (ε * (n : ℝ)) * (D.card : ℝ) ≤
          ((H.filter (fun e => e ⊆ S ∧ ¬ Disjoint e D)).card : ℝ)) :
    (ε * (n : ℝ)) * (S.card : ℝ) ≤ ((H.filter (· ⊆ S)).card : ℝ) := by
  classical
  have h := hexp S (Finset.Subset.refl S)
  rw [relay_p1157_filter_induced_eq H S h3] at h
  exact h

/-- 取 D = {v} 得到诱导子超图每个顶点的最小度数下界 ε * n ≤ deg_{H[S]}(v)。 -/
theorem relay_p1157_vertex_degree_lower {n : ℕ} {ε : ℝ}
    (H : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (hexp : ∀ D : Finset (Fin n), D ⊆ S →
        (ε * (n : ℝ)) * (D.card : ℝ) ≤
          ((H.filter (fun e => e ⊆ S ∧ ¬ Disjoint e D)).card : ℝ))
    {v : Fin n} (hv : v ∈ S) :
    ε * (n : ℝ) ≤ ((H.filter (fun e => e ⊆ S ∧ v ∈ e)).card : ℝ) := by
  classical
  have h := hexp {v} (Finset.singleton_subset_iff.mpr hv)
  have hfilt : H.filter (fun e => e ⊆ S ∧ ¬ Disjoint e {v}) =
      H.filter (fun e => e ⊆ S ∧ v ∈ e) := by
    ext e
    simp only [Finset.mem_filter, Finset.disjoint_singleton_right, not_not]
  rw [hfilt, Finset.card_singleton, Nat.cast_one, mul_one] at h
  exact h

/-- 结合线性三元系统的二元组计数上界 3 * |H[S]| ≤ C(|S|, 2)，导出 |S| ≥ 6 * ε * n + 1。 -/
theorem relay_p1157_S_card_lower {n : ℕ} {ε : ℝ}
    (H : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (h3 : ∀ e ∈ H, e.card = 3)
    (hS : S.Nonempty)
    (hpair : 3 * (H.filter (· ⊆ S)).card ≤ S.card.choose 2)
    (hexp : ∀ D : Finset (Fin n), D ⊆ S →
        (ε * (n : ℝ)) * (D.card : ℝ) ≤
          ((H.filter (fun e => e ⊆ S ∧ ¬ Disjoint e D)).card : ℝ)) :
    6 * ε * (n : ℝ) + 1 ≤ (S.card : ℝ) := by
  have hlow := relay_p1157_induced_edges_lower H S h3 hexp
  have h2choose : 2 * S.card.choose 2 ≤ S.card * (S.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_le (S.card * (S.card - 1)) 2
  have h6nat : 6 * (H.filter (· ⊆ S)).card ≤ S.card * (S.card - 1) := by
    calc
      6 * (H.filter (· ⊆ S)).card = 2 * (3 * (H.filter (· ⊆ S)).card) := by ring
      _ ≤ 2 * S.card.choose 2 := Nat.mul_le_mul_left 2 hpair
      _ ≤ S.card * (S.card - 1) := h2choose
  have hSpos_nat : 1 ≤ S.card := Finset.card_pos.mpr hS
  have h6real : (6 : ℝ) * ((H.filter (· ⊆ S)).card : ℝ) ≤
      (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    have hcast : ((6 * (H.filter (· ⊆ S)).card : ℕ) : ℝ) ≤
        ((S.card * (S.card - 1) : ℕ) : ℝ) := Nat.cast_le.mpr h6nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hSpos_nat, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact hcast
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  nlinarith

/-- 诱导子超图的二次边密度下界：|H[S]| ≥ 6 * ε^2 * n^2 + ε * n。 -/
theorem relay_p1157_quadratic_density {n : ℕ} {ε : ℝ}
    (hε : 0 < ε)
    (H : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (h3 : ∀ e ∈ H, e.card = 3)
    (hS : S.Nonempty)
    (hpair : 3 * (H.filter (· ⊆ S)).card ≤ S.card.choose 2)
    (hexp : ∀ D : Finset (Fin n), D ⊆ S →
        (ε * (n : ℝ)) * (D.card : ℝ) ≤
          ((H.filter (fun e => e ⊆ S ∧ ¬ Disjoint e D)).card : ℝ)) :
    6 * ε ^ 2 * (n : ℝ) ^ 2 + ε * (n : ℝ) ≤ ((H.filter (· ⊆ S)).card : ℝ) := by
  have hlow := relay_p1157_induced_edges_lower H S h3 hexp
  have hScard := relay_p1157_S_card_lower H S h3 hS hpair hexp
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hεn : 0 ≤ ε * (n : ℝ) := mul_nonneg (le_of_lt hε) hn
  nlinarith

/-- 对任意 s 与 ε > 0，充分大 n 时必有 s + 3 ≤ |S|。 -/
theorem relay_p1157_eventually_S_card_ge (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (H : Finset (Finset (Fin n))) (S : Finset (Fin n)),
        (∀ e ∈ H, e.card = 3) →
        S.Nonempty →
        3 * (H.filter (· ⊆ S)).card ≤ S.card.choose 2 →
        (∀ D : Finset (Fin n), D ⊆ S →
           (ε * (n : ℝ)) * (D.card : ℝ) ≤
             ((H.filter (fun e => e ⊆ S ∧ ¬ Disjoint e D)).card : ℝ)) →
        s + 3 ≤ S.card := by
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil (((s + 3 : ℕ) : ℝ) / (6 * ε)), ?_⟩
  intro n hn H S h3 hS hpair hexp
  have hScard := relay_p1157_S_card_lower H S h3 hS hpair hexp
  have h6ε : 0 < 6 * ε := by linarith
  have hceil : ((s + 3 : ℕ) : ℝ) / (6 * ε) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
  have hmul : ((s + 3 : ℕ) : ℝ) ≤ 6 * ε * (n : ℝ) := by
    have := (div_le_iff₀ h6ε).mp hceil
    linarith
  have hreal : ((s + 3 : ℕ) : ℝ) ≤ (S.card : ℝ) := by linarith
  exact Nat.cast_le.mp hreal

end ProofMesh.Node_p1157_expanding_linear_triples_configuration
end

#print axioms ProofMesh.Node_p1157_expanding_linear_triples_configuration.relay_p1157_eventually_S_card_ge
