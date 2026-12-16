import TriangleMass
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def windowBound (M : ℕ) (B : ℝ) := ∀ t, energy raw M t ≤ B*M*(min t M : ℕ)

theorem prime_interior : ∃ D : ℝ, 0 ≤ D ∧ ∀ (N X L : ℕ) (u C : ℝ),
    X ≤ N → 0 < X → N ≤ 2^L → 1 ≤ u → 0 ≤ C → u^2*X ≤ N →
    windowBound X (C*u^2) → windowBound N (C*u^2) →
    ∃ R ∈ Ioc (X/2) X, |tri N raw raw - tri N (primeInterior R) (primeInterior R)| ≤
      (13*C+4*D)*(L+1:ℝ)*N*u := by
  obtain ⟨D,hd,t⟩ := tail_bound
  refine ⟨D,hd,?_⟩
  intro N X L u C hx hx0 hn hu hc scale small full
  obtain ⟨R,hr,b⟩ := choose_cut N X L hx hx0 (C*u^2*X) (by positivity) small
  refine ⟨R,hr,?_⟩
  have a : budget N L raw ≤ (L+1:ℝ)*(C*u^2*N) := by
    unfold budget
    calc
      _ ≤ ∑ _k ∈ range (L+1), C*u^2*N := by
        refine sum_le_sum fun k hk => ?_
        rw [div_le_iff₀ (by positivity)]
        apply (full _).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast min_le_left _ _
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring
  let g := fun i => clip R i + tailLoss R i
  have eq : primeInterior R = mix raw g (-1) := by
    funext i; unfold primeInterior mix g clip tailLoss loss; split_ifs <;> first | ring1 | omega
  have c : budget N L g ≤ 2*(3*(L+1:ℝ)*(C*u^2*X)) + 2*((L+1:ℝ)*D*N) :=
    (budget_add N L _ _).trans (add_le_add (mul_le_mul_of_nonneg_left b (by norm_num))
      (mul_le_mul_of_nonneg_left (t N L R) (by norm_num)))
  rw [eq]
  apply le_of_mul_le_mul_left _ (show 0 < u by linarith)
  apply (cut_cost N L raw g u hu hn).trans
  apply (add_le_add a (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 2*u^2))).trans
  have := mul_le_mul_of_nonneg_right scale (show 0 ≤ 12*((L:ℝ)+1)*C*u^2 by positivity)
  linarith

theorem prime_interior_log : ∃ D : ℝ, 0 ≤ D ∧ ∀ (N X : ℕ) (C : ℝ),
    2 ≤ N → 0 < X → 0 ≤ C → (1+Real.log N)^2*X ≤ N →
    windowBound X (C*(1+Real.log N)^2) → windowBound N (C*(1+Real.log N)^2) →
    ∃ R ∈ Ioc (X/2) X, |tri N raw raw - tri N (primeInterior R) (primeInterior R)| ≤
      18*(13*C+4*D)*N*(Real.log N)^2 := by
  obtain ⟨D,hd,h⟩ := prime_interior
  refine ⟨D,hd,?_⟩
  intro N X C hn hx hc scale small full
  have l := log_lower N hn
  have u : 1 ≤ 1+Real.log N := by linarith
  have v : X ≤ N := by
    have w := mul_le_mul_of_nonneg_right (one_le_pow₀ u (n:=2)) (Nat.cast_nonneg (α:=ℝ) X)
    rw [one_mul] at w
    exact_mod_cast w.trans scale
  obtain ⟨R,hr,b⟩ := h N X (Nat.clog 2 N) _ C v hx (Nat.le_pow_clog (by decide) _) u hc scale small full
  refine ⟨R,hr,b.trans ?_⟩
  have a := layers N hn
  have p : 0 ≤ Real.log N := by linarith
  calc
    _ ≤ (13*C+4*D)*(6*Real.log N)*N*(3*Real.log N) := by gcongr; linarith
    _ = _ := by ring

end
end TriangleSharp
#print axioms TriangleSharp.prime_interior_log
