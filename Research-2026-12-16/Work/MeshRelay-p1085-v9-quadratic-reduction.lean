import Mathlib

namespace MeshRelayP1085

lemma totalDegree_pow_le {τ : Type*} (p : MvPolynomial τ ℝ) (n : ℕ) :
    (p ^ n).totalDegree ≤ n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      (p ^ n * p).totalDegree ≤ (p ^ n).totalDegree + p.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ n * p.totalDegree + p.totalDegree := Nat.add_le_add_right ih _
      _ = (n + 1) * p.totalDegree := by ring

lemma totalDegree_sum_le {ι τ : Type*} (s : Finset ι) (h : ι → MvPolynomial τ ℝ) (m : ℕ)
    (hm : ∀ i ∈ s, (h i).totalDegree ≤ m) :
    (∑ i ∈ s, h i).totalDegree ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hm a (Finset.mem_insert_self a s))
        (ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))))

lemma fin3_finsupp_sum (d : Fin 3 →₀ ℕ) :
    d.sum (fun _ e => e) = d 0 + d 1 + d 2 := by
  rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)]
  simp [Fin.sum_univ_three]

lemma reduce_mod_quad_2D (Δ : MvPolynomial (Fin 2) ℝ) (hΔ : Δ.totalDegree ≤ 2)
    (P : MvPolynomial (Fin 3) ℝ) :
    ∃ A B : MvPolynomial (Fin 2) ℝ,
      A.totalDegree ≤ P.totalDegree ∧
      B.totalDegree ≤ P.totalDegree ∧
      ∀ (u : Fin 2 → ℝ) (w : ℝ),
        w ^ 2 = MvPolynomial.eval u Δ →
        MvPolynomial.eval (fun i : Fin 3 => match i with | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => w) P =
          MvPolynomial.eval u A + MvPolynomial.eval u B * w := by
  classical
  let A : MvPolynomial (Fin 2) ℝ :=
    ∑ d ∈ P.support,
      if d 2 % 2 = 0 then
        MvPolynomial.C (P.coeff d) * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) * Δ ^ (d 2 / 2)
      else 0
  let B : MvPolynomial (Fin 2) ℝ :=
    ∑ d ∈ P.support,
      if d 2 % 2 = 1 then
        MvPolynomial.C (P.coeff d) * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) * Δ ^ (d 2 / 2)
      else 0
  have hterm_deg : ∀ d ∈ P.support,
      ((MvPolynomial.C (P.coeff d) : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) * Δ ^ (d 2 / 2)).totalDegree ≤
        P.totalDegree := by
    intro d hd
    have h1 := MvPolynomial.totalDegree_mul
      ((MvPolynomial.C (P.coeff d) : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1)) (Δ ^ (d 2 / 2))
    have h2 := MvPolynomial.totalDegree_mul
      ((MvPolynomial.C (P.coeff d) : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 0 ^ (d 0)) (MvPolynomial.X 1 ^ (d 1))
    have h3 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (P.coeff d) : MvPolynomial (Fin 2) ℝ) (MvPolynomial.X 0 ^ (d 0))
    have hC : (MvPolynomial.C (P.coeff d) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hX0 : (MvPolynomial.X (0 : Fin 2) ^ (d 0) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ d 0 := by
      simp
    have hX1 : (MvPolynomial.X (1 : Fin 2) ^ (d 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ d 1 := by
      simp
    have hΔp : (Δ ^ (d 2 / 2)).totalDegree ≤ 2 * (d 2 / 2) := by
      have h := totalDegree_pow_le Δ (d 2 / 2)
      calc
        (Δ ^ (d 2 / 2)).totalDegree ≤ (d 2 / 2) * Δ.totalDegree := h
        _ ≤ (d 2 / 2) * 2 := Nat.mul_le_mul_left _ hΔ
        _ = 2 * (d 2 / 2) := by ring
    have hsum : d 0 + d 1 + d 2 ≤ P.totalDegree := by
      have hle : d.sum (fun _ e => e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum (fun _ e => e)) hd
      rw [fin3_finsupp_sum] at hle
      exact hle
    omega
  have hA_deg : A.totalDegree ≤ P.totalDegree := by
    refine totalDegree_sum_le P.support _ P.totalDegree ?_
    intro d hd
    by_cases hev : d 2 % 2 = 0
    · rw [ite_eq_left hev]; exact hterm_deg d hd
    · rw [ite_eq_right hev]; simp
  have hB_deg : B.totalDegree ≤ P.totalDegree := by
    refine totalDegree_sum_le P.support _ P.totalDegree ?_
    intro d hd
    by_cases hodd : d 2 % 2 = 1
    · rw [ite_eq_left hodd]; exact hterm_deg d hd
    · rw [ite_eq_right hodd]; simp
  refine ⟨A, B, hA_deg, hB_deg, ?_⟩
  intro u w hw
  let x : Fin 3 → ℝ := fun i => match i with | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => w
  change MvPolynomial.eval x P = MvPolynomial.eval u A + MvPolynomial.eval u B * w
  conv_lhs => rw [P.as_sum, map_sum]
  simp only [A, B, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype d (fun i e => (x i) ^ e) (fun _ => pow_zero _),
    Fin.prod_univ_three]
  have hx0 : x 0 = u 0 := rfl
  have hx1 : x 1 = u 1 := rfl
  have hx2 : x 2 = w := rfl
  rw [hx0, hx1, hx2]
  by_cases hev : d 2 % 2 = 0
  · have hodd : d 2 % 2 ≠ 1 := by omega
    rw [ite_eq_left hev, ite_eq_right hodd, map_zero (MvPolynomial.eval u), zero_mul, add_zero]
    simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, ← hw, ← pow_mul]
    have hpow : 2 * (d 2 / 2) = d 2 := by omega
    rw [hpow]
    ring
  · have hodd : d 2 % 2 = 1 := by omega
    rw [ite_eq_right hev, ite_eq_left hodd, map_zero (MvPolynomial.eval u), zero_add]
    simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, ← hw, ← pow_mul]
    have hpow : 2 * (d 2 / 2) + 1 = d 2 := by omega
    calc
      P.coeff d * (u 0 ^ d 0 * u 1 ^ d 1 * w ^ d 2)
        = P.coeff d * (u 0 ^ d 0 * u 1 ^ d 1 * w ^ (2 * (d 2 / 2) + 1)) := by rw [hpow]
      _ = P.coeff d * u 0 ^ d 0 * u 1 ^ d 1 * w ^ (2 * (d 2 / 2)) * w := by rw [pow_succ]; ring


#print axioms reduce_mod_quad_2D

end MeshRelayP1085
