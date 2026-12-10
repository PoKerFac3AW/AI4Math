import PetrowYoungBlueHighUniformField
import PetrowYoungBlueSquarefreeMoment

open Finset Polynomial
open PetrowYoungCRT PetrowYoungGeneral PetrowYoungMoment PetrowYoungWeights
open PetrowYoungParameters
open scoped Classical

namespace PetrowYoungHigh

noncomputable section

private def shiftedCorrelation {p r : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p)
    (a b : Fin r → ZMod p) : ℂ :=
  ∑ x : ZMod p, χ (∏ j : Fin r, (x - a j)) / χ (∏ j : Fin r, (x - b j))

private theorem swap_shiftedCorrelation {p r : ℕ} [NeZero p]
    (χ : DirichletCharacter ℂ p) (a b : Fin r → ZMod p) :
    shiftedCorrelation χ a b = shiftedCorrelation χ⁻¹ b a := by
  unfold shiftedCorrelation
  apply Finset.sum_congr rfl
  intro x hx
  simp [MulChar.inv_apply_eq_inv', div_eq_mul_inv, mul_comm]

private theorem shiftedCorrelation_bound {p r : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    (a b : Fin r → ZMod p) (i : Fin r)
    (ha : ∀ j, j ≠ i → a j ≠ a i) (hb : ∀ j, b j ≠ a i) :
    ‖shiftedCorrelation χ a b‖ ≤ ((2 * r : ℕ) : ℝ) * Real.sqrt p := by
  let A (j : Fin r) := a i - a j
  let B (j : Fin r) := a i - b j
  have ha' (j : Fin r) (hj : j ≠ i) : A j ≠ 0 := sub_ne_zero.mpr (ha j hj).symm
  have hb' (j : Fin r) : B j ≠ 0 := sub_ne_zero.mpr (hb j).symm
  have h := field_bound hp A B i (sub_self _) ha' hb' χ hχ
  have he : shiftedCorrelation χ a b = ∑ x : ZMod p, χ (ratio A B x) := by
    unfold shiftedCorrelation
    let F (x : ZMod p) := χ (∏ j : Fin r, (x - a j)) / χ (∏ j : Fin r, (x - b j))
    change (∑ x, F x) = _
    calc
      _ = ∑ x : ZMod p, F (x + a i) := (Equiv.sum_comp (Equiv.addRight (a i)) F).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        have eA : (∏ j : Fin r, ((x + a i) - a j)) = (block A).eval x := by
          simp only [block, line, eval_prod, eval_add, eval_X, eval_C, A]
          exact Finset.prod_congr rfl (fun _ _ => by ring)
        have eB : (∏ j : Fin r, ((x + a i) - b j)) = (block B).eval x := by
          simp only [block, line, eval_prod, eval_add, eval_X, eval_C, B]
          exact Finset.prod_congr rfl (fun _ _ => by ring)
        dsimp only [F]
        rw [eA, eB, ratio]
        let C : ZMod p →*₀ ℂ := χ.toMonoidWithZeroHom
        change C ((block A).eval x) / C ((block B).eval x) =
          C ((block A).eval x / (block B).eval x)
        exact (map_div₀ C _ _).symm
  simpa only [he] using h

/-- The arbitrary-order Weil estimate gives the weighted prime factor of the
complete correlation used by Burgess amplification. -/
theorem prime_good_general {p r : ℕ} [hp : Fact p.Prime] :
    Good p r ((2 * r + 2 : ℕ) : ℝ) := by
  intro B χ hc v i hi
  let K : ℝ := ((2 * r + 2 : ℕ) : ℝ)
  let f (j : Positions r) := w p (v i) (v j)
  let J := ∏ j ∈ univ.erase i, f j
  have hK : (2 : ℝ) ≤ K := by
    dsimp [K]
    exact_mod_cast (show 2 ≤ 2 * r + 2 by omega)
  have j0 : 0 < J := Finset.prod_pos (fun j hj => by
    dsimp [f, w]
    rw [ite_eq_right (hi j (mem_erase.mp hj).1)]
    exact Nat.gcd_pos_of_pos_left _ hp.out.pos)
  have j1 : (1 : ℝ) ≤ J := by exact_mod_cast j0
  have p1 : (1 : ℝ) ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hp.out.pos : (1 : ℝ) ≤ p)
  change ‖corrQ χ v‖ ≤ K * Real.sqrt p * (J : ℝ)
  have hscale : (2 : ℝ) ≤ K * Real.sqrt p := by nlinarith only [hK, p1, mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr p1)]
  have triv (hpJ : p ≤ J) : ‖corrQ χ v‖ ≤ K * Real.sqrt p * (J : ℝ) := by
    apply (trivialQ χ v).trans
    have he : (p : ℝ) ≤ J := by exact_mod_cast hpJ
    exact he.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
  by_cases small : p < 3
  · apply (trivialQ χ v).trans
    have hp' : (p : ℝ) ≤ 2 := by exact_mod_cast (show p ≤ 2 by omega)
    exact hp'.trans (hscale.trans (le_mul_of_one_le_right (by positivity) j1))
  let t (j : Positions r) : ZMod p := (v j).val
  by_cases sep : ∀ j, j ≠ i → t j ≠ t i
  · have hχ : χ ≠ 1 := by
      intro he
      subst χ
      have h : (1 : DirichletCharacter ℂ p).conductor = p := hc
      rw [DirichletCharacter.conductor_one] at h
      have := hp.out.two_le
      omega
    let a (j : Fin r) := t (.inl j)
    let b (j : Fin r) := t (.inr j)
    have he : corrQ χ v = shiftedCorrelation χ a b := by
      rw [as_terms]
      rfl
    have hbound : ‖corrQ χ v‖ ≤ ((2 * r : ℕ) : ℝ) * Real.sqrt p := by
      rw [he]
      cases i with
      | inl i =>
        exact shiftedCorrelation_bound (by omega) χ hχ a b i
          (fun j hj => sep (.inl j) (by simpa using hj)) (fun j => sep (.inr j) (by simp))
      | inr i =>
        rw [swap_shiftedCorrelation]
        exact shiftedCorrelation_bound (by omega) χ⁻¹ (inv_ne_one.mpr hχ) b a i
          (fun j hj => sep (.inr j) (by simpa using hj)) (fun j => sep (.inl j) (by simp))
    apply hbound.trans
    have h₂r : ((2 * r : ℕ) : ℝ) ≤ K := by
      dsimp [K]
      exact_mod_cast (show 2 * r ≤ 2 * r + 2 by omega)
    exact (mul_le_mul_of_nonneg_right h₂r (Real.sqrt_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) j1)
  · push Not at sep
    obtain ⟨j, hne, he⟩ := sep
    have hcast : (v j).val ≡ (v i).val [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp he
    have hd : p ∣ Nat.dist (v i).val (v j).val := by
      by_cases h : (v i).val ≤ (v j).val
      · rw [Nat.dist_eq_sub_of_le h]
        exact (Nat.modEq_iff_dvd' h).mp hcast.symm
      · rw [Nat.dist_eq_sub_of_le_right (by omega)]
        exact (Nat.modEq_iff_dvd' (by omega)).mp hcast
    have hw : p ∣ f j := by
      dsimp [f, w]
      rw [ite_eq_right (hi j hne)]
      exact Nat.dvd_gcd dvd_rfl hd
    exact triv (Nat.le_of_dvd j0 (hw.trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne, mem_univ _⟩))))

theorem prime_square_good_general {p r : ℕ} [hp : Fact p.Prime] [NeZero (p ^ 2)] :
    Good (p ^ 2) r ((2 * r + 2 : ℕ) : ℝ) := by
  intro B χ hc v i hi
  have hr : 0 < r := by
    cases i with
    | inl k => exact Nat.zero_lt_of_lt k.isLt
    | inr k => exact Nat.zero_lt_of_lt k.isLt
  have hp' := hp.out
  have h := PetrowYoungMarked.marked_correlation hp'.one_lt hp'.squarefree hr χ hc v i hi
  rw [Nat.Prime.primeFactors hp', card_singleton, pow_one] at h
  have hweight : (∏ j ∈ univ.erase i, w p (v i) (v j)) ≤
      ∏ j ∈ univ.erase i, w (p ^ 2) (v i) (v j) := by
    apply prod_le_prod
    intro j hj
    simp only [w, ite_eq_right (hi j (mem_erase.mp hj).1)]
    apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp'.pos _))
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_pow_self p (by decide)))
      (Nat.gcd_dvd_right _ _)
  have hK : ((2 * r : ℕ) : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * r ≤ 2 * r + 2 by omega)
  have hp_sqrt : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg _)
  rw [hp_sqrt]
  apply h.trans
  rw [mul_comm (p : ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg p))
    (by exact_mod_cast hweight) (Nat.cast_nonneg _) (by positivity)

private theorem good_transport {m n r : ℕ} [NeZero m] [NeZero n] {K : ℝ}
    (h : m = n) (hm : Good m r K) : Good n r K := by
  subst n
  exact hm

/-- The local input to Burgess's moment bound for every cube-free modulus. -/
theorem cubefree_good_general (r q : ℕ) [NeZero q] (hq : 1 < q)
    (hcf : ∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q) :
    Good q r ((((2 * r + 2 : ℕ) : ℝ)) ^ q.primeFactors.card) := by
  let K : ℝ := ((2 * r + 2 : ℕ) : ℝ)
  change Good q r (K ^ q.primeFactors.card)
  have aux (m : ℕ) : ∀ [NeZero m], 1 < m → (∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ m) →
      Good m r (K ^ m.primeFactors.card) := by
    induction m using Nat.recOnPrimeCoprime with
    | zero => intro _ hm; omega
    | prime_pow p a pp =>
      intro inst hm hc
      let _ : Fact p.Prime := ⟨pp⟩
      have ha : a ≠ 0 := by
        intro he
        simp [he] at hm
      have hal : a ≤ 2 := by
        by_contra! h
        exact hc p pp (pow_dvd_pow p (by omega))
      rw [Nat.primeFactors_prime_pow ha pp, card_singleton, pow_one]
      have hcases : a = 1 ∨ a = 2 := by omega
      rcases hcases with rfl | rfl
      · exact good_transport (pow_one p).symm (prime_good_general (p := p))
      · exact prime_square_good_general (p := p)
    | coprime a b ha hb hab ia ib =>
      intro inst hm hc
      let _ : NeZero a := ⟨by omega⟩
      let _ : NeZero b := ⟨by omega⟩
      have hca (p : ℕ) (hp : p.Prime) (h : p ^ 3 ∣ a) :=
        hc p hp (h.trans (Nat.dvd_mul_right a b))
      have hcb (p : ℕ) (hp : p.Prime) (h : p ^ 3 ∣ b) :=
        hc p hp (h.trans (Nat.dvd_mul_left b a))
      have hset := Nat.primeFactors_mul (NeZero.ne a) (NeZero.ne b)
      have hd : Disjoint a.primeFactors b.primeFactors := by
        apply disjoint_left.mpr
        intro p hp hp'
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (by
          rw [← hab]
          exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp'))
      rw [hset, card_union_of_disjoint hd, pow_add]
      exact good_mul hab (by positivity) (by positivity) (ia ha hca) (ib hb hcb)
  exact aux q hq hcf

/-- Complete even moments from a bound for configurations with an isolated shift. -/
theorem weighted_moment_general {q r B : ℕ} [NeZero q] (hr : 0 < r)
    (χ : DirichletCharacter ℂ q) (L : ℝ) (hL : 0 ≤ L)
    (hmark : ∀ v : Positions r → Fin B, ∀ i, (∀ j, j ≠ i → v j ≠ v i) →
      ‖corrQ χ v‖ ≤ L * (∏ j ∈ univ.erase i, w q (v i) (v j) : ℕ)) :
    (∑ x : ZMod q, ‖∑ j : Fin B, χ (x - sh (p := q) j)‖ ^ (2 * r)) ≤
      L * ((2 * r : ℕ) : ℝ) * 2 ^ (2 * r) *
        (q.divisors.card : ℝ) ^ (2 * r) * (B : ℝ) ^ (2 * r) +
        (r : ℝ) ^ (2 * r) * (B : ℝ) ^ r * q := by
  classical
  let k := 2 * r
  let J (v : Positions r → Fin B) (i : Positions r) := ∏ j ∈ univ.erase i, w q (v i) (v j)
  let E := (univ : Finset (Positions r → Fin B)).filter exceptional
  have hE : (∑ v : Positions r → Fin B, if exceptional v then (q : ℝ) else 0) =
      (E.card : ℝ) * q := by rw [← sum_filter]; simp [E]
  have hcard : (E.card : ℝ) ≤ (r : ℝ)^k * (B : ℝ)^r := by
    exact_mod_cast exceptional_count r B hr
  have bound (v : Positions r → Fin B) :
      ‖corrQ χ v‖ ≤ L * ((∑ i, J v i : ℕ) : ℝ) + (if exceptional v then (q : ℝ) else 0) := by
    by_cases hv : exceptional v
    · rw [ite_eq_left hv]
      exact (trivialQ χ v).trans (le_add_of_nonneg_left (mul_nonneg hL (Nat.cast_nonneg _)))
    · rw [ite_eq_right hv, add_zero]
      unfold exceptional at hv
      push Not at hv
      obtain ⟨i, hi⟩ := hv
      have hle : J v i ≤ ∑ j, J v j := single_le_sum (f := J v) (by simp) (mem_univ i)
      exact (hmark v i (fun j hj => (hi j hj.symm).symm)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hL)
  have hJ : (∑ v : Positions r → Fin B, ∑ i, J v i) ≤ k * B * (2 * B * q.divisors.card) ^ (k - 1) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Positions r, B * (2 * B * q.divisors.card) ^ (k - 1) := by
        apply sum_le_sum
        intro i hi
        simpa only [Positions, Fintype.card_sum, Fintype.card_fin, ← two_mul, k, J] using
          (marked_sum (B := B) (NeZero.ne q) i)
      _ = _ := by simp [Positions, k, two_mul]; ring
  have hJ' : k * B * (2 * B * q.divisors.card) ^ (k - 1) ≤
      k * 2 ^ k * q.divisors.card ^ k * B ^ k := by
    have hk : k - 1 + 1 = k := by dsimp [k]; omega
    have hτ : 1 ≤ q.divisors.card :=
      card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, NeZero.ne q⟩⟩
    calc
      _ = k * (2 * q.divisors.card) ^ (k - 1) * B ^ k := by
        rw [show 2 * B * q.divisors.card = 2 * q.divisors.card * B by ring, mul_pow]
        rw [show B ^ k = B ^ (k - 1) * B from by rw [← pow_succ, hk]]
        ring
      _ ≤ k * (2 * q.divisors.card) ^ k * B ^ k := by
        gcongr
        exact Nat.sub_le _ _
      _ = _ := by rw [mul_pow]; ring
  have hreal : (∑ v : Positions r → Fin B, ((∑ i, J v i : ℕ) : ℝ)) ≤
      (k : ℝ) * 2 ^ k * (q.divisors.card : ℝ)^k * (B : ℝ)^k := by
    exact_mod_cast hJ.trans hJ'
  apply (momentQ (r := r) χ).trans ((sum_le_sum fun v _ => bound v).trans ?_)
  rw [sum_add_distrib, ← mul_sum, hE]
  exact add_le_add
    (by simpa only [mul_assoc, k] using mul_le_mul_of_nonneg_left hreal hL)
    (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg q))

/-- At the Burgess cutoff, the moment for a cube-free modulus is bounded by
the diagonal scale, up to a fixed power of the divisor function. -/
theorem cubefree_moment_general (r q : ℕ) [NeZero q] (hr : 0 < r) (hq : 1 < q)
    (hcf : ∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q)
    (χ : DirichletCharacter ℂ q) (hc : χ.IsPrimitive) :
    let B := Blen q (2 * r)
    (∑ x : ZMod q, ‖∑ j : Fin B, χ (x - sh (p := q) j)‖ ^ (2 * r)) ≤
      (((2 * r : ℕ) : ℝ) * 2 ^ (2 * r) + (r : ℝ) ^ (2 * r)) *
        (q.divisors.card : ℝ) ^ (4 * r + 2) * (q : ℝ) * (B : ℝ) ^ r := by
  let k := 2 * r
  let B := Blen q k
  let τ : ℝ := q.divisors.card
  let K : ℝ := ((2 * r + 2 : ℕ) : ℝ)
  have hτ : 1 ≤ τ := by
    dsimp [τ]
    exact_mod_cast (card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, NeZero.ne q⟩⟩ :
      1 ≤ q.divisors.card)
  have hK : K ^ q.primeFactors.card ≤ τ ^ (k + 2) := by
    dsimp only [K, k, τ]
    exact_mod_cast PetrowYoungSquarefreeMoment.prime_degree_cost (NeZero.ne q) (k + 2)
  have hB := (B_props (p := q) (NeZero.pos q) (by dsimp [k]; omega : 1 ≤ k)).2.2.1
  have hBs : (B : ℝ)^r ≤ Real.sqrt q := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul, mul_comm r 2]
    exact hB
  have hs : Real.sqrt q * (B : ℝ)^r ≤ (q : ℝ) := calc
    _ ≤ Real.sqrt q * Real.sqrt q := mul_le_mul_of_nonneg_left hBs (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hJ := weighted_moment_general (B := B) hr χ (K ^ q.primeFactors.card * Real.sqrt q)
    (by positivity) (cubefree_good_general r q hq hcf B χ hc)
  apply hJ.trans
  change K ^ q.primeFactors.card * Real.sqrt q * (k : ℝ) * 2 ^ k * τ ^ k * (B : ℝ)^k +
      (r : ℝ)^k * (B : ℝ)^r * q ≤
    ((k : ℝ) * 2 ^ k + (r : ℝ)^k) * τ ^ (4 * r + 2) * q * (B : ℝ)^r
  have he : 4 * r + 2 = (k + 2) + k := by dsimp [k]; omega
  have hmono := mul_le_mul hK hs (by positivity : 0 ≤ Real.sqrt q * (B : ℝ)^r)
    (by positivity : 0 ≤ τ ^ (k + 2))
  have hmain := mul_le_mul_of_nonneg_right hmono
    (show 0 ≤ ((k : ℝ) * 2 ^ k * τ ^ k * (B : ℝ)^r) by positivity)
  have hdiag := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (n := 4 * r + 2) hτ)
    (show 0 ≤ (r : ℝ)^k * (q : ℝ) * (B : ℝ)^r by positivity)
  have hBp : (B : ℝ)^k = (B : ℝ)^r * (B : ℝ)^r := by
    rw [← pow_add, show r + r = k by dsimp [k]; omega]
  rw [he, pow_add τ] at hdiag ⊢
  rw [hBp]
  nlinarith only [hmain, hdiag]

#print axioms prime_good_general
#print axioms prime_square_good_general
#print axioms cubefree_good_general
#print axioms weighted_moment_general
#print axioms cubefree_moment_general

end
end PetrowYoungHigh
