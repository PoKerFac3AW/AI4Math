import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
theorem large_count : ∀ n : ℕ, 3 ≤ n → (∑ q ∈ (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2), ((Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter (fun t => ¬ Nat.Prime t ∧ ArithmeticFunction.vonMangoldt t ≠ 0)).card) ≤ ⌊3 * (n:ℝ) ^ (3/4:ℝ)⌋₊ * ⌊3 * Real.log (n:ℝ) / Real.log 2⌋₊ * 2 := by
  intro n hn
  classical
  let Q := (Finset.Icc 2 n).filter (fun q => n ≤ q ^ 4 ∧ n < q ^ 2)
  let I (q : ℕ) := ((Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter (fun t => ¬ Nat.Prime t ∧ ArithmeticFunction.vonMangoldt t ≠ 0))
  let S := Q.sigma I
  have data : ∀ x : (Σ _ : ℕ, ℕ), x ∈ S →
      n < x.2 ∧ n^2 < x.2*x.1 ∧ x.2*x.1 ≤ n^2+2*n ∧ n < x.1^2 := by
    intro x hx
    obtain ⟨hq,ht⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq',_,hbig⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq2,hqn⟩ := Finset.mem_Icc.mp hq'
    have h0 : 0 < x.1 := by omega
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1
    have l := (Nat.div_lt_iff_lt_mul h0).mp hl
    refine ⟨?_,l,(Nat.le_div_iff_mul_le h0).mp hu,hbig⟩
    by_contra! h
    exact l.not_ge (by simpa [sq] using Nat.mul_le_mul h hqn)
  have hex : ∀ t : ℕ, ∃ a k : ℕ, ¬ Nat.Prime t ∧ ArithmeticFunction.vonMangoldt t ≠ 0 →
      2 ≤ a ∧ 2 ≤ k ∧ a^k = t := by
    intro t
    by_cases h : ¬ Nat.Prime t ∧ ArithmeticFunction.vonMangoldt t ≠ 0
    · obtain ⟨a,k,ha,hk,he⟩ := (isPrimePow_nat_iff t).mp
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h.2)
      refine ⟨a,k,fun _ => ⟨ha.two_le, ?_, he⟩⟩
      by_contra! hf
      rw [show k = 1 by omega, pow_one] at he
      exact h.1 (he ▸ ha)
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose a k hak using hex
  let f := fun x : (Σ _ : ℕ, ℕ) => ((a x.2, k x.2), Nat.mod x.1 2)
  let T := (Finset.Icc 1 ⌊3 * (n:ℝ) ^ (3/4:ℝ)⌋₊ ×ˢ
    Finset.Icc 1 ⌊3 * Real.log (n:ℝ) / Real.log 2⌋₊) ×ˢ Finset.range 2
  have maps : Set.MapsTo f (↑S : Set (Σ _ : ℕ, ℕ)) ↑T := by
    intro x hx
    obtain ⟨ha,hk,he⟩ := hak x.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
    obtain ⟨_,_,hu,hbig⟩ := data x hx
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨show 1 ≤ a x.2 by omega, Nat.le_floor ?_⟩, Finset.mem_Icc.mpr
      ⟨show 1 ≤ k x.2 by omega, Nat.le_floor ?_⟩⟩, Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    · have base : (a x.2)^2 ≤ x.2 := (Nat.pow_le_pow_right (by omega) hk).trans he.le
      have h4 : (a x.2)^4 ≤ 3^4*n^3 := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
        calc
          n * a x.2 ^ 4 ≤ x.1^2 * (x.2)^2 :=
            Nat.mul_le_mul hbig.le (by rw [show 4 = 2*2 by decide, pow_mul]; exact Nat.pow_le_pow_left base _)
          _ = (x.2*x.1)^2 := by ring
          _ ≤ (9*n^2)^2 := Nat.pow_le_pow_left (by nlinarith) _
          _ = _ := by ring
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
      change ((a x.2:ℝ))^4 ≤ (3*(n:ℝ)^(3/4:ℝ))^4
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), show (3/4:ℝ)*(↑(4:ℕ)) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
      exact_mod_cast h4
    · have hs : x.2 ≤ n^3 := by
        have := Nat.le_mul_of_pos_right x.2 (show 0 < x.1 by nlinarith)
        nlinarith [Nat.mul_le_mul_right (n^2) hn, Nat.mul_le_mul_right n hn]
      have hh : (2:ℕ)^(k x.2) ≤ n^3 := (Nat.pow_le_pow_left ha _).trans (he.symm ▸ hs)
      have hl := Real.log_le_log (x := (2:ℝ)^(k x.2)) (y := (n:ℝ)^3) (by positivity) (by exact_mod_cast hh)
      rw [Real.log_pow, Real.log_pow] at hl
      apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
      simpa [f] using hl
  have inj : Set.InjOn f (↑S : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy e
    have ex := (hak x.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2).2.2
    have ey := (hak y.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2).2.2
    simp only [f, Prod.mk.injEq] at e
    rw [e.1.1,e.1.2] at ex
    have ht := ex.symm.trans ey
    obtain ⟨h,l,u,_⟩ := data x hx
    obtain ⟨_,l',u',_⟩ := data y hy
    rw [← ht] at l' u'
    have h1 : x.1 < y.1 + 2 := by
      by_contra! he
      nlinarith [Nat.mul_le_mul_left x.2 he]
    have h2 : y.1 < x.1 + 2 := by
      by_contra! he
      nlinarith [Nat.mul_le_mul_left x.2 he]
    have xx : 2 * (x.1 / 2) + Nat.mod x.1 2 = x.1 := Nat.div_add_mod x.1 2
    have yy : 2 * (y.1 / 2) + Nat.mod y.1 2 = y.1 := Nat.div_add_mod y.1 2
    exact Sigma.ext (by omega) (heq_of_eq ht)
  have hc := Finset.card_le_card_of_injOn f maps inj
  simpa only [S, T, Finset.card_sigma, Finset.card_product, Nat.card_Icc,
    Nat.add_sub_cancel, Finset.card_range] using hc
#print axioms large_count
