import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

theorem Conjectures.Goldbach.AlpogeWangLowFareyDispersionLargeGcd : (
by
  classical
  exact
    ∀ (N D f K T : ℕ) (B : ℝ) (a : ℕ → ℕ → ℂ),
      0 < f → 0 < K → 0 ≤ B →
      (∀ n ∈ Finset.Icc 1 N, n.divisors.card ≤ T) →
      (∀ d n : ℕ, ‖a d n‖ ≤ B) →
      ‖∑ n ∈ Finset.Icc (f+1) N,
        ∑ d₁ ∈ (Finset.Icc 1 D).filter (fun d => d ∣ n),
          ∑ d₂ ∈ (Finset.Icc 1 D).filter
            (fun d => d ∣ n-f ∧ K < Nat.gcd d₁ d),
            a d₁ n * star (a d₂ (n-f))‖ ≤
        (N : ℝ) * (f.divisors.card : ℝ) * (T : ℝ)^2 * B^2 / (K : ℝ)
) := by
  classical
  intro N D f K T B a hf hK hB hT ha
  let M := Finset.Icc (f+1) N
  let G := f.divisors.filter (fun g => K < g)
  let P (n : ℕ) := (Finset.Icc 1 D).filter (fun d => d ∣ n)
  let Q (n d₁ : ℕ) := (Finset.Icc 1 D).filter (fun d₂ => d₂ ∣ n-f ∧ K < Nat.gcd d₁ d₂)
  let C : ℝ := (T:ℝ)^2*B^2
  let W (n : ℕ) := ∑ d₁ ∈ P n, ∑ d₂ ∈ Q n d₁, a d₁ n*star (a d₂ (n-f))
  change ‖∑ n ∈ M, W n‖ ≤ _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hgK : (0:ℝ)<K := by exact_mod_cast hK
  have hTreal : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have hIndex (n : ℕ) (hn : n ∈ M) :
      0 < n ∧ 0 < n-f ∧ n ∈ Finset.Icc 1 N ∧ n-f ∈ Finset.Icc 1 N := by
    have h := Finset.mem_Icc.mp hn
    exact ⟨by omega,by omega,Finset.mem_Icc.mpr ⟨by omega,h.2⟩,
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hGcd (n d₁ d₂ : ℕ) (hn : n ∈ M) (hd₁ : d₁ ∈ P n) (hd₂ : d₂ ∈ Q n d₁) :
      Nat.gcd d₁ d₂ ∈ G ∧ Nat.gcd d₁ d₂ ∣ n := by
    obtain ⟨_,hdn⟩ := Finset.mem_filter.mp hd₁
    obtain ⟨_,hdn',hgK'⟩ := Finset.mem_filter.mp hd₂
    have h₁ := (Nat.gcd_dvd_left d₁ d₂).trans hdn
    have h₂ := (Nat.gcd_dvd_right d₁ d₂).trans hdn'
    have hsub := Nat.dvd_sub h₁ h₂
    have he : n-(n-f)=f := by have h := (Finset.mem_Icc.mp hn).1; omega
    rw [he] at hsub
    exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hsub,hf.ne'⟩,hgK'⟩,h₁⟩
  have hN (n : ℕ) (hn : n ∈ M) : ‖W n‖ ≤ C := by
    obtain ⟨hn₀,hn'₀,hnN,hn'N⟩ := hIndex n hn
    have ha₁ : (P n).card ≤ T := (Finset.card_le_card (show P n ⊆ n.divisors from by
      intro d hd; exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hn₀.ne'⟩)).trans (hT n hnN)
    have ha₂ (d : ℕ) : (Q n d).card ≤ T := (Finset.card_le_card
      (show Q n d ⊆ (n-f).divisors from by
        intro e he
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp he).2.1,hn'₀.ne'⟩)).trans (hT (n-f) hn'N)
    dsimp only [W]
    calc
      _ ≤ ∑ d ∈ P n, ‖∑ e ∈ Q n d,a d n*star (a e (n-f))‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ P n, (T:ℝ)*B^2 := by
        refine Finset.sum_le_sum fun d _ => ?_
        calc
          _ ≤ ∑ e ∈ Q n d, ‖a d n*star (a e (n-f))‖ := norm_sum_le _ _
          _ ≤ ∑ _e ∈ Q n d,B^2 := Finset.sum_le_sum fun e _ => by
            rw [norm_mul,norm_star,pow_two]
            exact mul_le_mul (ha d n) (ha e (n-f)) (norm_nonneg _) hB
          _ = ((Q n d).card:ℝ)*B^2 := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ha₂ d) (sq_nonneg _)
      _ = ((P n).card:ℝ)*((T:ℝ)*B^2) := by simp
      _ ≤ (T:ℝ)*((T:ℝ)*B^2) := mul_le_mul_of_nonneg_right (by exact_mod_cast ha₁) (by positivity)
      _ = _ := by dsimp only [C]; ring
  have hTerm (n : ℕ) (hn : n ∈ M) :
      ‖W n‖ ≤ ∑ g ∈ G, if g ∣ n then C else 0 := by
    by_cases h : ∃ g ∈ G, g ∣ n
    · obtain ⟨g,hg,hgn⟩ := h
      refine (hN n hn).trans ?_
      have hsum := Finset.single_le_sum
        (f:=fun g => if g ∣ n then C else 0) (fun g _ => by split_ifs <;> positivity) hg
      simpa only [if_pos hgn] using hsum
    · have he (d : ℕ) (hd : d ∈ P n) : Q n d = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hg,hgn⟩ := hGcd n d e hn hd he
        exact h ⟨_,hg,hgn⟩
      have hzero : W n = 0 := by
        dsimp only [W]
        apply Finset.sum_eq_zero
        intro d hd
        simp [he d hd]
      rw [hzero,norm_zero]
      exact Finset.sum_nonneg (fun g _ => by split_ifs <;> positivity)
  have count (g : ℕ) (hg : g ∈ G) : (((M.filter (fun n => g ∣ n)).card : ℕ):ℝ) ≤ (N:ℝ)/g := by
    let L := M.filter (fun n => g ∣ n)
    have hm : Set.MapsTo (fun n : ℕ => n/g) L (Finset.Ioc 0 (N/g)) := by
      intro n hn
      change n ∈ L at hn
      obtain ⟨hnM,hgn⟩ := Finset.mem_filter.mp hn
      have hnn := Finset.mem_Icc.mp hnM
      have hnpos : 0 < n/g := by
        by_contra! h
        have hs := Nat.div_mul_cancel hgn
        rw [Nat.eq_zero_of_le_zero h,zero_mul] at hs
        omega
      exact Finset.mem_Ioc.mpr ⟨hnpos,Nat.div_le_div_right hnn.2⟩
    have hi : (L : Set ℕ).InjOn (fun n : ℕ => n/g) := by
      intro n hn m hm' he
      change n ∈ L at hn
      change m ∈ L at hm'
      have h₁ := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
      have h₂ := Nat.div_mul_cancel (Finset.mem_filter.mp hm').2
      exact h₁.symm.trans ((congrArg (fun k : ℕ => k*g) he).trans h₂)
    have hcount := Finset.card_le_card_of_injOn _ hm hi
    rw [Nat.card_Ioc,tsub_zero] at hcount
    exact (show (L.card:ℝ) ≤ ((N/g:ℕ):ℝ) by exact_mod_cast hcount).trans Nat.cast_div_le
  have hGbound (g : ℕ) (hg : g ∈ G) :
      (∑ n ∈ M, if g ∣ n then C else 0) ≤ ((N:ℝ)/(K:ℝ))*C := by
    rw [←Finset.sum_filter]
    have hg' : (K:ℝ) ≤ g := by exact_mod_cast (Finset.mem_filter.mp hg).2.le
    calc
      _ = ((M.filter (fun n => g ∣ n)).card:ℝ)*C := by simp
      _ ≤ ((N:ℝ)/g)*C := mul_le_mul_of_nonneg_right (count g hg) hC
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hgK hg') hC
  calc
    _ ≤ ∑ n ∈ M, ‖W n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ M, ∑ g ∈ G, if g ∣ n then C else 0 := Finset.sum_le_sum hTerm
    _ = ∑ g ∈ G, ∑ n ∈ M, if g ∣ n then C else 0 := Finset.sum_comm
    _ ≤ ∑ _g ∈ G,((N:ℝ)/(K:ℝ))*C := Finset.sum_le_sum hGbound
    _ = (G.card:ℝ)*(((N:ℝ)/(K:ℝ))*C) := by simp
    _ ≤ (f.divisors.card:ℝ)*(((N:ℝ)/(K:ℝ))*C) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hC)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := by dsimp only [C]; ring
