import RenyiLib
open Finset AnalyticNumberTheory.SieveMethods
namespace BlueInverse
noncomputable section

def dev (A : ℕ → ℝ) (M B p r : ℕ) : ℝ :=
  (∑ n ∈ (Ioc M (M+B)).filter (fun n => n ≡ r [MOD p]), A n) -
    (∑ n ∈ Ioc M (M+B), A n) / p

theorem variance (A : ℕ → ℝ) (M B Q : ℕ) (hB : 1 ≤ B) (hQ : 1 ≤ Q) :
    ∑ p ∈ (Icc 1 Q).filter Nat.Prime, (p:ℝ) * ∑ r ∈ range p, dev A M B p r ^ 2 ≤
    ((B:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ Ioc M (M+B), A n ^ 2 := by
  have h := renyi_prime_variance_large_sieve (fun n => (A n : ℂ)) M hB hQ
  unfold residueSum at h
  simp only [← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  exact h

theorem residue_inj (p : ℕ) [Fact p.Prime] (D : ZMod p) (hd : D ≠ 0)
    (s : Finset ℕ) (hs : ∀ i ∈ s, i < p) (r : ℕ → ℕ)
    (rel : ∀ i ∈ s, (i:ZMod p)*(r i:ZMod p) = D) : Set.InjOn r s := by
  intro i hi j hj e
  have a := rel i hi
  rw [e] at a
  have nz : (r j:ZMod p) ≠ 0 := by
    intro h
    rw [h,mul_zero] at a
    exact hd a.symm
  have eq := mul_right_cancel₀ nz (a.trans (rel j hj).symm)
  have t := congrArg ZMod.val eq
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (hs _ hi),Nat.mod_eq_of_lt (hs _ hj)] using t

def rows (Q : ℕ) (s : ℕ → Finset ℕ) :=
  ((Icc 1 Q).filter Nat.Prime).sigma s

theorem restricted_variance (A : ℕ → ℝ) (M B Q : ℕ) (hb : 1 ≤ B) (hq : 1 ≤ Q)
    (s : ℕ → Finset ℕ) (r : ℕ → ℕ → ℕ)
    (hin : ∀ p ∈ (Icc 1 Q).filter Nat.Prime, ∀ i ∈ s p, r p i < p)
    (inj : ∀ p ∈ (Icc 1 Q).filter Nat.Prime, Set.InjOn (r p) (s p)) :
    (∑ x ∈ rows Q s, (x.1:ℝ)*dev A M B x.1 (r x.1 x.2)^2) ≤
    ((B:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ Ioc M (M+B), A n ^ 2 := by
  apply le_trans _ (variance A M B Q hb hq)
  rw [rows,sum_sigma]
  refine sum_le_sum fun p hp => ?_
  simp only [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sub : (s p).image (r p) ⊆ range p := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (hin p hp i hi)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
  rw [sum_image (inj p hp)]

theorem inverse_sieve (A : ℕ → ℝ) (M B Q : ℕ) (hb : 1 ≤ B) (hq : 1 ≤ Q)
    (s : ℕ → Finset ℕ) (r : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (hin : ∀ p ∈ (Icc 1 Q).filter Nat.Prime, ∀ i ∈ s p, r p i < p)
    (inj : ∀ p ∈ (Icc 1 Q).filter Nat.Prime, Set.InjOn (r p) (s p)) :
    (∑ x ∈ rows Q s, w x.1 x.2 * dev A M B x.1 (r x.1 x.2))^2 ≤
      (∑ x ∈ rows Q s, (w x.1 x.2)^2/(x.1:ℝ)) *
      (((B:ℝ)-1+(Q:ℝ)^2) * ∑ n ∈ Ioc M (M+B), A n ^ 2) := by
  let a := fun x : (Σ _ : ℕ, ℕ) => w x.1 x.2 / Real.sqrt x.1
  let b := fun x : (Σ _ : ℕ, ℕ) => Real.sqrt x.1 * dev A M B x.1 (r x.1 x.2)
  have c := sum_mul_sq_le_sq_mul_sq (rows Q s) a b
  have e : ∑ x ∈ rows Q s, a x*b x =
      ∑ x ∈ rows Q s, w x.1 x.2 * dev A M B x.1 (r x.1 x.2) := by
    refine sum_congr rfl fun x hx => ?_
    have hp := (mem_filter.mp (mem_sigma.mp hx).1).2.pos
    unfold a b
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [e] at c
  simp only [a,b,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at c
  exact c.trans (mul_le_mul_of_nonneg_left (restricted_variance A M B Q hb hq s r hin inj)
    (sum_nonneg fun _ _ => by positivity))
end
end BlueInverse
#print axioms BlueInverse.residue_inj
#print axioms BlueInverse.inverse_sieve


