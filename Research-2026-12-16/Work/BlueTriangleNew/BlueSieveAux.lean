import BlueSieveCharge

open Finset
namespace BlueSieveCharge
noncomputable section

lemma wt_sqfree {v : ℕ} (hv : Squarefree v) :
    wt v = ∏ p ∈ v.primeFactors, wt p := by
  have e := Nat.totient_mul_prod_primeFactors v
  rw [Nat.prod_primeFactors_of_squarefree hv, mul_comm v.totient] at e
  have h := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hv.ne_zero) e
  unfold wt
  rw [h, Nat.cast_prod, ← Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)]

lemma all_cap {q : ℕ} (hq : 0 < q) :
    ((q.totient : ℝ)/q) * (∏ p ∈ q.primeFactors, (1 + wt p)) = 1 := by
  have hg (p : ℕ) (hp : p ∈ q.primeFactors) : 0 < p-1 :=
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have he : (∏ p ∈ q.primeFactors, (1 + wt p)) =
      ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p-1:ℕ) : ℝ)) := by
    apply prod_congr rfl
    intro p hp
    unfold wt
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)]
    have h1 : (0:ℝ) < ((p-1:ℕ) : ℝ) := by exact_mod_cast hg p hp
    field_simp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
    push_cast
    ring
  rw [he, prod_div_distrib, div_mul_div_comm, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.totient_mul_prod_primeFactors]
  apply div_self
  have hp : 0 < ∏ p ∈ q.primeFactors, (p-1) := prod_pos hg
  exact_mod_cast (Nat.mul_pos hq hp).ne'

lemma cap_sqfree {q : ℕ} (hq : 0 < q) (V : Finset ℕ)
    (hv : ∀ v ∈ V, v ∣ q ∧ Squarefree v) :
    ((q.totient : ℝ)/q) * (∑ v ∈ V, wt v) ≤ 1 := by
  have hi : Set.InjOn Nat.primeFactors ↑V := by
    intro v hx w hy e
    simpa only [Nat.prod_primeFactors_of_squarefree (hv v hx).2,
      Nat.prod_primeFactors_of_squarefree (hv w hy).2] using
      congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) e
  have hs : V.image Nat.primeFactors ⊆ q.primeFactors.powerset := by
    intro t ht
    obtain ⟨v,hv',rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (Nat.primeFactors_mono (hv v hv').1 hq.ne')
  apply le_trans _ (all_cap hq).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [prod_one_add]
  calc
    _ = ∑ t ∈ V.image Nat.primeFactors, ∏ p ∈ t, wt p := by
      rw [sum_image hi]
      exact sum_congr rfl (fun v hx => wt_sqfree (hv v hx).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs
      (fun t _ _ => prod_nonneg (fun p _ => pos p))

theorem sieve_charge (q : ℕ) (hq : 0 < q) (R S : Finset ℕ) (V : ℕ → Finset ℕ)
    (hr : ∀ r ∈ R, 0 < r ∧ r.Coprime q)
    (hv : ∀ r ∈ R, ∀ v ∈ V r, v ∣ q ∧ Squarefree v ∧ r*v ∈ S) :
    ((q.totient : ℝ)/q) * (∑ r ∈ R, wt r * (∑ v ∈ V r, wt v)^2) ≤
       ∑ d ∈ S, wt d := by
  apply charge_square q R S V hr
  · exact fun r rx v vx => ⟨(hv r rx v vx).1,(hv r rx v vx).2.2⟩
  · exact fun r rx => cap_sqfree hq _ fun v vx =>
      ⟨(hv r rx v vx).1,(hv r rx v vx).2.1⟩

#print axioms sieve_charge
end
end BlueSieveCharge

