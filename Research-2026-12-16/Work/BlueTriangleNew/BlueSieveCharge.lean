import Mathlib

open Finset
namespace BlueSieveCharge
noncomputable section

def wt (n : ℕ) : ℝ := (n.totient : ℝ)⁻¹

lemma pos (n : ℕ) : 0 ≤ wt n := by
  unfold wt
  positivity

/-- The part coprime to q and the part dividing q are unique. -/
lemma split_unique {q r s v w : ℕ} (hr : 0 < r)
    (ha : r.Coprime q) (hb : s.Coprime q) (hv : v ∣ q) (hw : w ∣ q)
    (he : r*v=s*w) : r=s ∧ v=w := by
  have hrs : r ∣ s := (Nat.Coprime.of_dvd_right hw ha).dvd_of_dvd_mul_right
    (by rw [← he]; exact dvd_mul_right r v)
  have hsr : s ∣ r := (Nat.Coprime.of_dvd_right hv hb).dvd_of_dvd_mul_right
    (by rw [he]; exact dvd_mul_right s w)
  have e := Nat.dvd_antisymm hrs hsr
  subst s
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hr he⟩

/-- The squarefree factor split charges the ambient mass only once.
The ambient set may impose any further cutoff on the product. -/
theorem charge (q : ℕ) (R S : Finset ℕ) (V : ℕ → Finset ℕ)
    (hr : ∀ r ∈ R, 0 < r ∧ r.Coprime q)
    (hv : ∀ r ∈ R, ∀ v ∈ V r, v ∣ q ∧ r*v ∈ S) :
    (∑ r ∈ R, wt r * ∑ v ∈ V r, wt v) ≤ ∑ d ∈ S, wt d := by
  let prod : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1*x.2
  have hi : Set.InjOn prod ↑(R.sigma V) := by
    rintro ⟨r,v⟩ hx ⟨s,w⟩ hy he
    obtain ⟨hr',hv'⟩ := mem_sigma.mp hx
    obtain ⟨hs',hw'⟩ := mem_sigma.mp hy
    obtain ⟨e,f⟩ := split_unique (hr r hr').1 (hr r hr').2 (hr s hs').2
      (hv r hr' v hv').1 (hv s hs' w hw').1 he
    exact Sigma.ext e (heq_of_eq f)
  have hs : (R.sigma V).image prod ⊆ S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2⟩ := mem_sigma.mp hx
    exact (hv x.1 h1 x.2 h2).2
  calc
    _ = ∑ x ∈ (R.sigma V).image prod, wt x := by
      rw [sum_image hi, sum_sigma]
      apply sum_congr rfl
      intro r rx
      rw [mul_sum]
      apply sum_congr rfl
      intro v vx
      change wt r * wt v = wt (r*v)
      unfold wt
      rw [Nat.totient_mul (Nat.Coprime.of_dvd_right (hv r rx v vx).1 (hr r rx).2)]
      push_cast
      rw [mul_inv]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => pos i)

/-- Quadratic-to-linear estimate in (6), with the cap already normalized. -/
theorem charge_square (q : ℕ) (R S : Finset ℕ) (V : ℕ → Finset ℕ)
    (hr : ∀ r ∈ R, 0 < r ∧ r.Coprime q)
    (hv : ∀ r ∈ R, ∀ v ∈ V r, v ∣ q ∧ r*v ∈ S)
    (k : ℝ) (cap : ∀ r ∈ R, k * (∑ v ∈ V r, wt v) ≤ 1) :
    k * (∑ r ∈ R, wt r * (∑ v ∈ V r, wt v)^2) ≤ ∑ d ∈ S, wt d := by
  apply le_trans _ (charge q R S V hr hv)
  rw [mul_sum]
  apply sum_le_sum
  intro r rx
  have h : 0 ≤ wt r * ∑ v ∈ V r, wt v :=
    mul_nonneg (pos r) (sum_nonneg fun i _ => pos i)
  convert mul_le_mul_of_nonneg_left (cap r rx) h using 1 <;> ring

#print axioms split_unique
#print axioms charge
#print axioms charge_square
end
end BlueSieveCharge

