import BlueUnionTarget
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical BlueMobius
namespace TriangleSpectrum
noncomputable section
lemma tileC (q r : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ range (r*q), f i) = ∑ j ∈ range r, ∑ k ∈ range q, f (r*k+j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ (n:=q),sum_add_distrib]


lemma rat_basic (q n : ℕ) : ‖ratSum q n‖ ≤ (q:ℝ) := by
  unfold ratSum
  apply (norm_sum_le _ _).trans
  simp only [norm_e,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card (filter_subset _ _)).trans (card_range q).le

theorem prime_away (p u n : ℕ) (hp : p.Prime) (hu : 0 < u) (hc : p.Coprime u)
    (hn : ¬p ∣ n) : ratSum (p*u) n = -ratSum u n := by
  let f (a : ℕ) := e ((a/(p*u):ℝ)*n)
  let S := (range (p*u)).filter (fun a => a.Coprime u)
  have hp0 := hp.pos
  have all : (∑ a ∈ S, f a) = 0 := by
    unfold S f
    rw [sum_filter,Nat.mul_comm p u,tileC]
    refine sum_eq_zero fun j _ => ?_
    have rel (k : ℕ) : (u*k+j).Coprime u ↔ j.Coprime u := by
      rw [Nat.add_comm,Nat.coprime_add_mul_left_left]
    simp_rw [rel]
    by_cases h : j.Coprime u
    · simp only [ite_eq_left h]
      have phase (k : ℕ) :
          e ((↑(u*k+j:ℕ)/((p:ℝ)*u))*n) =
          e ((j/((p:ℝ)*u))*n) * e ((↑(n%p:ℕ):ℝ)*k/p) := by
        let v := n/p
        rw [← e_add,← e_add_int ((j/((p:ℝ)*u))*n+(↑(n%p:ℕ):ℝ)*k/p) (↑(v*k:ℕ):ℤ)]
        congr 1
        have e1 : (↑(n%p:ℕ):ℝ)+(p:ℝ)*(↑v:ℝ)=n := by dsimp [v];exact_mod_cast Nat.mod_add_div n p
        push_cast
        field_simp
        linear_combination -(k:ℝ)*u*e1
      simp_rw [phase]
      rw [← mul_sum,sum_e_div_prime_eq_zero hp0 (Nat.pos_of_ne_zero fun e =>
        hn (Nat.dvd_of_mod_eq_zero e)) (Nat.mod_lt _ hp0),mul_zero]
    · simp [h]
  have b : (∑ a ∈ S with p ∣ a, f a) = ratSum u n := by
    symm
    unfold ratSum
    apply sum_bij (fun i _ => p*i)
    · intro i hi
      obtain ⟨t,c⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left
        (mem_range.mp t) hp0),Nat.coprime_mul_iff_left.mpr ⟨hc,c⟩⟩,dvd_mul_right _ _⟩
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left hp0 e
    · intro a ha
      obtain ⟨v,⟨k,rfl⟩⟩ := mem_filter.mp ha
      obtain ⟨t,c⟩ := mem_filter.mp v
      exact ⟨k,mem_filter.mpr ⟨mem_range.mpr ((mul_lt_mul_iff_right₀ hp0).mp (mem_range.mp t)),
        (Nat.coprime_mul_iff_left.mp c).2⟩,rfl⟩
    · intro i _
      unfold f
      push_cast
      rw [mul_div_mul_left _ _ (by positivity : (p:ℝ) ≠ 0)]
  have z : (∑ a ∈ S with ¬p ∣ a, f a) = ratSum (p*u) n := by
    have eq : S.filter (fun a => ¬p ∣ a) = (range (p*u)).filter (fun a => a.Coprime (p*u)) := by
      ext a
      simp only [S,mem_filter,Nat.coprime_mul_iff_right,← hp.coprime_iff_not_dvd]
      rw [show p.Coprime a ↔ a.Coprime p from Nat.coprime_comm]
      tauto
    rw [eq]
    simp [ratSum,f]
  rw [← sum_filter_add_sum_filter_not S (fun a => p ∣ a) f,b,z] at all
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact all)

end
end TriangleSpectrum
#print axioms TriangleSpectrum.prime_away
