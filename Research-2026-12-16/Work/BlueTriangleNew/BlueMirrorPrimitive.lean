import Mathlib
open Finset
namespace BlueMirrorPrimitive
noncomputable section

/-- Positive representatives in (0,1], including 1/1 exactly once. -/
def block (f : ℝ → ℂ) (q : ℕ) : ℂ :=
  ∑ a ∈ Icc 1 q with Nat.Coprime a q, f ((a:ℝ)/q)

theorem reduce (n : ℕ) (hn : 0 < n) (f : ℝ → ℂ) :
    (∑ r ∈ Icc 1 n, f ((r:ℝ)/n)) =
      ∑ q ∈ Icc 1 n with q ∣ n, block f q := by
  unfold block
  rw [sum_sigma' (σ := fun _ => ℕ)]
  refine sum_bij'
    (fun r _ => ⟨n / Nat.gcd r n, r / Nat.gcd r n⟩)
    (fun p _ => p.2 * (n / p.1)) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr
    have h := Nat.gcd_pos_of_pos_right r hn
    have dn := Nat.gcd_dvd_right r n
    have dr := Nat.gcd_dvd_left r n
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,Nat.div_le_self _ _⟩,
      Nat.div_dvd_of_dvd dn⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,Nat.div_le_div_right hr2⟩,
      Nat.coprime_div_gcd_div_gcd h⟩⟩
    · exact Nat.div_pos (Nat.le_of_dvd hn dn) h
    · exact Nat.div_pos (Nat.le_of_dvd hr1 dr) h
  · rintro ⟨q,a⟩ hp
    simp only [mem_sigma, mem_filter, mem_Icc] at hp
    obtain ⟨⟨⟨hq,hqn⟩,hd⟩,⟨⟨ha,haq⟩,_⟩⟩ := hp
    exact mem_Icc.mpr ⟨Nat.mul_pos ha (Nat.div_pos hqn hq),
      (Nat.mul_le_mul_right _ haq).trans_eq (Nat.mul_div_cancel' hd)⟩
  · intro r hr
    have h := Nat.gcd_pos_of_pos_right r hn
    have dn := Nat.gcd_dvd_right r n
    have he := Nat.div_eq_of_eq_mul_right (Nat.div_pos (Nat.le_of_dvd hn dn) h)
      (Nat.div_mul_cancel dn).symm
    exact (congrArg (fun a => r / Nat.gcd r n * a) he).trans
      (Nat.div_mul_cancel (Nat.gcd_dvd_left r n))
  · rintro ⟨q,a⟩ hp
    simp only [mem_sigma, mem_filter, mem_Icc] at hp
    obtain ⟨⟨⟨hq,hqn⟩,hd⟩,⟨_,hc⟩⟩ := hp
    have ht := Nat.div_pos hqn hq
    have hg : Nat.gcd (a*(n/q)) n = n/q := by
      calc
        _ = Nat.gcd (a*(n/q)) (q*(n/q)) := by rw [Nat.mul_div_cancel' hd]
        _ = n/q := by rw [Nat.gcd_mul_right, hc.gcd_eq_one, one_mul]
    dsimp
    rw [hg, Nat.div_eq_of_eq_mul_left ht (Nat.mul_div_cancel' hd).symm,
      Nat.mul_div_cancel _ ht]
  · intro r hr
    have h := Nat.gcd_pos_of_pos_right r hn
    have h1 : ((n / Nat.gcd r n : ℕ):ℝ) * Nat.gcd r n = n := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right r n)
    have h2 : ((r / Nat.gcd r n : ℕ):ℝ) * Nat.gcd r n = r := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left r n)
    have ht : (0:ℝ) < Nat.gcd r n := by exact_mod_cast h
    congr 1
    dsimp
    exact (congrArg₂ (fun x y : ℝ => x/y) h2.symm h1.symm).trans
      (mul_div_mul_right _ _ ht.ne')

theorem weighted (M : ℕ) (b : ℕ → ℂ) (f : ℝ → ℂ) :
    (∑ n ∈ Icc 1 M, b n * ∑ r ∈ Icc 1 n, f ((r:ℝ)/n)) =
    ∑ q ∈ Icc 1 M, (∑ n ∈ Icc 1 M with q ∣ n, b n) * block f q := by
  calc
    _ = ∑ n ∈ Icc 1 M, ∑ q ∈ Icc 1 M, if q ∣ n then b n * block f q else 0 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hn,hM⟩ := mem_Icc.mp hn
      rw [reduce n hn f, mul_sum, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext q
      simp only [mem_filter,mem_Icc]
      exact ⟨fun h => ⟨⟨h.1.1,h.1.2.trans hM⟩,h.2⟩,
        fun h => ⟨⟨h.1.1,Nat.le_of_dvd hn h.2⟩,h.2⟩⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [sum_mul, sum_filter]
#print axioms weighted
end
end BlueMirrorPrimitive

