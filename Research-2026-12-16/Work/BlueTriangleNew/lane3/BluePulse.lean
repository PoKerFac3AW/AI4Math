import BlueUnionTarget
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

lemma pulse_energy (N h p : ℕ) (f : ℕ → ℝ) (hp : h ≤ p)
    (hs : ∀ n, ¬p ∣ n → f n = 0) :
    energy f N h ≤ h * ∑ n ∈ Icc 1 N, f n^2 := by
  have row (i : ℕ) : win f N h i ^ 2 =
      ∑ n ∈ Icc 1 N, if n ≤ i ∧ i < n+h then f n^2 else 0 := by
    unfold win
    rw [← sum_filter,← sum_filter]
    let s := (Icc 1 N).filter (fun n => n ≤ i ∧ i < n+h)
    have gap (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) (pa : p ∣ a) (pb : p ∣ b) : b ≤ a := by
      by_contra! h
      have q := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub pb pa)
      have u := (mem_filter.mp ha).2
      have v := (mem_filter.mp hb).2
      omega
    by_cases e : ∃ a ∈ s, p ∣ a
    · obtain ⟨a,ha,pa⟩ := e
      have z (b : ℕ) (hb : b ∈ s) (hne : b ≠ a) : f b = 0 :=
        hs b fun pb => hne (le_antisymm (gap _ _ ha hb pa pb) (gap _ _ hb ha pb pa))
      rw [sum_eq_single_of_mem a ha z,
        sum_eq_single_of_mem a ha (fun b hb hne => by rw [z b hb hne]; norm_num)]
    · have z (b : ℕ) (hb : b ∈ s) : f b = 0 := hs b fun pb => e ⟨b,hb,pb⟩
      rw [sum_eq_zero z,sum_eq_zero (fun b hb => by rw [z b hb]; norm_num)]
      norm_num
  unfold energy
  simp_rw [row]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have q := card_le_card (show (range (N+1)).filter (fun i => n ≤ i ∧ i < n+h) ⊆ Ico n (n+h)
    from fun i hi => mem_Ico.mpr (mem_filter.mp hi).2)
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at q
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) (sq_nonneg _)

theorem pulse_power (N X h p : ℕ) (f : ℕ → ℝ) (hp : 2*h ≤ p) (_hx : 2*h ≤ X)
    (hs : ∀ n, ¬p ∣ n → f n = 0) :
    power2 (fun i => if X < i then haar f h i else 0) N ≤ 4*h*∑ n ∈ Icc 1 N, f n^2 := by
  rw [mul_assoc]
  apply le_trans _ ((power_haar f N h).trans
    (mul_le_mul_of_nonneg_left (pulse_energy N h p f (by omega) hs) (by norm_num)))
  refine sum_le_sum fun i _ => ?_
  by_cases e : X < i <;> simp [e,sq_nonneg]
end
end TriangleSharp
#print axioms TriangleSharp.pulse_energy
#print axioms TriangleSharp.pulse_power
