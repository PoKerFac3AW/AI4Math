import TrianglePowerCount
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

theorem prime_log (P n T : ℕ) (hn : 0 < n) (ht : n ≤ T) : |primeMass P n| ≤ Real.log T := by
  unfold primeMass
  have eq : (∑ p ∈ primesAbove P n, Real.log p) = ∑ p ∈ primesAbove P n, vonMangoldt p :=
    sum_congr rfl fun p hp => (vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
  rw [eq,abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  apply le_trans _ (Real.log_le_log (by exact_mod_cast hn : (0:ℝ) < n) (by exact_mod_cast ht))
  rw [← vonMangoldt_sum]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro p hp
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (mem_filter.mp (mem_filter.mp hp).1).1).1,hn.ne'⟩

theorem power_pair : ∃ K : ℝ, 0 ≤ K ∧ ∀ (N D P H : ℕ) (s : Finset ℕ) (w : ℕ → ℝ),
    0 < H → H^2 ≤ D → H^2 ≤ P → 0 < N → (∀ n ∈ s, H < n ∧ n+H < N) →
    (∀ i < H, |w i| ≤ 1) →
    |(∑ n ∈ s, tail D (N-n) * osc n H w (tail P)) -
      (∑ n ∈ s, primeMass D (N-n) * osc n H w (primeMass P))| ≤ K * N * Real.log N := by
  obtain ⟨C,hC,hc⟩ := higher_total
  obtain ⟨B,hB,hb⟩ := power_window
  refine ⟨B+2*C,by positivity,?_⟩
  intro N D P H s w hh hd hp hn hs hw
  have l := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  have h0 : (0:ℝ) < H := by exact_mod_cast hh
  have ha (n : ℕ) (h : n ∈ s) : |tail D (N-n)| ≤ Real.log N := by
    have := hs n h
    have hn' : 0 < N-n := by omega
    rw [abs_of_nonneg (show 0 ≤ tail D (N-n) from sum_nonneg fun _ _ => vonMangoldt_nonneg)]
    apply le_trans _ (Real.log_le_log (by exact_mod_cast hn' : (0:ℝ) < ↑(N-n)) (by exact_mod_cast Nat.sub_le N n : (↑(N-n):ℝ) ≤ N))
    rw [← vonMangoldt_sum]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    exact fun p hp => Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (mem_filter.mp hp).1).1,hn'.ne'⟩
  have h1 := hb N H P H s (fun n => tail D (N-n)) w (Real.log N) hh hp l (fun n h => ⟨(hs n h).1,(hs n h).2.le⟩) ha hw
  have pos (n : ℕ) : 0 ≤ higher D n := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have h2 : ∑ n ∈ s, higher D (N-n) ≤ C*N/H := by
    have inj : Set.InjOn (fun n => N-n) s := by
      intro a ha b hb he
      have := hs a ha; have := hs b hb; dsimp at he; omega
    rw [← sum_image (f := higher D) inj]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => pos n)) (hc N H D hh hd)
    intro m h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    have := hs n hn
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  apply (abs_sub_le _ (∑ n ∈ s, tail D (N-n) * osc n H w (primeMass P)) _).trans
  refine (add_le_add h1 (show _ ≤ C*N/H * (H*(2*Real.log N)) from ?_)).trans (le_of_eq (by field_simp))
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 (show 0 ≤ (H:ℝ)*(2*Real.log N) by positivity))
  rw [sum_mul]
  refine sum_le_sum fun n h => ?_
  have := hs n h
  rw [← sub_mul,tail_split,add_sub_cancel_left,abs_mul,abs_of_nonneg (pos _)]
  apply mul_le_mul_of_nonneg_left _ (pos _)
  unfold osc
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range H, 2 * Real.log N := by
      refine sum_le_sum fun i hi => ?_
      have := mem_range.mp hi
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right (hw i this) (abs_nonneg _)).trans
      rw [one_mul,two_mul]
      exact (abs_sub _ _).trans (add_le_add (prime_log P _ N (by omega) (by omega)) (prime_log P _ N (by omega) (by omega)))
    _ = _ := by simp
end
end TrianglePrimitive
#print axioms TrianglePrimitive.power_pair

