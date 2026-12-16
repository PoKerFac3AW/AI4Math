import TrianglePowerTail
open Finset ArithmeticFunction TriangleTail
namespace TrianglePrimitive
noncomputable section

theorem power_window : ∃ K : ℝ, 0 ≤ K ∧ ∀ (T R P H : ℕ) (s : Finset ℕ) (A w : ℕ → ℝ) (L : ℝ),
    0 < R → R^2 ≤ P → 0 ≤ L → (∀ n ∈ s, H < n ∧ n+H ≤ T) →
    (∀ n ∈ s, |A n| ≤ L) → (∀ i < H, |w i| ≤ 1) →
    |(∑ n ∈ s, A n * osc n H w (tail P)) - (∑ n ∈ s, A n * osc n H w (primeMass P))| ≤
      K * T * L * H / R := by
  obtain ⟨C,hC,hc⟩ := higher_total
  refine ⟨2*C,by positivity,?_⟩
  intro T R P H s A w L hr hp hl hs ha hw
  have pos (n : ℕ) : 0 ≤ higher P n := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have aux (g : ℕ → ℕ) (inj : Set.InjOn g s) (sub : ∀ n ∈ s, 0 < g n ∧ g n ≤ T) :
      ∑ n ∈ s, higher P (g n) ≤ C*T/R := by
    rw [← sum_image (f := higher P) inj]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => pos n)) (hc T R P hr hp)
    intro m h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    exact mem_Ioc.mpr (sub n hn)
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ s, ∑ i ∈ range H, L * (higher P (n+i+1) + higher P (n-(i+1))) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun n hn => ?_
      unfold osc
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i hi => ?_
      rw [tail_split,tail_split,show ∀ a b c d e f : ℝ, a*(b*((c+d)-(e+f)))-a*(b*(c-e)) = a*b*(d-f) from by intros; ring,abs_mul,abs_mul]
      refine mul_le_mul (by simpa using mul_le_mul (ha n hn) (hw i (mem_range.mp hi)) (abs_nonneg _) hl) ?_ (abs_nonneg _) hl
      simpa only [abs_of_nonneg (pos _)] using abs_sub (higher P (n+i+1)) (higher P (n-(i+1)))
    _ ≤ ∑ _i ∈ range H, L * (C*T/R + C*T/R) := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      have := mem_range.mp hi
      rw [← mul_sum,sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ hl
      apply add_le_add
      · exact aux (fun n => n+i+1) (by intro a _ b _ h; dsimp at h; omega) (by intro n hn; have := hs n hn; omega)
      · exact aux (fun n => n-(i+1)) (by intro a ha b hb h; have := hs a ha; have := hs b hb; dsimp at h; omega) (by intro n hn; have := hs n hn; omega)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
end
end TrianglePrimitive
#print axioms TrianglePrimitive.power_window


