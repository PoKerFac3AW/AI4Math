import TriangleClip
import TrianglePolar
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def interior (R a : ℕ) := if R < a then raw a else 0

lemma avg_budget (N X L : ℕ) (hx : X ≤ N) (B : ℝ) (hB : 0 ≤ B)
    (e : ∀ t, energy raw X t ≤ B*(min t X : ℕ)) :
    (∑ R ∈ Ioc (X/2) X, budget N L (clip R)) ≤
      ((Ioc (X/2) X).card:ℝ) * (3*(L+1:ℝ)*B) := by
  unfold budget
  rw [sum_comm]
  let m : ℝ := (Ioc (X/2) X).card
  have hm : (X:ℝ) ≤ 2*m := by
    unfold m; rw [Nat.card_Ioc]; exact_mod_cast (show X ≤ 2*(X-X/2) by omega)
  calc
    _ ≤ ∑ _k ∈ range (L+1), (m+X)*B := by
      refine sum_le_sum fun k hk => ?_
      rw [← sum_div,div_le_iff₀ (by positivity)]
      simpa only [m,Nat.cast_pow,Nat.cast_ofNat] using average_clip N X (2^k) hx B hB (fun t _ => e t)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      have := mul_le_mul_of_nonneg_right hm (show 0 ≤ ((L:ℝ)+1)*B by positivity)
      unfold m at *
      linarith

theorem choose_cut (N X L : ℕ) (hx : X ≤ N) (hx0 : 0 < X) (B : ℝ) (hB : 0 ≤ B)
    (e : ∀ t, energy raw X t ≤ B*(min t X : ℕ)) :
    ∃ R ∈ Ioc (X/2) X, budget N L (clip R) ≤ 3*(L+1:ℝ)*B := by
  by_contra! bad
  have a := avg_budget N X L hx B hB e
  have d := sum_lt_sum_of_nonempty (show (Ioc (X/2) X).Nonempty from ⟨X,mem_Ioc.mpr (by omega)⟩) bad
  rw [sum_const,nsmul_eq_mul] at d
  exact (not_lt.mpr a) d

theorem interior_transfer (N X L : ℕ) (hx : X ≤ N) (hx0 : 0 < X) (hn : N ≤ 2^L)
    (u C : ℝ) (hu : 1 ≤ u) (hc : 0 ≤ C) (scale : u^2*X ≤ N)
    (small : ∀ t, energy raw X t ≤ C*X*u^2*(min t X : ℕ))
    (full : ∀ t, energy raw N t ≤ C*N*u^2*(min t N : ℕ)) :
    ∃ R ∈ Ioc (X/2) X, |tri N raw raw - tri N (interior R) (interior R)| ≤
      7*(L+1:ℝ)*C*N*u := by
  obtain ⟨R,hr,b⟩ := choose_cut N X L hx hx0 (C*X*u^2) (by positivity) small
  refine ⟨R,hr,?_⟩
  have a : budget N L raw ≤ (L+1:ℝ)*(C*N*u^2) := by
    unfold budget
    calc
      _ ≤ ∑ _k ∈ range (L+1), C*N*u^2 := by
        refine sum_le_sum fun k hk => ?_
        rw [div_le_iff₀ (by positivity)]
        apply (full _).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast min_le_left _ _
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring
  have eq : interior R = mix raw (clip R) (-1) := by
    funext i; unfold interior mix clip; split_ifs <;> first | ring1 | omega
  rw [eq]
  apply le_of_mul_le_mul_left _ (show 0 < u by linarith)
  apply (cut_cost N L raw (clip R) u hu hn).trans
  apply (add_le_add a (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*u^2))).trans
  have := mul_le_mul_of_nonneg_right scale (show 0 ≤ 6*((L:ℝ)+1)*C*u^2 by positivity)
  linarith

end
end TriangleSharp
#print axioms TriangleSharp.interior_transfer
