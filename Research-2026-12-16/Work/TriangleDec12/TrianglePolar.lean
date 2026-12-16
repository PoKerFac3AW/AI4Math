import TriangleOddTarget
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def budget (N L : ℕ) (f : ℕ → ℝ) := ∑ k ∈ range (L+1), energy f N (2^k) / (2^k:ℝ)
def mix (f g : ℕ → ℝ) (u : ℝ) (a : ℕ) := f a + u*g a

lemma mix_tri (N : ℕ) (f g : ℕ → ℝ) (u : ℝ) :
    tri N (mix f g u) (mix f g u) = tri N f f + 2*u*tri N f g + u^2*tri N g g := by
  rw [show 2*u*tri N f g = u*tri N f g + u*tri N g f by rw [tri_comm N g f]; ring]
  simp only [tri,mix,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  ring

lemma mix_win (N h i : ℕ) (f g : ℕ → ℝ) (u : ℝ) :
    win (mix f g u) N h i = win f N h i + u*win g N h i := by
  simp only [win,mix,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  split <;> ring

lemma parallelogram (N L : ℕ) (f g : ℕ → ℝ) (u : ℝ) :
    budget N L (mix f g u) + budget N L (mix f g (-u)) =
      2*budget N L f + 2*u^2*budget N L g := by
  unfold budget
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← add_div,← mul_div_assoc,← mul_div_assoc,← add_div]
  congr 1
  simp only [energy,mix_win,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  ring

theorem cut_cost (N L : ℕ) (f g : ℕ → ℝ) (u : ℝ) (hu : 1 ≤ u) (hn : N ≤ 2^L) :
    u*|tri N f f - tri N (mix f g (-1)) (mix f g (-1))| ≤ budget N L f + 2*u^2*budget N L g := by
  have b (v : ℕ → ℝ) : |tri N v v| ≤ budget N L v := bound v N L hn
  have hp : 0 ≤ u := by linarith
  have c : 4*u*|tri N f g| ≤ 2*budget N L f + 2*u^2*budget N L g := by
    rw [← parallelogram,← abs_of_nonneg (show 0 ≤ 4*u by positivity),← abs_mul,
        show 4*u*tri N f g = tri N (mix f g u) (mix f g u) - tri N (mix f g (-u)) (mix f g (-u)) by
          rw [mix_tri,mix_tri]; ring]
    exact (abs_sub _ _).trans (add_le_add (b _) (b _))
  have d : u*|tri N g g| ≤ u^2*budget N L g :=
    mul_le_mul (by nlinarith) (b g) (abs_nonneg _) (sq_nonneg _)
  rw [mix_tri,show tri N f f - (tri N f f + 2 * (-1) * tri N f g + (-1)^2 * tri N g g) =
    2 * tri N f g - tri N g g by ring]
  have a := mul_le_mul_of_nonneg_left (abs_sub (2*tri N f g) (tri N g g)) hp
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  linarith

end
end TriangleSharp
#print axioms TriangleSharp.cut_cost
