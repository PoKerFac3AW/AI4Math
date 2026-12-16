import TriangleInterior
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

lemma mass_energy (N h : ℕ) (g : ℕ → ℝ) (hg : ∀ a, 0 ≤ g a) :
    energy g N h ≤ h * (∑ a ∈ Icc 1 N, g a)^2 := by
  let S := ∑ a ∈ Icc 1 N, g a
  have hs : 0 ≤ S := sum_nonneg fun a _ => hg a
  have hw (i : ℕ) : 0 ≤ win g N h i ∧ win g N h i ≤ S := by
    unfold win
    rw [← sum_filter]
    exact ⟨sum_nonneg fun a _ => hg a,sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => hg a)⟩
  have a : ∑ i ∈ range (N+1), win g N h i ≤ h*S := by
    unfold win S
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hg j)
    have q := card_le_card (show (range (N+1)).filter (fun i => j ≤ i ∧ i < j+h) ⊆ Ico j (j+h)
      from fun i hi => mem_Ico.mpr (mem_filter.mp hi).2)
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at q
    exact_mod_cast q
  calc
    _ ≤ ∑ i ∈ range (N+1), win g N h i * S := by
      refine sum_le_sum fun i hi => ?_
      rw [sq]; exact mul_le_mul_of_nonneg_left (hw i).2 (hw i).1
    _ ≤ h*S*S := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right a hs
    _ = _ := by unfold S; ring

lemma mass_budget (N L : ℕ) (g : ℕ → ℝ) (hg : ∀ a, 0 ≤ g a) :
    budget N L g ≤ (L+1:ℝ)*(∑ a ∈ Icc 1 N, g a)^2 := by
  unfold budget
  calc
    _ ≤ ∑ _k ∈ range (L+1), (∑ a ∈ Icc 1 N, g a)^2 := by
      refine sum_le_sum fun k hk => ?_
      rw [div_le_iff₀ (by positivity),mul_comm]
      simpa using mass_energy N (2^k) g hg
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

lemma budget_add (N L : ℕ) (f g : ℕ → ℝ) :
    budget N L (fun a => f a + g a) ≤ 2*budget N L f + 2*budget N L g := by
  have h : 0 ≤ budget N L (mix f g (-1)) := by
    unfold budget energy
    exact sum_nonneg fun i _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have p := parallelogram N L f g 1
  rw [one_pow,mul_one] at p
  have e : (fun a => f a + g a) = mix f g 1 := by funext; simp [mix]
  rw [e]; linarith

def tailLoss (R a : ℕ) := if R < a then loss 0 a else 0
def primeInterior (R a : ℕ) := if R < a then core 0 a else 0

theorem tail_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ N L R : ℕ,
    budget N L (tailLoss R) ≤ (L+1:ℝ)*D*N := by
  obtain ⟨C,hc,h⟩ := loss_mass
  refine ⟨C^2,sq_nonneg _,?_⟩
  intro N L R
  have a : (∑ a ∈ Icc 1 N, tailLoss R a) ≤ C*Real.sqrt N := by
    rw [show Icc 1 N = Ioc 0 N by ext; simp; omega]
    apply le_trans _ (show (∑ a ∈ Ioc 0 N, loss 0 a) ≤ C*Real.sqrt N by simpa using h N 0)
    exact sum_le_sum fun i _ => by unfold tailLoss; split; exact le_rfl; exact loss_pos _ _
  have b : ∀ a, 0 ≤ tailLoss R a := fun a => by unfold tailLoss; split; exact loss_pos _ _; exact le_rfl
  apply (mass_budget N L _ b).trans
  rw [mul_assoc,← Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun i _ => b i) a 2) (by positivity)
end
end TriangleSharp
#print axioms TriangleSharp.tail_bound
