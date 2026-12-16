import Mathlib
open Finset
namespace BlueHaarAtom

-- The normalized Dirichlet polynomial is multiplied by a difference of boxes.
theorem box_symbol (x : ℝ) :
    ((1 - Real.cos x)^2 + Real.sin x ^ 2)^2 = 16 * Real.sin (x/2)^4 := by
  have h := Real.cos_two_mul_eq_one_sub (x/2)
  rw [show 2*(x/2)=x by ring] at h
  have f : (1 - Real.cos x)^2 + Real.sin x ^ 2 = 4*Real.sin (x/2)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [f]
  ring

theorem bridge (a b c z : ℝ) :
    (c - 2*b + a)^2 ≤ 4*((z-a)^2 + 2*(z-b)^2 + (z-c)^2) := by
  nlinarith [sq_nonneg (a-c), sq_nonneg (a+2*b+c-4*z)]

theorem inject_shift (T j : ℕ) :
    Function.Injective (fun n : ℕ => n + j*(n/T)) := by
  have h : StrictMono (fun n : ℕ => n + j*(n/T)) := by
    intro a b hab
    exact Nat.add_lt_add_of_lt_of_le hab (Nat.mul_le_mul_left j (Nat.div_le_div_right hab.le))
  exact h.injective

theorem widths (H n T r j : ℕ) (hj : j ≤ 2)
    (hn : n/T < 2*H) (hr : 5*H ≤ r) (hs : r < 6*H) :
    H ≤ r - j*(n/T) ∧ r - j*(n/T) < 6*H ∧
    (n + j*(n/T)) + (r - j*(n/T)) = n+r := by
  have h := Nat.mul_le_mul_right (n/T) hj
  omega

def haar (f : ℕ → ℝ) (T n : ℕ) :=
  f (n + 2*(n/T)) - 2*f (n + n/T) + f n

theorem row {S R : Finset ℕ} (f : ℕ → ℝ) (T : ℕ) (B : ℝ)
    (h : ∀ j : ℕ, j ≤ 2 →
      (∑ n ∈ S, ∑ r ∈ R, (f (n+r) - f (n + j*(n/T)))^2) ≤ B) :
    (R.card : ℝ) * ∑ n ∈ S, haar f T n ^ 2 ≤ 16*B := by
  have hb := h 0 (by decide)
  have hc := h 1 (by decide)
  have hd := h 2 (by decide)
  simp only [zero_mul, add_zero] at hb
  simp only [one_mul] at hc
  have hu :
      (∑ n ∈ S, ∑ _r ∈ R, haar f T n ^ 2) ≤
      ∑ n ∈ S, ∑ r ∈ R, 4*((f (n+r)-f n)^2 +
         2*(f (n+r)-f (n+n/T))^2 + (f (n+r)-f (n+2*(n/T)))^2) := by
    exact sum_le_sum fun n _ => sum_le_sum fun r _ => bridge _ _ _ _
  simp only [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at hu
  linarith

#print axioms box_symbol
#print axioms bridge
#print axioms inject_shift
#print axioms widths
#print axioms row
end BlueHaarAtom

namespace BlueHaarAtom
open Finset
noncomputable section

theorem embed {s d : Finset ℕ} (f : ℕ → ℕ) (g : ℕ → ℝ)
    (hi : Set.InjOn f ↑s) (hm : ∀ x ∈ s, f x ∈ d) (hg : ∀ y, 0 ≤ g y) :
    (∑ x ∈ s, g (f x)) ≤ ∑ y ∈ d, g y := by
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hm x hx
  · exact fun y _ _ => hg y

def budget (f : ℕ → ℝ) (X H : ℕ) :=
  ∑ m ∈ Ico X (3*X), ∑ w ∈ Ico H (6*H), (f (m+w)-f m)^2

theorem fixed_width (f : ℕ → ℝ) (H T : ℕ) (ht : 4 ≤ T) :
    (H : ℝ) * (∑ n ∈ Ico (H*T) (2*(H*T)), haar f T n ^ 2) ≤
      16 * budget f (H*T) H := by
  let X := H*T
  have hn (n : ℕ) (h : n ∈ Ico X (2*X)) : n/T < 2*H := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < T)).mpr
    rw [mul_assoc]
    exact (mem_Ico.mp h).2
  have he : (Ico (5*H) (6*H)).card = H := by rw [Nat.card_Ico]; omega
  have eh : ((Ico (5*H) (6*H)).card : ℝ) = H := by rw [he]
  rw [← eh]
  apply row
  intro j hj
  let g := fun m : ℕ => ∑ w ∈ Ico H (6*H), (f (m+w)-f m)^2
  refine le_trans ?_ (embed (s := Ico X (2*X)) (d := Ico X (3*X))
    (fun n => n+j*(n/T)) g (inject_shift T j).injOn ?_ ?_)
  · refine sum_le_sum fun n h => ?_
    let m := n+j*(n/T)
    let a := fun w => (f (m+w)-f m)^2
    have hh (r : ℕ) (hr : r ∈ Ico (5*H) (6*H)) :=
      widths H n T r j hj (hn n h) (mem_Ico.mp hr).1 (mem_Ico.mp hr).2
    apply le_trans _ (embed (s := Ico (5*H) (6*H)) (d := Ico H (6*H))
      (fun r => r-j*(n/T)) a ?_ ?_ (fun _ => sq_nonneg _))
    · refine sum_le_sum fun r hr => ?_
      simp only [a,m,(hh r hr).2.2, le_refl]
    · intro r hr s hs hrs
      have h1 := (hh r hr).2.2
      have h2 := (hh s hs).2.2
      dsimp at hrs
      omega
    · exact fun r hr => mem_Ico.mpr ⟨(hh r hr).1,(hh r hr).2.1⟩
  · intro n h
    have h1 := hn n h
    have h2 := Nat.mul_le_mul_right (n/T) hj
    have h3 : 4*H ≤ X := by unfold X; rw [mul_comm H T]; exact Nat.mul_le_mul_right H ht
    have h4 := mem_Ico.mp h
    apply mem_Ico.mpr

    omega
  · exact fun _ => sum_nonneg fun _ _ => sq_nonneg _

#print axioms fixed_width
end
end BlueHaarAtom
