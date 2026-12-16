import Mathlib
open Finset PowerSeries
namespace BlueDiscreteHalf
noncomputable section
set_option maxHeartbeats 900000

def b (n : ℕ) := (n.centralBinom:ℝ)/4^n
def tri (N : ℕ) (f : ℕ → ℝ) :=
  ∑ a ∈ Icc 1 N, ∑ k ∈ Icc 1 (N-a), f a * f k

lemma step (n : ℕ) : ((n:ℝ)+1)*b (n+1) = ((n:ℝ)+1/2)*b n := by
  have h : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) = 2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold b
  rw [pow_succ]
  field_simp
  linarith

lemma twice (n : ℕ) :
    2 * (∑ k ∈ range (n+1), (k:ℝ)*b k*b (n-k)) =
    (n:ℝ) * ∑ k ∈ range (n+1), b k * b (n-k) := by
  have h : (∑ k ∈ range (n+1), (k:ℝ)*b k*b (n-k)) =
      ∑ k ∈ range (n+1), ((n:ℝ)-k)*b k*b (n-k) := by
    apply sum_bij' (fun k _ => n-k) (fun k _ => n-k)
    · intro k hk; simp
    · intro k hk; simp
    · intro k hk; simp at hk; omega
    · intro k hk; simp at hk; omega
    · intro k hk
      have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [Nat.sub_sub_self hk',Nat.cast_sub hk']
      ring
  rw [two_mul]
  conv_lhs => rhs; rw [h]
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro k hk
  ring

theorem square (n : ℕ) : ∑ k ∈ range (n+1), b k*b (n-k) = 1 := by
  induction n with
  | zero => norm_num [b,Nat.centralBinom]
  | succ n ih =>
    have h := twice (n+1)
    rw [sum_range_succ',Nat.cast_add,Nat.cast_one] at h
    have he : (∑ k ∈ range (n+1), ((k+1:ℕ):ℝ)*b (k+1)*b (n+1-(k+1))) =
       ∑ k ∈ range (n+1), (k:ℝ)*b k*b (n-k) + (1/2:ℝ)*1 := by
      conv_rhs => rhs; rhs; rw [← ih]
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      rw [Nat.cast_add,Nat.cast_one,step,Nat.add_sub_add_right]
      ring
    rw [he,Nat.cast_zero,zero_mul,zero_mul,add_zero] at h
    have hh := twice n
    rw [ih] at hh
    apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
    linarith


def seq (f : ℕ → ℝ) (a : ℕ) := if a=0 then 0 else f a
def half (f : ℕ → ℝ) (n : ℕ) := ∑ a ∈ Icc 1 n, f a * b (n-a)
lemma ant (n : ℕ) (P Q : PowerSeries ℝ) :
    coeff n (P*Q) = ∑ k ∈ range (n+1), coeff k P * coeff (n-k) Q := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i P * coeff j Q) n

lemma conv (n : ℕ) (f : ℕ → ℝ) (Q : PowerSeries ℝ) :
    coeff n (PowerSeries.mk (seq f)*Q) = ∑ a ∈ Icc 1 n, f a * coeff (n-a) Q := by
  rw [ant,show Icc 1 n = (range (n+1)).erase 0 by ext k; simp;omega]
  have h : (∑ a ∈ range (n+1), coeff a (PowerSeries.mk (seq f)) * coeff (n-a) Q) =
      ∑ a ∈ (range (n+1)).erase 0, coeff a (PowerSeries.mk (seq f)) * coeff (n-a) Q := by
    symm
    simpa [seq] using sum_erase_add (range (n+1))
      (fun k => coeff k (PowerSeries.mk (seq f))*coeff (n-k) Q) (by simp : 0 ∈ range (n+1))
  rw [h]
  apply sum_congr rfl
  intro k hk
  simp [seq,(mem_erase.mp hk).1]

lemma coeff_half (f : ℕ → ℝ) (n : ℕ) :
    coeff n (PowerSeries.mk (seq f)*PowerSeries.mk b) = half f n := by
  simp only [conv,coeff_mk,half]

theorem reflect (N : ℕ) (f : ℕ → ℝ) :
    tri N f = ∑ i ∈ range (N+1), half f i * half f (N-i) := by
  let F := PowerSeries.mk (seq f)
  let G := PowerSeries.mk b
  have hg (n : ℕ) : coeff n (G*G) = 1 := by
    simp only [ant,G,coeff_mk]
    exact square n
  have hh (n : ℕ) : half f n = coeff n (F*G) := (coeff_half _ _).symm
  simp_rw [hh]
  rw [← ant N (F*G) (F*G),show F*G*(F*G)=F*(F*(G*G)) by ring]
  unfold F tri
  rw [conv]
  apply sum_congr rfl
  intro k hk
  rw [conv,mul_sum]
  simp only [hg,mul_one]

theorem imbalance (N : ℕ) (f : ℕ → ℝ) :
    tri N f = (∑ i ∈ range (N+1), ((half f i+half f (N-i))/2)^2) -
      (∑ i ∈ range (N+1), ((half f i-half f (N-i))/2)^2) := by
  rw [reflect, ← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

end
end BlueDiscreteHalf
#print axioms BlueDiscreteHalf.reflect
#print axioms BlueDiscreteHalf.imbalance
