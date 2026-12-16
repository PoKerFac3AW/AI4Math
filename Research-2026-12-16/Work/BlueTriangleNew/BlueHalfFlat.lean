import BlueHalfShift
open Finset PowerSeries
open BlueCenteredPhysical (z0 smooth)
namespace BlueDiscreteHalf
noncomputable section
set_option maxHeartbeats 1100000
lemma compare (n M d : ℕ) (hm : 0 < M) (hd : d ≤ M) :
    tri n z0 - tri (n-d) z0 ≤
      2*(tri n z0 - smooth z0 n (2*M) / (((2*M:ℕ):ℝ))) + 64*(n:ℝ)*M := by
  have h (i : ℕ) (hi : i ∈ range M) : tri (n-i) z0 + tri (n-(M+i)) z0 ≤
      tri n z0 + tri (n-d) z0 + 64*(n:ℝ)*M := by
    have h1 := left n 0 i (Nat.zero_le i)
    rw [Nat.sub_zero] at h1
    have h2 := left n d (M+i) (by omega)
    rw [Nat.cast_add] at h2
    have hu : (i:ℝ) ≤ M := Nat.cast_le.mpr (mem_range.mp hi).le
    linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n:ℝ)),show 0 ≤ (n:ℝ)*M by positivity]
  have ha := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,
    ←sum_range_add (fun i => tri (n-i) z0),←two_mul,integral_box,smooth_box] at ha
  have ht := (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<M)).mp
    (show (M:ℝ)*(2*(smooth z0 n (2*M) / (((2*M:ℕ):ℝ)))) ≤
      (M:ℝ)*(tri n z0+tri (n-d) z0+64*(n:ℝ)*M) by
        rw [← mul_assoc, show (M:ℝ)*2 = ((2*M:ℕ):ℝ) by push_cast; ring]
        exact ha)
  linarith

theorem flat (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ k n a : ℕ, n ≤ 2^k → a+1 ≤ k → (2:ℝ)^(a+1) ≤ ((k:ℝ)+1)^2 →
    ∀ d : ℕ, d ≤ 2^a → |tri n z0 - tri (n-d) z0| ≤ A*(2:ℝ)^k*((k:ℝ)+1)^2 := by
  obtain ⟨C,hc,hc'⟩ := short_smooth rh
  refine ⟨2*C+64,by positivity,?_⟩
  intro k n a hn ha hb d hd
  have hh := (abs_le.mp (hc' k n (a+1) hn ha hb)).2
  have hv := compare n (2^a) d (by positivity) hd
  rw [←pow_succ' (2:ℕ),Nat.cast_pow,Nat.cast_ofNat] at hv
  have hf : (n:ℝ)*(↑(2^a:ℕ):ℝ) ≤ (2:ℝ)^k*((k:ℝ)+1)^2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul (by exact_mod_cast hn)
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ a)).trans hb)
      (by positivity) (by positivity)
  have hg := left n 0 d (Nat.zero_le d)
  rw [Nat.sub_zero] at hg
  have hu := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity : 0 ≤ (n:ℝ))).trans hf
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ C*(2:ℝ)^k*((k:ℝ)+1)^2 by positivity,
    show 0 ≤ (2:ℝ)^k*((k:ℝ)+1)^2 by positivity]
end
end BlueDiscreteHalf
#print axioms BlueDiscreteHalf.flat
