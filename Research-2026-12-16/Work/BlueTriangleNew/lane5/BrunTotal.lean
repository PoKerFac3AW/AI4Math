import BrunAll
open Finset BlueCenteredPhysical
namespace TriangleSharp.BlueTurn
noncomputable section
set_option maxHeartbeats 900000
def ValidMask (B N h : ℕ) (I : Finset ℕ) : Prop :=
  I ⊆ range (N+2*h+1) ∧ (I = ∅ ∨ (B ≤ h ∧ (I.card:ℝ)*h*Real.log N ≤ N*(Real.log h)^2))

theorem Brun_all :
    ∃ B : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N → ∀ I : ℕ → Finset ℕ,
      (∀ k ∈ range (Nat.clog 2 N), ValidMask B N (2^k) (I k)) →
      (∑ k ∈ range (Nat.clog 2 N), (∑ i ∈ I k, |det (N+2*2^k) (2^k) i|) /
        (4*(↑(2^k:ℕ):ℝ))) ≤ K*N*(Real.log N)^2 := by
  obtain ⟨B,hB,br⟩ := KcDev.IntervalSieve.brun_titchmarsh_1d
  obtain ⟨C,hC,p⟩ := loss_mass
  refine ⟨B,6*(401^2+6*C^2),by positivity,?_⟩
  intro N hn I hi
  have l := log_lower N hn
  have lp : 0 < Real.log N := by linarith
  let A := ∑ a ∈ Ioc 0 (3*N), loss 0 a
  have ap : 0 ≤ A := sum_nonneg fun a _ => loss_pos _ _
  have m : A ≤ C * Real.sqrt (3*N) := by simpa [A] using p (3*N) 0
  have sqA : A^2 ≤ 6*C^2*N*Real.log N := by
    have t := pow_le_pow_left₀ ap m 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at t
    nlinarith [mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ C^2*N)]
  calc
    _ ≤ ∑ _k ∈ range (Nat.clog 2 N), (401^2+6*C^2)*N*Real.log N := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨sub,c|⟨bh,cm⟩⟩ := hi k hk
      · rw [c,sum_empty,zero_div];positivity
      have hs : 2^k ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show k ≤ Nat.clog 2 N - 1 by have := mem_range.mp hk;omega)).trans
        (Nat.pow_pred_clog_lt_self 2 (show 1 < N by omega)).le
      have hh := hB.trans bh
      have lh := Real.log_pos (by exact_mod_cast (show 1 < (2:ℕ)^k by omega) :
        (1:ℝ) < ↑(2^k:ℕ))
      rw [div_le_iff₀ (by positivity)]
      apply (sparse_det _ _ hn hh hs (fun a => br a _ bh) _ sub).trans
      have r : ((I k).card:ℝ)*(401*(↑(2^k:ℕ):ℝ)*Real.log N / Real.log (↑(2^k:ℕ):ℝ))^2 ≤
          401^2*N*Real.log N*(↑(2^k:ℕ):ℝ) := by
        rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right cm (show (0:ℝ) ≤ 401^2*(↑(2^k:ℕ):ℝ)*Real.log N by positivity)]
      unfold A at sqA
      linarith only [r,mul_le_mul_of_nonneg_right sqA (Nat.cast_nonneg (α:=ℝ) (2^k))]
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have z : (Nat.clog 2 N:ℝ) ≤ 6*Real.log N := by linarith [layers N hn]
      exact (mul_le_mul_of_nonneg_right z (by positivity)).trans (le_of_eq (by ring))
end
end TriangleSharp.BlueTurn
#print axioms TriangleSharp.BlueTurn.Brun_all
