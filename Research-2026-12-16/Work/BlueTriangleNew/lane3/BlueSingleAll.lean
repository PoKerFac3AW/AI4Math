import BlueSingle
open Finset BlueCenteredPhysical ArithmeticFunction
namespace TriangleSharp.BlueSingle
noncomputable section
set_option maxHeartbeats 500000

def bill (X M k : ℕ) := ∑ i ∈ strip X M (2^k) (2^(k/2)), mass X M (2^k) i
def layer (N X k : ℕ) := (11*bill X N k + 8*bill X (N-2^k) k + 2*bill X (N-2*2^k) k) /
    (12*(2:ℝ)^k)

theorem RH_single_capped (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N X J : ℕ, 2 ≤ N → 2*2^J ≤ X → X ≤ N → J ≤ Nat.clog 2 N →
      ∑ k ∈ range J, layer N X k ≤ K*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨D,hd,en⟩ := BlueCount.core_energy C hc.le s
  refine ⟨72*(33*D+514),by positivity,?_⟩
  intro N X J hn cut hx hj
  have l : 0 ≤ Real.log N := by linarith [log_lower N hn]
  have per (k : ℕ) (q : k ∈ range J) : layer N X k ≤ 12*(33*D+514)*N*Real.log N := by
    have a : 2*2^k ≤ 2^J := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (mem_range.mp q)
    have ht : (2^(k/2):ℕ)^2 ≤ 2^k := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have u (M : ℕ) (hm : M ≤ N) :
        bill X M k ≤ 6*(33*D+514)*N*(2:ℝ)^k*Real.log N := by
      simpa only [bill,Nat.cast_pow,Nat.cast_ofNat] using
        strip_bound N M X (2^k) (2^(k/2)) hn hm (by omega) (by positivity) ht (by omega)
          D hd (en N hn)
    unfold layer
    rw [div_le_iff₀ (by positivity)]
    linarith only [u N le_rfl,u (N-2^k) (Nat.sub_le _ _),u (N-2*2^k) (Nat.sub_le _ _),
      show (0:ℝ) ≤ (33*D+514)*N*(2:ℝ)^k*Real.log N by positivity]
  apply le_trans (sum_le_sum per)
  rw [sum_const,card_range,nsmul_eq_mul]
  have r : (J:ℝ) ≤ 6*Real.log N :=
    (Nat.cast_le.mpr hj).trans (by linarith [layers N hn])
  apply (mul_le_mul_of_nonneg_right r (show (0:ℝ) ≤ 12*(33*D+514)*N*Real.log N by positivity)).trans_eq
  ring

end
end TriangleSharp.BlueSingle
#print axioms TriangleSharp.BlueSingle.RH_single_capped
