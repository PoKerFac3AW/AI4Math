import BlueSingleShift
open Finset BlueCenteredPhysical ArithmeticFunction
namespace TriangleSharp.BlueSingle
noncomputable section
set_option maxHeartbeats 520000

def longBill (N X M k : ℕ) := ∑ i ∈ strip X M (2^k) (depth N (2^k)), mass X M (2^k) i
def longLayer (N X k : ℕ) := (11*longBill N X N k + 8*longBill N X (N-2^k) k + 2*longBill N X (N-2*2^k) k) /
    (12*(2:ℝ)^k)

theorem RH_single_deep (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ N X J : ℕ, 2 ≤ N → 2*2^J ≤ X → X ≤ N → J ≤ Nat.clog 2 N →
      ∑ k ∈ range J, longLayer N X k ≤ K*N*(Real.log N)^2 := by
  obtain ⟨C,hc,s⟩ := RH_selbergInput rh
  obtain ⟨D,hd,en⟩ := BlueCount.core_energy C hc.le s
  refine ⟨72*(69*D+514),by positivity,?_⟩
  intro N X J hn cut hx hj
  have l : 0 ≤ Real.log N := by linarith [log_lower N hn]
  have per (k : ℕ) (q : k ∈ range J) : longLayer N X k ≤ 12*(69*D+514)*N*Real.log N := by
    have a : 2*2^k ≤ 2^J := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (mem_range.mp q)
    obtain ⟨v,w,z,_⟩ := depth_spec N (2^k) hn (by positivity)
    have u (M : ℕ) (hm : M ≤ N) :
        longBill N X M k ≤ 6*(69*D+514)*N*(2:ℝ)^k*Real.log N := by
      simpa only [longBill,Nat.cast_pow,Nat.cast_ofNat] using
        long_strip_bound N M X (2^k) (depth N (2^k)) hn hm (by omega) v w z (by omega)
          D hd (en N hn)
    unfold longLayer
    rw [div_le_iff₀ (by positivity)]
    linarith only [u N le_rfl,u (N-2^k) (Nat.sub_le _ _),u (N-2*2^k) (Nat.sub_le _ _),
      show (0:ℝ) ≤ (69*D+514)*N*(2:ℝ)^k*Real.log N by positivity]
  apply le_trans (sum_le_sum per)
  rw [sum_const,card_range,nsmul_eq_mul]
  have r : (J:ℝ) ≤ 6*Real.log N :=
    (Nat.cast_le.mpr hj).trans (by linarith [layers N hn])
  apply (mul_le_mul_of_nonneg_right r (show (0:ℝ) ≤ 12*(69*D+514)*N*Real.log N by positivity)).trans_eq
  ring

end
end TriangleSharp.BlueSingle
#print axioms TriangleSharp.BlueSingle.RH_single_deep
#print axioms TriangleSharp.BlueSingle.depth_spec
