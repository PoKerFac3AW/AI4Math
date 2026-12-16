import TriangleHaarTarget
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def cutoffH (L : ℕ) : ℕ := if L = 0 then 0 else 2*2^L
def admissible (N L : ℕ) :=
  (1+Real.log N)^2*cutoffH L ≤ N ∧ (N:ℝ) ≤ 4*(1+Real.log N)^2*2^L ∧ L ≤ Nat.clog 2 N
def remainderH (N L : ℕ) := ∑ k ∈ range L, primeHBand N (cutoffH L) (2^k)

lemma choose_hscale (N : ℕ) (hn : 2 ≤ N) : ∃ L, admissible N L := by
  let u := 1+Real.log N
  have hu : 1 ≤ u := by unfold u; linarith [log_lower N hn]
  have q : (N:ℝ) ≤ (2:ℝ)^(Nat.clog 2 N) := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
  have a : (N:ℝ) < 2*u^2*2^(Nat.clog 2 N) := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ hu (n:=2)) (by positivity : (0:ℝ) ≤ 2^(Nat.clog 2 N))
    linarith [show (0:ℝ)<N by exact_mod_cast (show 0 < N by omega)]
  have ex : ∃ k : ℕ, (N:ℝ) < 2*u^2*2^k := ⟨_,a⟩
  let k := Nat.find ex
  have hi : k ≤ Nat.clog 2 N := Nat.find_min' ex a
  have hk : (N:ℝ) < 2*u^2*2^k := Nat.find_spec ex
  by_cases e : k = 0
  · refine ⟨0,?_,?_,Nat.zero_le _⟩
    · simp [cutoffH]
    · rw [e,pow_zero] at hk
      change (N:ℝ) ≤ 4*u^2*2^0
      linarith [sq_nonneg u]
  have b : ¬(N:ℝ) < 2*u^2*2^(k-1) := Nat.find_min ex (show k-1<k by omega)
  refine ⟨k-1,?_,?_,by omega⟩
  · unfold cutoffH
    split
    · simp
    · push_cast
      change u^2 * (2*2^(k-1)) ≤ (N:ℝ)
      linarith
  · rw [show k=k-1+1 by omega,pow_succ (2:ℝ) (k-1)] at hk
    change (N:ℝ) ≤ 4*u^2*2^(k-1)
    linarith

theorem haar_log_cost (N L : ℕ) (hn : 2 ≤ N) (h : admissible N L) (C D : ℝ)
    (hc : 0 ≤ C) (hd : 0 ≤ D) :
    12*N*Real.log N + 7*(32*C)*N^2/(2:ℝ)^L + (24*(32*C)+16*D)*(L+1:ℝ)*N*(1+Real.log N) ≤
      (24+21888*C+288*D)*N*(Real.log N)^2 := by
  have l := log_lower N hn
  have lp : 0 ≤ Real.log N := by linarith
  have a : (L:ℝ)+1 ≤ 6*Real.log N := (add_le_add_left (Nat.cast_le.mpr h.2.2) 1).trans (layers N hn)
  have b : 1+Real.log N ≤ 3*Real.log N := by linarith
  have d : (N:ℝ) ≤ 36*(Real.log N)^2*2^L := by
    apply h.2.1.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [pow_le_pow_left₀ (by positivity) b 2]
  have m : 7*(32*C)*N^2/(2:ℝ)^L ≤ 8064*C*N*(Real.log N)^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left d (show 0 ≤ C*N by positivity)]
  have y : 12*N*Real.log N ≤ 24*N*(Real.log N)^2 := by
    linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ (N:ℝ)*Real.log N by positivity)]
  apply (add_le_add (add_le_add y m)
    (show (24*(32*C)+16*D)*(L+1:ℝ)*N*(1+Real.log N) ≤
      (24*(32*C)+16*D)*(6*Real.log N)*N*(3*Real.log N) by gcongr)).trans
  exact le_of_eq (by ring)
end
end TriangleSharp
#print axioms TriangleSharp.haar_log_cost
#print axioms TriangleSharp.choose_hscale
