import BlueSmallOnly
open Finset BlueShortBudget BluePrefixRecovery BlueMaximalBridge
namespace BlueUniformShort
noncomputable section
set_option maxHeartbeats 800000

lemma uniform_F (A : ℝ) (ha : 1 ≤ A)
    (hs : ∀ j : ℕ, short j ≤ A*((j:ℝ)+1)^2) (j : ℕ) :
    F j ≤ 80*A*((j:ℝ)+1)^2 := by
  induction j with
  | zero => rw [init]; norm_num; linarith
  | succ j ih =>
    have h : ((j:ℝ)+1)^2 ≤ (((j+1:ℕ):ℝ)+1)^2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hh := ih.trans (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 80*A))
    linarith [BlueShortBudget.step j, hs (j+1)]

lemma plus_one (A x : ℝ) (ha : 1 ≤ A) (hx : 0 ≤ x) :
    641*A*x+x ≤ 642*A*x := by nlinarith

lemma uniform_fee (A : ℝ) (ha : 1 ≤ A)
    (hs : ∀ j : ℕ, short j ≤ A*((j:ℝ)+1)^2) (j : ℕ) :
    fee allCost j ≤ 1284*A := by
  have hv (i : ℕ) : allCost i / ((i:ℝ)+1)^2 + 1 ≤ 642*A := by
    have hh : allCost i ≤ 641*A*((i:ℝ)+1)^2 := by
      unfold allCost
      linarith [hs i,uniform_F A ha hs i]
    have h' := (div_le_iff₀ (by positivity : 0 < ((i:ℝ)+1)^2)).mpr hh
    linarith
  induction j with
  | zero =>
    have h := hv 0
    simpa [fee,total] using (h.trans (show 642*A ≤ 1284*A by linarith))
  | succ j ih =>
    exact (BlueMaximalBridge.fee_step allCost allCost_nn j).trans (by linarith [hv (j+1)])

lemma block_log (N k : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ N) (hl : 2^k < 2*N) :
    ((k:ℝ))^2 ≤ 16*(Real.log N)^2 := by
  have hN : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hN
  have h2 := Real.log_le_log (by positivity : 0 < (2:ℝ)^k)
     (show (2:ℝ)^k ≤ 2*N by exact_mod_cast hl.le)
  rw [Real.log_pow,Real.log_mul (by norm_num) hp.ne'] at h2
  have h3 : (k:ℝ) ≤ 4*Real.log N := by
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) k]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem triangle_log (A : ℝ) (ha : 1 ≤ A)
    (hs : ∀ j : ℕ, short j ≤ A*((j:ℝ)+1)^2) (N : ℕ) (hn : 2 ≤ N) :
    |triangle N| ≤ (164352*A)*N*(Real.log N)^2 := by
  let k := Nat.clog 2 N
  have hk' : N ≤ 2^k := Nat.le_pow_clog (by decide) N
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at hk'
    omega
  have hl : 2^k < 2*N := by
    have hh : 2^(k-1) < N := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by change k-1 < k; omega)
    have h := Nat.mul_lt_mul_of_pos_left hh (by decide : 0 < 2)
    rwa [← pow_succ',Nat.sub_add_cancel hk] at h
  have hp := (BlueSmallOnly.point k N hk hl hk').trans
    (mul_le_mul_of_nonneg_left (uniform_fee A ha hs k) (by norm_num))
  have hn0 : 0 < N := by omega
  have hk0 : 0 < k := by omega
  have ha0 : 0 < A := by linarith
  refine ((div_le_iff₀ (by positivity : 0 < (N:ℝ)*k^2)).mp hp).trans ?_
  have h := mul_le_mul_of_nonneg_left (block_log N k hk hn hl)
    (show 0 ≤ 8*(1284*A)*N by positivity)
  linarith

end
end BlueUniformShort
#print axioms BlueUniformShort.triangle_log
