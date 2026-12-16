import TriangleWeighted
open Finset
namespace TrianglePrimitive
noncomputable section

def ramp (H i : ℕ) : ℝ := ((H:ℝ)-i-1)/H

theorem ramp_norm (H : ℕ) : (∑ i ∈ range H, ramp H i ^ 2) ≤ (H:ℝ) := by
  calc
    _ ≤ ∑ _i ∈ range H, (1:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have h : (i:ℝ)+1 ≤ H := by exact_mod_cast (show i+1 ≤ H from mem_range.mp hi)
      have h0 : (0:ℝ) < H := by linarith [Nat.cast_nonneg (α := ℝ) i]
      have a : 0 ≤ ramp H i := div_nonneg (by linarith) h0.le
      have b : ramp H i ≤ 1 := (div_le_iff₀ h0).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
      nlinarith
    _ = _ := by simp

theorem ramp_id (f : ℕ → ℝ) (H n : ℕ) (hh : 0 < H) :
    f n = boxSum f H n / H + (wbox (ramp H) f H n - wbox (ramp H) f H (n+1)) := by
  have h := center_exact (fun i => f (n+i)) H hh
  simp only [Nat.add_zero,correction,← Nat.add_assoc] at h
  unfold boxSum wbox
  rw [← sum_sub_distrib]
  apply h.trans
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [show n+1+i = n+i+1 by omega]
  unfold ramp
  ring

theorem slide (f v : ℕ → ℝ) (H x : ℕ) (h0 : v 0 = 0) (he : v H = 0) :
    wbox v f H x - wbox v f H (x+1) = wbox (fun i => v (i+1)-v i) f H (x+1) := by
  have t := sum_range_sub (fun i => v i * f (x+i)) H
  simp only [h0,he,zero_mul,sub_zero, sum_sub_distrib,sub_eq_zero] at t
  unfold wbox
  simp only [sub_mul,sum_sub_distrib]
  rw [← t]
  congr 1
  exact sum_congr rfl fun i _ => by rw [show x+(i+1)=x+1+i by omega]

theorem parts (R G : ℕ → ℝ) (M B : ℕ) :
    (∑ n ∈ Ioc M (M+B), (R n - R (n+1))*G n) =
      R (M+1)*G (M+1) - R (M+B+1)*G (M+B+1) +
      ∑ n ∈ Ioc M (M+B), R (n+1)*(G (n+1)-G n) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [← Nat.add_assoc M B 1,sum_Ioc_succ_top (by omega),sum_Ioc_succ_top (by omega),ih]
    ring

def smoothPair (f g v : ℕ → ℝ) (N M B H : ℕ) :=
  ∑ n ∈ Ioc M (M+B), f n * wbox v g H (N-n)

theorem smooth_decomp (f g v : ℕ → ℝ) (N M B H : ℕ) (hh : 0 < H) (hn : M+B < N)
    (h0 : v 0 = 0) (he : v H = 0) :
    let R := wbox (ramp H) f H
    let G := fun n => wbox v g H (N-n)
    smoothPair f g v N M B H =
      (∑ n ∈ Ioc M (M+B), boxSum f H n * G n) / H +
      (R (M+1)*G (M+1) - R (M+B+1)*G (M+B+1) +
      ∑ n ∈ Ioc M (M+B), R (n+1)*wbox (fun i => v (i+1)-v i) g H (N-n)) := by
  intro R G
  have hs (n : ℕ) (h : n ∈ Ioc M (M+B)) : G (n+1)-G n = wbox (fun i => v (i+1)-v i) g H (N-n) := by
    have := (mem_Ioc.mp h).2
    have a := slide g v H (N-(n+1)) h0 he
    rw [show N-(n+1)+1=N-n by omega] at a
    exact a
  have ht := parts R G M B
  rw [sum_congr rfl (show ∀ n ∈ Ioc M (M+B), R (n+1)*(G (n+1)-G n) = _ from
    fun n h => congrArg (R (n+1) * ·) (hs n h))] at ht
  rw [← ht,sum_div,← sum_add_distrib]
  unfold smoothPair
  refine sum_congr rfl fun n _ => ?_
  change f n * G n = _
  rw [ramp_id f H n hh]
  dsimp [R]
  ring
end
end TrianglePrimitive
#print axioms TrianglePrimitive.smooth_decomp
