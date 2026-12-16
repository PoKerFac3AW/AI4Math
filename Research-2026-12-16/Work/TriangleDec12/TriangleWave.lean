import TriangleLocal
open Finset TriangleTail
namespace TrianglePrimitive
noncomputable section

def ripple (P Q H : ℕ) (w : ℕ → ℝ) (x : ℕ) := osc x H w (strip P Q)

theorem reverse_energy (w : ℕ → ℝ) (M B N H P Q : ℕ)
    (hn : M+B+H+Q < N) (hb : 1 ≤ B) (hq : 1 ≤ Q) (hp : P ≤ Q)
    (hd : Q ≤ 2*P) (hh : H ≤ P+1) :
    (∑ n ∈ Ioc M (M+B), ripple P Q H w (N-n) ^ 2) ≤
      8 * Real.log 4 * Real.log Q * (∑ i ∈ range H, w i ^ 2) * ((B:ℝ)-1+(Q:ℝ)^2) := by
  let A := fun n => ripple P Q H w (N-n)
  have ht := tail_window A w M B N H P Q hn hb hq hp hd hh
  change (∑ n ∈ Ioc M (M+B), A n * A n)^2 ≤ _ at ht
  simp only [← sq] at ht
  by_cases hz : (∑ n ∈ Ioc M (M+B), A n ^ 2) = 0
  · change (∑ n ∈ Ioc M (M+B), A n ^ 2) ≤ _
    rw [hz]
    have := Real.log_nonneg (show (1:ℝ) ≤ Q by exact_mod_cast hq)
    have hb' : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
    positivity
  have hpos := lt_of_le_of_ne (sum_nonneg (s := Ioc M (M+B)) (fun n _ => sq_nonneg (A n))) (Ne.symm hz)
  apply le_of_mul_le_mul_right _ hpos
  change (∑ n ∈ Ioc M (M+B), A n ^ 2) * _ ≤ _
  rw [← sq]
  exact ht.trans (le_of_eq (by ring))

theorem forward_energy (w : ℕ → ℝ) (M B H P Q : ℕ)
    (hm : H+Q ≤ M) (hb : 1 ≤ B) (hq : 1 ≤ Q) (hp : P ≤ Q)
    (hd : Q ≤ 2*P) (hh : H ≤ P+1) :
    (∑ n ∈ Ioc M (M+B), ripple P Q H w n ^ 2) ≤
      8 * Real.log 4 * Real.log Q * (∑ i ∈ range H, w i ^ 2) * ((B:ℝ)-1+(Q:ℝ)^2) := by
  let T := M+M+B+1
  apply le_trans _ (reverse_energy w M B T H P Q (by unfold T; omega) hb hq hp hd hh)
  apply le_of_eq
  refine sum_bij (fun n _ => T-n) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Ioc,T] at *; omega
  · intro i hi j hj he; simp only [mem_Ioc,T] at *; omega
  · intro j hj; refine ⟨T-j,?_,?_⟩ <;> simp only [mem_Ioc,T] at * <;> omega
  · intro i hi
    rw [Nat.sub_sub_self (show i ≤ T by have := (mem_Ioc.mp hi).2; unfold T; omega)]

def doubleWave (D E P Q N M B H : ℕ) (u v : ℕ → ℝ) :=
  ∑ n ∈ Ioc M (M+B), ripple D E H u n * ripple P Q H v (N-n)

theorem long_wave (D E P Q N M B H : ℕ) (u v : ℕ → ℝ)
    (hm : H+E ≤ M) (hn : M+B+H+Q < N) (hb : 1 ≤ B)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hqp : Q ≤ 2*P) (hr : H ≤ P+1)
    (hu : (∑ i ∈ range H, u i ^ 2) ≤ (H:ℝ)) (hv : (∑ i ∈ range H, v i ^ 2) ≤ (H:ℝ))
    (hes : E^2 ≤ N) (hqs : Q^2 ≤ N) :
    |doubleWave D E P Q N M B H u v| ≤ 16 * Real.log 4 * Real.log N * H * N := by
  have cap (X : ℕ) (w : ℕ → ℝ) (hx : 1 ≤ X) (hxn : X ≤ N) (hs : X^2 ≤ N)
      (hw : (∑ i ∈ range H, w i ^ 2) ≤ (H:ℝ)) :
      8 * Real.log 4 * Real.log X * (∑ i ∈ range H, w i ^ 2) * ((B:ℝ)-1+(X:ℝ)^2) ≤
      16 * Real.log 4 * Real.log N * H * N := by
    have h1 : (1:ℝ) ≤ X := by exact_mod_cast hx
    have h2 := Real.log_nonneg h1
    have h3 := Real.log_le_log (by linarith : (0:ℝ) < X) (by exact_mod_cast hxn : (X:ℝ) ≤ N)
    have h4 : (X:ℝ)^2 ≤ N := by exact_mod_cast hs
    have h5 : (B:ℝ) ≤ N := by exact_mod_cast (show B ≤ N by omega)
    have h6 := h2.trans h3
    have h7 : 0 ≤ (B:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb)
    calc
      _ ≤ 8 * Real.log 4 * Real.log N * H * (2*(N:ℝ)) := by gcongr; linarith
      _ = _ := by ring
  have a := (forward_energy u M B H D E hm hb he hd hed hl).trans (cap E u he (by omega) hes hu)
  have b := (reverse_energy v M B N H P Q hn hb hq hp hqp hr).trans (cap Q v hq (by omega) hqs hv)
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,sq (16 * _ * _ * _ * _)]
  unfold doubleWave
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul a b (by positivity) (by positivity))

theorem transport (D E P Q N M B H : ℕ) (u v : ℕ → ℝ) (hm : H ≤ M) (hn : M+B+H ≤ N) :
    doubleWave D E P Q N M B H u v = ∑ i ∈ range H, u i *
      (localPair D E P Q (N+(i+1)) (M+(i+1)) B H v -
       localPair D E P Q (N-(i+1)) (M-(i+1)) B H v) := by
  let F := fun n => ripple P Q H v (N-n)
  have shift (L T : ℕ) (h : M+T = L+N) :
      (∑ n ∈ Ioc M (M+B), strip D E (L+(n-M)) * F n) = localPair D E P Q T L B H v := by
    unfold localPair
    refine sum_bij (fun n _ => L+(n-M)) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Ioc] at *; omega
    · intro i hi j hj he; simp only [mem_Ioc] at *; omega
    · intro i hi; refine ⟨M+(i-L),?_,?_⟩ <;> simp only [mem_Ioc] at * <;> omega
    · intro i hi
      have := (mem_Ioc.mp hi).1
      rw [show T-(L+(i-M)) = N-i by omega]
      rfl
  unfold doubleWave
  change (∑ n ∈ Ioc M (M+B), osc n H u (strip D E) * F n) = _
  simp only [osc,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [← shift (M+(i+1)) (N+(i+1)) (by omega),← shift (M-(i+1)) (N-(i+1)) (by omega),← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n hn' => ?_
  have := (mem_Ioc.mp hn').1
  rw [show M+(i+1)+(n-M) = n+i+1 by omega,show M-(i+1)+(n-M) = n-(i+1) by omega]
  ring

theorem signed_long (D E P Q N M B H : ℕ) (u v : ℕ → ℝ)
    (hm : H+E ≤ M) (hn : M+B+H+Q < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hqp : Q ≤ 2*P) (hr : H ≤ P+1)
    (hu : (∑ i ∈ range H, u i ^ 2) ≤ (H:ℝ)) (hv : (∑ i ∈ range H, v i ^ 2) ≤ (H:ℝ))
    (hes : E^2 ≤ N) (hqs : Q^2 ≤ N) :
    |(∑ i ∈ range H, u i *
      (localPair D E P Q (N+(i+1)) (M+(i+1)) B H v -
       localPair D E P Q (N-(i+1)) (M-(i+1)) B H v)) / (H:ℝ)| ≤
      16 * Real.log 4 * Real.log N * N := by
  rw [← transport D E P Q N M B H u v (by omega) (by omega),abs_div, Nat.abs_cast,
    div_le_iff₀ (by exact_mod_cast hh : (0:ℝ) < H)]
  exact (long_wave D E P Q N M B H u v hm hn hb he hd hed hl hq hp hqp hr hu hv hes hqs).trans (le_of_eq (by ring))

theorem dual_rms (H : ℕ) (f : ℕ → ℝ) (K : ℝ) (hh : 0 < H)
    (bound : ∀ u : ℕ → ℝ, (∑ i ∈ range H, u i ^ 2) ≤ (H:ℝ) →
      |(∑ i ∈ range H, u i * f i) / (H:ℝ)| ≤ K) :
    (∑ i ∈ range H, f i ^ 2) / (H:ℝ) ≤ K^2 := by
  let S := ∑ i ∈ range H, f i ^ 2
  have hH : (0:ℝ) < H := by exact_mod_cast hh
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  change S / (H:ℝ) ≤ _
  rcases hs.eq_or_lt with h|h
  · rw [← h,zero_div]; exact sq_nonneg _
  let r := Real.sqrt (S / H)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have he : r^2 = S / H := Real.sq_sqrt (by positivity)
  have hu : (∑ i ∈ range H, (f i / r)^2) ≤ (H:ℝ) := by
    simp only [div_pow,← sum_div]
    change S / r^2 ≤ _
    rw [div_le_iff₀ (by positivity),he,mul_div_cancel₀ _ hH.ne']
  have hb := bound (fun i => f i / r) hu
  simp only [div_mul_eq_mul_div,← sq,← sum_div] at hb
  change |S / r / H| ≤ K at hb
  rw [div_right_comm,← he,sq, mul_div_cancel_right₀ _ hr.ne',abs_of_pos hr] at hb
  rw [← he]
  exact pow_le_pow_left₀ hr.le hb 2

theorem long_rms (D E P Q N M B H : ℕ) (v : ℕ → ℝ)
    (hm : H+E ≤ M) (hn : M+B+H+Q < N) (hb : 1 ≤ B) (hh : 0 < H)
    (he : 1 ≤ E) (hd : D ≤ E) (hed : E ≤ 2*D) (hl : H ≤ D+1)
    (hq : 1 ≤ Q) (hp : P ≤ Q) (hqp : Q ≤ 2*P) (hr : H ≤ P+1)
    (hv : (∑ i ∈ range H, v i ^ 2) ≤ (H:ℝ)) (hes : E^2 ≤ N) (hqs : Q^2 ≤ N) :
    (∑ i ∈ range H,
      (localPair D E P Q (N+(i+1)) (M+(i+1)) B H v -
       localPair D E P Q (N-(i+1)) (M-(i+1)) B H v)^2) / (H:ℝ) ≤
      (16 * Real.log 4 * Real.log N * N)^2 := by
  apply dual_rms _ _ _ hh
  exact fun u hu => signed_long D E P Q N M B H u v hm hn hb hh he hd hed hl hq hp hqp hr hu hv hes hqs
end
end TrianglePrimitive
#print axioms TrianglePrimitive.long_wave
#print axioms TrianglePrimitive.signed_long
#print axioms TrianglePrimitive.long_rms
