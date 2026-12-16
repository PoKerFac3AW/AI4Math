import TriangleSwap
open Finset ArithmeticFunction
namespace TrianglePrimitive
noncomputable section

def atom (d a t : ℕ) := hit d (a+t+1)
def pulse (d H i t : ℕ) := atom d (H+i+1) t - atom d (H-(i+1)) t
def wave (d H : ℕ) (w : ℕ → ℝ) (t : ℕ) := ∑ i ∈ range H, w i * pulse d H i t

theorem joint (d e a b t : ℕ) (hc : d.Coprime e) :
    atom d a t * atom e b t = atom (d*e) (Nat.chineseRemainder hc a b).val t := by
  obtain ⟨ha,hb⟩ := (Nat.chineseRemainder hc a b).property
  have he := ((ha.add_right t).add_right 1).dvd_iff (dvd_refl d)
  have hf := ((hb.add_right t).add_right 1).dvd_iff (dvd_refl e)
  unfold atom hit
  have iff' (x : ℕ) : d*e ∣ x ↔ d ∣ x ∧ e ∣ x :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right d e) h,dvd_trans (dvd_mul_left e d) h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [iff',he,hf]
  by_cases u : d ∣ a+t+1 <;> by_cases v : e ∣ b+t+1 <;> simp [u,v]

theorem shifted_gap (q a b B : ℕ) (hq : 0 < q) :
    |∑ t ∈ range B, (atom q a t - atom q b t)| ≤ 1 := by
  unfold atom
  rw [sum_sub_distrib,interval_hit,interval_hit,abs_le]
  have ha := floor_error a B q hq
  have hb := floor_error b B q hq
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast (show (b+B)/q-b/q ≤ (a+B)/q-a/q+1 by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show (a+B)/q-a/q ≤ 1+((b+B)/q-b/q) by omega)

theorem cross_one (d e H i b B : ℕ) (hc : d.Coprime e) (hd : 0 < d) (he : 0 < e) :
    |∑ t ∈ range B, pulse d H i t * atom e b t| ≤ 1 := by
  simp only [pulse,sub_mul,joint d e _ _ _ hc]
  exact shifted_gap _ _ _ _ (Nat.mul_pos hd he)

theorem cross_pair (d e H i j B : ℕ) (hc : d.Coprime e) (hd : 0 < d) (he : 0 < e) :
    |∑ t ∈ range B, pulse d H i t * pulse e H j t| ≤ 2 := by
  change |∑ t ∈ range B, pulse d H i t * (atom e (H+j+1) t - atom e (H-(j+1)) t)| ≤ 2
  simp only [mul_sub,sum_sub_distrib]
  apply (abs_sub _ _).trans
  exact (add_le_add (cross_one d e H i _ B hc hd he) (cross_one d e H i _ B hc hd he)).trans (by norm_num)

theorem cross_wave (d e H B : ℕ) (hc : d.Coprime e) (hd : 0 < d) (he : 0 < e) (w : ℕ → ℝ) :
    |∑ t ∈ range B, wave d H w t * wave e H w t| ≤ 2 * (∑ i ∈ range H, |w i|)^2 := by
  unfold wave
  simp only [sum_mul_sum]
  rw [sum_comm,sq,sum_mul_sum,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  have h := cross_pair d e H i j B hc hd he
  have h' := mul_le_mul_of_nonneg_right h (abs_nonneg (w i * w j))
  rw [← abs_mul,sum_mul,abs_mul (w i)] at h'
  apply le_trans _ h'
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun t _ => by ring

theorem clash (d a b t : ℕ) (hab : a < b) (hb : b < d) : atom d a t * atom d b t = 0 := by
  unfold atom hit
  split_ifs with ha hc
  · have hd := Nat.dvd_sub hc ha
    rw [show b+t+1-(a+t+1) = b-a by omega] at hd
    have := Nat.le_of_dvd (by omega : 0 < b-a) hd
    omega
  all_goals simp

theorem orth (d H i j t : ℕ) (hd : 2*H < d) (hi : i < H) (hj : j < H) (hne : i ≠ j) :
    pulse d H i t * pulse d H j t = 0 := by
  have aux (a b : ℕ) (ha : a ≤ 2*H) (hb : b ≤ 2*H) (hne : a ≠ b) :
      atom d a t * atom d b t = 0 := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact clash d a b t h (by omega)
    · rw [mul_comm]; exact clash d b a t h (by omega)
  unfold pulse
  rw [sub_mul,mul_sub,mul_sub,aux _ _ (by omega) (by omega) (by omega),
    aux _ _ (by omega) (by omega) (by omega),aux _ _ (by omega) (by omega) (by omega),
    aux _ _ (by omega) (by omega) (by omega)]
  ring

theorem wave_sq (d H t : ℕ) (hd : 2*H < d) (w : ℕ → ℝ) :
    (wave d H w t)^2 = ∑ i ∈ range H, (w i)^2 * (atom d (H+i+1) t + atom d (H-(i+1)) t) := by
  unfold wave
  rw [sq,sum_mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · have hc := clash d (H-(i+1)) (H+i+1) t (by omega) (by have := mem_range.mp hi; omega)
    unfold pulse atom hit at *
    split_ifs at * <;> norm_num at hc <;> ring
  · intro j hj hne
    rw [mul_mul_mul_comm,orth d H i j t hd (mem_range.mp hi) (mem_range.mp hj) hne.symm,mul_zero]

theorem diagonal (d H B : ℕ) (hd : 2*H < d) (w : ℕ → ℝ) :
    (∑ t ∈ range B, (wave d H w t)^2) ≤ (∑ i ∈ range H, w i ^ 2) * (2 * (((B/d:ℕ):ℝ)+1)) := by
  simp_rw [wave_sq d H _ hd w]
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have aux (a : ℕ) : (∑ t ∈ range B, atom d a t) ≤ ((B/d:ℕ):ℝ)+1 := by
    unfold atom
    rw [interval_hit]
    exact_mod_cast (floor_error a B d (by omega)).2
  rw [two_mul]
  exact add_le_add (aux _) (aux _)

def packet (s : Finset ℕ) (H : ℕ) (w : ℕ → ℝ) (t : ℕ) :=
  ∑ d ∈ s, vonMangoldt d * wave d H w t

theorem packet_energy (s : Finset ℕ) (H B : ℕ) (w : ℕ → ℝ)
    (hs : ∀ d ∈ s, 2*H < d) (hc : ∀ d ∈ s, ∀ e ∈ s, d ≠ e → d.Coprime e) :
    (∑ t ∈ range B, packet s H w t ^ 2) ≤
    (∑ d ∈ s, (vonMangoldt d)^2 * ((∑ i ∈ range H, w i ^ 2) * (2 * (((B/d:ℕ):ℝ)+1)))) +
    (∑ d ∈ s, vonMangoldt d)^2 * (2 * (∑ i ∈ range H, |w i|)^2) := by
  let C := 2 * (∑ i ∈ range H, |w i|)^2
  let D := fun d : ℕ => (vonMangoldt d)^2 * ((∑ i ∈ range H, w i ^ 2) * (2 * (((B/d:ℕ):ℝ)+1)))
  have hpair (d : ℕ) (hd : d ∈ s) (e : ℕ) (he : e ∈ s) :
      (∑ t ∈ range B, (vonMangoldt d * wave d H w t) * (vonMangoldt e * wave e H w t)) ≤
      (if d = e then D d else 0) + vonMangoldt d * vonMangoldt e * C := by
    simp_rw [mul_mul_mul_comm (vonMangoldt d) _ (vonMangoldt e),← mul_sum]
    split
    · subst e
      apply le_add_of_le_of_nonneg _ (by unfold C; have := vonMangoldt_nonneg (n := d); positivity)
      simp_rw [← sq]
      exact mul_le_mul_of_nonneg_left (diagonal d H B (hs d hd) w) (sq_nonneg _)
    · rename_i hne
      rw [zero_add]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      exact (le_abs_self _).trans (cross_wave d e H B (hc d hd e he hne)
        ((Nat.zero_le _).trans_lt (hs d hd)) ((Nat.zero_le _).trans_lt (hs e he)) w)
  unfold packet
  rw [sq (∑ d ∈ s, vonMangoldt d),sum_mul_sum,sum_mul,← sum_add_distrib]
  simp_rw [sq (∑ d ∈ s, vonMangoldt d * wave d H w _),sum_mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [sum_comm,sum_mul]
  apply (sum_le_sum (hpair d hd)).trans
  have heq : (∑ x ∈ s, if d = x then D d else 0) = D d := by
    rw [sum_eq_single_of_mem d hd]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
  rw [sum_add_distrib,heq,← sum_mul]
  simp only [D,C,← sum_mul,le_refl]

def primeLayer (s : Finset ℕ) (x : ℕ) := ∑ d ∈ s, vonMangoldt d * hit d x

theorem packet_eq (s : Finset ℕ) (H t : ℕ) (w : ℕ → ℝ) :
    packet s H w t = osc (H+t+1) H w (primeLayer s) := by
  unfold packet primeLayer
  rw [osc_sum _ _ _ s (fun d => vonMangoldt d) hit]
  refine sum_congr rfl fun d _ => ?_
  unfold wave osc
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  unfold pulse atom
  rw [show H+i+1+t+1 = H+t+1+i+1 by omega,show H-(i+1)+t+1 = H+t+1-(i+1) by omega]

theorem prime_bilinear (s : Finset ℕ) (H B : ℕ) (w A : ℕ → ℝ)
    (hs : ∀ d ∈ s, 2*H < d) (hp : ∀ d ∈ s, d.Prime) :
    (∑ t ∈ range B, A t * osc (H+t+1) H w (primeLayer s))^2 ≤
    (∑ t ∈ range B, A t ^ 2) *
    ((∑ d ∈ s, (vonMangoldt d)^2 * ((∑ i ∈ range H, w i ^ 2) * (2 * (((B/d:ℕ):ℝ)+1)))) +
    (∑ d ∈ s, vonMangoldt d)^2 * (2 * (∑ i ∈ range H, |w i|)^2)) := by
  simp_rw [← packet_eq]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact mul_le_mul_of_nonneg_left (packet_energy s H B w hs fun d hd e he hne =>
    (Nat.coprime_primes (hp d hd) (hp e he)).mpr hne) (sum_nonneg fun _ _ => sq_nonneg _)

end
end TrianglePrimitive
#print axioms TrianglePrimitive.cross_wave
#print axioms TrianglePrimitive.diagonal
#print axioms TrianglePrimitive.packet_energy
#print axioms TrianglePrimitive.prime_bilinear
