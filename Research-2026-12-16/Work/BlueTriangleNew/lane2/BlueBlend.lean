import BlueFront
import BlueDilate
import BluePrimeTail
open Finset TriangleSharp BlueCenteredPhysical BlueMobius ArithmeticFunction
namespace TriangleSpectrum
noncomputable section

def lifts (N m X h k i : ℕ) :=
  vonMangoldt k * clipH (spread N m k) X h i

def flagCost (m N : ℕ) (D : ℝ) := ∀ j : ℕ, j^2 ≤ N →
  power2 (haar (flag N m) j) N ≤ D*N*j

lemma lift_energy (N m X h k : ℕ) (D : ℝ) (hk : k ∈ Ico 2 m) (hp : 0 < h)
    (hh : h^2 ≤ N) (hd : 0 ≤ D) (a : flagCost m N D) :
    power2 (lifts N m X h k) N ≤ (m:ℝ)^2*(2*D+32)*N*h := by
  obtain ⟨u,v⟩ := mem_Ico.mp hk
  have hk' : 0 < k := by omega
  have g : ∀ i ∈ Icc 1 (N/k), |flag N m i| ≤ 1 := by intro i _;unfold flag;split <;> norm_num
  have rawP : power2 (haar (spread N m k) h) N ≤ (2*D+32)*N*h := by
    apply (dilate_power k N h (flag N m) hk' g).trans
    have z := a (h/k) ((Nat.pow_le_pow_left (Nat.div_le_self _ _) 2).trans hh)
    have c : (k:ℝ)*↑(h/k:ℕ) ≤ h := by exact_mod_cast Nat.mul_div_le h k
    have e := mul_le_mul_of_nonneg_left z (show 0 ≤ 2*(k:ℝ) by positivity)
    have y := mul_le_mul_of_nonneg_left c (show 0 ≤ D*N by positivity)
    have l := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ h by exact_mod_cast hp) (Nat.cast_nonneg (α:=ℝ) N)
    linarith
  have r : vonMangoldt k ≤ m := by
    apply vonMangoldt_le_log.trans
    linarith [Real.log_le_sub_one_of_pos (show 0 < (k:ℝ) by positivity),
      (Nat.cast_le.mpr v.le : (k:ℝ) ≤ m)]
  have r' := pow_le_pow_left₀ vonMangoldt_nonneg r 2
  apply le_trans (b:=(m:ℝ)^2 * power2 (haar (spread N m k) h) N)
  · unfold power2
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold lifts clipH
    split
    · rw [mul_pow];exact mul_le_mul_of_nonneg_right r' (sq_nonneg _)
    · rw [mul_zero,zero_pow (by decide : 2≠0)]; positivity
  · apply (mul_le_mul_of_nonneg_left rawP (sq_nonneg (m:ℝ))).trans
    exact le_of_eq (by ring)

lemma blend_split (N m X h i : ℕ) (hx : 2*h ≤ X) :
    clipH (blend N m) X h i = clipH (headW N m) X h i + ∑ k ∈ Ico 2 m, lifts N m X h k i := by
  by_cases t : X < i
  · have u (f : ℕ → ℝ) := haar_offsets' f h i (by omega)
    simp only [clipH,lifts,ite_eq_left t,u,blend]
    rw [sum_congr rfl (fun d _ =>
        show headW N m (i-d) + (∑ k ∈ Ico 2 m, vonMangoldt k * spread N m k (i-d)) -
          (headW N m (i-h-d) + ∑ k ∈ Ico 2 m, vonMangoldt k * spread N m k (i-h-d)) =
          (headW N m (i-d)-headW N m (i-h-d)) +
          ∑ k ∈ Ico 2 m, vonMangoldt k * (spread N m k (i-d)-spread N m k (i-h-d)) by
            simp_rw [mul_sub,sum_sub_distrib];ring),sum_add_distrib]
    congr 1
    rw [sum_comm];simp_rw [mul_sum]
  · simp [lifts,clipH,t]

def blockCost (m : ℕ) (D : ℝ) : ℝ :=
  4*(2*D+64)*m^2 + 4*(m:ℝ)^4*(2*D+32) + 1568*Real.exp 6*m^4

theorem rough_power (N X h m : ℕ) (D : ℝ) (hm : 2 ≤ m) (hp : 0 < h)
    (hh : h^2 ≤ N) (hx : 2*h ≤ X) (hs : N < (N/m+1)^2)
    (hd : 0 ≤ D) (a : flagCost m N D) :
    power2 (packSum N X h (rough N m)) N ≤ blockCost m D*N*h := by
  have e := group_power N (Ico 2 m) (lifts N m X h)
  have u := sum_le_sum (s:=Ico 2 m) (fun k hk => lift_energy N m X h k D hk hp hh hd a)
  rw [sum_const,nsmul_eq_mul] at u
  have w := e.trans (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _))
  rw [← mul_assoc,← sq] at w
  have c : ((Ico 2 m).card:ℝ) ≤ m := by exact_mod_cast (show (Ico 2 m).card ≤ m by rw [Nat.card_Ico];omega)
  have z := w.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (by positivity : 0 ≤ (m:ℝ)^2*(2*D+32)*N*h))
  have d := head_power N m X h D hm hp hh hx (a h hh)
  have t : clipH (blend N m) X h = fun i => clipH (headW N m) X h i + ∑ k ∈ Ico 2 m, lifts N m X h k i :=
    funext fun i => blend_split _ _ _ _ i hx
  have b : power2 (clipH (blend N m) X h) N ≤
      2*((2*D+64)*m^2*N*h)+2*((m:ℝ)^2*(m^2*(2*D+32)*N*h)) := by
    rw [t]
    apply (energy_add N _ _).trans
    exact add_le_add (mul_le_mul_of_nonneg_left d (by norm_num)) (mul_le_mul_of_nonneg_left z (by norm_num))
  have r : power2 (packSum N X h (rough N m)) N ≤
      2*power2 (clipH (blend N m) X h) N + 2*power2 (backdrop N X h m) N := by
    unfold power2
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [blend_exact N X h m i hm hs hx (Nat.le_of_lt_succ (mem_range.mp hi))]
    nlinarith [sq_nonneg (clipH (blend N m) X h i - backdrop N X h m i)]
  unfold blockCost
  linarith [backdrop_power N X h m (by nlinarith) hm hs]

end
end TriangleSpectrum
#print axioms TriangleSpectrum.rough_power
