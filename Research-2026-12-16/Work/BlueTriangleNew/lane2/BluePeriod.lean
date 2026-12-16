import BlueSmoothAverage
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical
namespace TriangleSpectrum
noncomputable section

def wave (N q h i : ℕ) : ℝ := (packet N q h i).re

lemma wave_period (N q h i k : ℕ) (hq : 0 < q) :
    wave N q h (i+q*k) = wave N q h i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_comm _ q]
    unfold wave at *
    rw [packet_period N q h _ hq,ih]

lemma wave_progression (N q r h i : ℕ) (hq : 0 < q) (hd : ¬q ∣ r) :
    (∑ k ∈ range q, wave N q h (i+r*k)) = 0 := by
  unfold wave packet
  rw [← Complex.re_sum,sum_comm]
  suffices (∑ a ∈ range q, ∑ k ∈ range q,
      numerator N q h a * e ((↑(i+r*k:ℕ):ℝ)*a/q)) = 0 by rw [this];rfl
  refine sum_eq_zero fun a _ => ?_
  by_cases ha : a.Coprime q
  · have am : 0 < r*a%q := Nat.pos_of_ne_zero fun he =>
      hd (ha.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero he))
    have eq (k : ℕ) : e ((↑(i+r*k:ℕ):ℝ)*a/q) =
        e ((i:ℝ)*a/q) * e ((↑(r*a%q:ℕ):ℝ)*k/q) := by
      let u := r*a/q
      rw [← e_add,← e_add_int ((i:ℝ)*a/q+(↑(r*a%q:ℕ):ℝ)*k/q) (((↑(u*k:ℕ):ℤ)))]
      congr 1
      have e1 : (↑(r*a%q:ℕ):ℝ)+(q:ℝ)*(↑(u:ℕ):ℝ)=r*a := by
        dsimp [u]; exact_mod_cast Nat.mod_add_div (r*a) q
      push_cast
      field_simp
      linear_combination - (k:ℝ)*e1
    simp_rw [eq,← mul_assoc]
    rw [← mul_sum,sum_e_div_prime_eq_zero hq am (Nat.mod_lt _ hq),mul_zero]
  · simp [numerator,ha]

lemma sum_tiles (q r : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (r*q), f i) = ∑ j ∈ range r, ∑ k ∈ range q, f (r*k+j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ (n:=q),sum_add_distrib]

def stripe (f g : ℕ → ℝ) (A B ℓ : ℕ) :=
  ∑ i ∈ range ℓ, f (A+i) * g (B+(ℓ-1-i))

lemma stripe_flip (f g : ℕ → ℝ) (A B ℓ : ℕ) :
    stripe f g A B ℓ = stripe g f B A ℓ := by
  unfold stripe
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [show ℓ-1-(ℓ-1-i)=i from by have := mem_range.mp hi;omega,mul_comm]

lemma stripe_zero_aux (N q r h A B : ℕ) (hq : 0 < q) (hr : 0 < r) (hd : ¬q ∣ r) :
    stripe (wave N q h) (wave N r h) A B (r*q) = 0 := by
  unfold stripe
  rw [sum_tiles]
  refine sum_eq_zero fun j hj => ?_
  have hj := mem_range.mp hj
  calc
    _ = ∑ k ∈ range q, wave N q h (A+j+r*k) * wave N r h (B+(r-1-j)) := by
      refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.mp hk
      have e := Nat.mul_le_mul_left r (show k+1 ≤ q by omega)
      rw [Nat.mul_succ] at e
      rw [show A+(r*k+j)=A+j+r*k by omega,
        show B+(r*q-1-(r*k+j)) = B+(r-1-j)+r*(q-(k+1)) by
          rw [Nat.mul_sub_left_distrib,Nat.mul_succ];omega,
        wave_period _ _ _ _ _ hr]
    _ = 0 := by rw [← sum_mul,wave_progression _ _ _ _ _ hq hd,zero_mul]

theorem stripe_zero (N q r h A B : ℕ) (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r) :
    stripe (wave N q h) (wave N r h) A B (q*r) = 0 := by
  by_cases hd : q ∣ r
  · rw [stripe_flip]
    exact stripe_zero_aux _ _ _ _ _ _ hr hq (fun e => hne (Nat.dvd_antisymm hd e))
  · rw [Nat.mul_comm q r]
    exact stripe_zero_aux _ _ _ _ _ _ hq hr hd

end
end TriangleSpectrum
#print axioms TriangleSpectrum.stripe_zero

