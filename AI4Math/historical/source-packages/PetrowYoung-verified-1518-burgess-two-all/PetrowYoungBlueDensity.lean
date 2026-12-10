import PetrowYoungBlueParameters
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
open Finset ArithmeticFunction PetrowYoungParameters
open scoped Classical ArithmeticFunction.Moebius
namespace PetrowYoungDensity
noncomputable section
set_option maxHeartbeats 500000

def C (m A:ℕ) := ((Icc 1 A).filter fun a => a.Coprime m).card

theorem density_formula {m:ℕ} (hm:m≠0) (A:ℕ) :
    (C m A:ℤ)=∑ d∈m.divisors, μ d * ((A/d:ℕ):ℤ) := by
  classical
  have pt (a:ℕ) : (if a.Coprime m then (1:ℤ) else 0) =
      ∑ d∈m.divisors, if d∣a then μ d else 0 := by
    rw [← sum_filter]
    have eh : m.divisors.filter (· ∣ a) = (a.gcd m).divisors := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,ne_eq,Nat.gcd_eq_zero_iff,hm,
        and_false,not_false_eq_true,and_true];tauto
    have hf:= congrArg (fun f:ArithmeticFunction ℤ => f (a.gcd m)) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hf
    rw [eh,hf]
  have hc : (C m A:ℤ)=∑ a∈Icc 1 A, if a.Coprime m then (1:ℤ) else 0 := by
    rw [←sum_filter];simp [C]
  rw [hc,sum_congr rfl (fun a _ => pt a),sum_comm]
  apply sum_congr rfl;intro d _
  rw [←sum_filter]
  have eh : (Icc 1 A).filter (d∣·)=(range (A+1)).filter (fun k => k≠0 ∧ d∣k) := by
    ext x;simp only [mem_filter,mem_Icc,mem_range];omega
  rw [eh,sum_const,Nat.card_multiples']
  simp [nsmul_eq_mul,mul_comm]

theorem C_period (m:ℕ) : C m m=m.totient := by
  have e : Icc 1 m=Ico 1 (1+m) := by ext x;simp;omega
  simpa only [C,e,Nat.coprime_comm] using Nat.filter_coprime_Ico_eq_totient m 1

theorem compare {m:ℕ} (hm:m≠0) (A:ℕ) : A*m.totient ≤ m*(C m A + m.divisors.card) := by
  have hφ := density_formula hm m
  rw [C_period] at hφ
  have h : (A:ℤ)*m.totient - m*(C m A) =
      ∑ d∈m.divisors, μ d*((A:ℤ)*(m/d:ℕ)-(m:ℤ)*(A/d:ℕ)) := by
    rw [hφ,density_formula hm A,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro d _;ring
  have hbound (d:ℕ) (hd:d∈m.divisors) :
      μ d*((A:ℤ)*(m/d:ℕ)-(m:ℤ)*(A/d:ℕ)) ≤ (m:ℤ) := by
    have hp:=Nat.pos_of_mem_divisors hd
    have hx:=Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    have hr:=Nat.mod_add_div A d
    have e : (A:ℤ)*(m/d:ℕ)-(m:ℤ)*(A/d:ℕ)= (A%d:ℕ)*(m/d:ℕ) := by
      have he : ((m/d:ℕ):ℤ)*d=m := by exact_mod_cast hx
      have he' : ((A%d:ℕ):ℤ)+d*(A/d:ℕ)=A := by exact_mod_cast hr
      linear_combination ((m/d:ℕ):ℤ)*he'*(-1) + ((A/d:ℕ):ℤ)*he
    rw [e]
    have hh : (A%d)*(m/d)≤m := by
      exact (Nat.mul_le_mul_right (m/d) (Nat.mod_lt A hp).le).trans_eq ((Nat.mul_comm ..).trans hx)
    have hmu : μ d ≤ 1 := (le_abs_self _).trans abs_moebius_le_one
    calc
      _ ≤ 1*((A%d:ℕ)*(m/d:ℕ):ℤ) := mul_le_mul_of_nonneg_right hmu (by positivity)
      _ ≤ _ := by simp only [one_mul];exact_mod_cast hh
  have hd := sum_le_sum hbound
  rw [←h,sum_const] at hd
  simp only [nsmul_eq_mul] at hd
  have hh:(A:ℤ)*m.totient ≤ (m:ℤ)*(C m A + m.divisors.card) := by linarith
  exact_mod_cast hh

theorem mod_le_div_totient {m:ℕ} (hm:m≠0) : m≤m.divisors.card*m.totient := by
  calc
    _ = ∑ d∈m.divisors,d.totient := (Nat.sum_totient m).symm
    _ ≤ ∑ _d∈m.divisors,m.totient := by
      apply sum_le_sum;intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp

/-- Positive multipliers in [1,A] prime to m² have density at least
1/(2 τ(m)²), *uniformly even for very short averaging windows*. -/
theorem density_units {m A:ℕ} (hm:m≠0) (hA:1≤A) :
    A≤2*m.divisors.card^2*(unitsU m A).card := by
  have he : C m A=(unitsU m A).card := by
    unfold C unitsU
    congr 1;ext a;simp [Nat.coprime_pow_right_iff]
  have hc : 1≤C m A := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hA⟩,Nat.coprime_one_left _⟩⟩
  have hd : 1≤m.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hm⟩⟩
  have h1:=Nat.mul_le_mul_left A (mod_le_div_totient hm)
  have h2:=Nat.mul_le_mul_left m.divisors.card (compare hm A)
  have hh : A ≤ m.divisors.card*(C m A + m.divisors.card) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hm)
    calc
      _ = A*m := by ring
      _ ≤ A*(m.divisors.card*m.totient) := h1
      _ = m.divisors.card*(A*m.totient) := by ring
      _ ≤ m.divisors.card*(m*(C m A+m.divisors.card)) := h2
      _ = _ := by ring
  rw [←he]
  apply hh.trans
  have h₁ := Nat.mul_le_mul_right (m.divisors.card*C m A) hd
  have h₂ := Nat.mul_le_mul_left (m.divisors.card^2) hc
  nlinarith only [h₁,h₂]
end
end PetrowYoungDensity
#print axioms PetrowYoungDensity.density_units
