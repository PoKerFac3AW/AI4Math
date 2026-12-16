import TrianglePowerPair
open Classical Finset TriangleTail
namespace TrianglePrimitive
noncomputable section

def slots (M k g : ℕ) := (range k).filter fun v => ∃ p : ℕ, k*p + g*v = M

theorem slots_bound (M k g : ℕ) (hk : 0 < k) : (slots M k g).card ≤ k.gcd g := by
  let d := k.gcd g
  let t := k/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left g hk
  have kt : t*d = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k g)
  have gt : g/d*d = g := Nat.div_mul_cancel (Nat.gcd_dvd_right k g)
  have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left k g)) hd
  have sep (a b : ℕ) (ha : a ∈ slots M k g) (hb : b ∈ slots M k g) (hab : a < b) : a/t < b/t := by
    obtain ⟨p,hp⟩ := (mem_filter.mp ha).2
    obtain ⟨q,hq⟩ := (mem_filter.mp hb).2
    have dv : k ∣ g*(b-a) := by
      rw [Nat.mul_sub,show g*b-g*a = k*p-k*q by omega]
      exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    have dv' : t ∣ (g/d)*(b-a) := by
      apply Nat.dvd_of_mul_dvd_mul_right hd
      rw [kt,mul_right_comm,gt]; exact dv
    have cop : Nat.Coprime t (g/d) := Nat.coprime_div_gcd_div_gcd hd
    have h := Nat.le_of_dvd (by omega : 0 < b-a) (cop.dvd_of_dvd_mul_left dv')
    have hh := Nat.div_le_div_right (show a+t ≤ b by omega) (c:=t)
    rw [Nat.add_div_right _ ht] at hh
    exact hh
  have inj : Set.InjOn (fun v => v/t) (slots M k g) := by
    intro a ha b hb he
    rcases lt_trichotomy a b with l|l|l
    · exact ((sep a b ha hb l).ne he).elim
    · exact l
    · exact ((sep b a hb ha l).ne he.symm).elim
  have sub : Set.MapsTo (fun v => v/t) (slots M k g) (range d) := by
    intro v hv
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul ht,mul_comm,kt]
    exact mem_range.mp (mem_filter.mp hv).1
  simpa [d] using card_le_card_of_injOn _ sub inj

theorem gap_average (K G : ℕ) :
    (∑ g ∈ Ioc 0 G, ∑ k ∈ Ioc 0 K, (k.gcd g : ℝ)) ≤ (K:ℝ)*G*(1+Real.log G) := by
  have dom (k g : ℕ) (hg : g ∈ Ioc 0 G) :
      (k.gcd g : ℝ) ≤ ∑ d ∈ Ioc 0 G, (d:ℝ)*hit d k*hit d g := by
    have h := mem_Ioc.mp hg
    have mem : k.gcd g ∈ Ioc 0 G := mem_Ioc.mpr (show 0 < k.gcd g ∧ k.gcd g ≤ G from
      ⟨Nat.gcd_pos_of_pos_right k h.1,(Nat.le_of_dvd h.1 (Nat.gcd_dvd_right k g)).trans h.2⟩)
    apply le_trans _ (single_le_sum (f:=fun d : ℕ => (d:ℝ)*hit d k*hit d g) (fun d _ => by unfold hit; split_ifs <;> positivity) mem)
    simp [hit,Nat.gcd_dvd_left,Nat.gcd_dvd_right]
  have hh := harmonic_le_one_add_log G
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  calc
    _ ≤ ∑ g ∈ Ioc 0 G, ∑ k ∈ Ioc 0 K, ∑ d ∈ Ioc 0 G, (d:ℝ)*hit d k*hit d g :=
      sum_le_sum fun g hg => sum_le_sum fun k _ => dom k g hg
    _ = ∑ d ∈ Ioc 0 G, (d:ℝ)*((K/d:ℕ):ℝ)*((G/d:ℕ):ℝ) := by
      simp_rw [sum_comm (s:=Ioc 0 K) (t:=Ioc 0 G),← sum_mul,← mul_sum,multiples]
      rw [sum_comm]; simp_rw [← mul_sum,multiples]
    _ ≤ ∑ d ∈ Ioc 0 G, (K:ℝ)*G*(d:ℝ)⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      rw [← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast (mem_Ioc.mp hd).1 : (0:ℝ)<d),mul_assoc _ _ (d:ℝ)]
      exact mul_le_mul (by exact_mod_cast Nat.mul_div_le K d) (by exact_mod_cast Nat.div_mul_le_self G d) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum,show Ioc 0 G = Icc 1 G by ext; simp; omega]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
end
end TrianglePrimitive
#print axioms TrianglePrimitive.slots_bound
#print axioms TrianglePrimitive.gap_average


