import BlueSmoothWidth
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

def holes (p q a : ℕ) :=
  (range p).filter fun k => ¬ (a+(q/p)*k).Coprime q

lemma hole_iff {p q a k : ℕ} (hp : p.Prime) (hd : p ∣ q) (ha : a.Coprime q) :
    ¬(a+(q/p)*k).Coprime q ↔ p ∣ a+(q/p)*k := by
  have z := Nat.coprime_add_mul_left_left a (q/p) k
  have gcd := z.mpr (ha.of_dvd_right (Nat.div_dvd_of_dvd hd))
  have eq : (a+(q/p)*k).Coprime q ↔ (a+(q/p)*k).Coprime p := by
    have c := Nat.coprime_mul_iff_right (k:=a+(q/p)*k) (m:=p) (n:=q/p)
    rw [Nat.mul_div_cancel' hd] at c
    simp [c,gcd]
  rw [eq,Nat.coprime_comm,hp.coprime_iff_not_dvd,not_not]

lemma one_hole {p q a : ℕ} (hp : p.Prime) (hd : p ∣ q) (ha : a.Coprime q) :
    (holes p q a).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  obtain ⟨a1,a2⟩ := mem_filter.mp hi
  obtain ⟨b1,b2⟩ := mem_filter.mp hj
  have x := (hole_iff hp hd ha).mp a2
  have y := (hole_iff hp hd ha).mp b2
  have t : p.Coprime (q/p) := by
    refine hp.coprime_iff_not_dvd.mpr fun h => ?_
    have u := (Nat.dvd_add_left (dvd_mul_of_dvd_left h i)).mp x
    exact (hp.coprime_iff_not_dvd.mp (ha.of_dvd_right hd).symm) u
  have m := (Nat.modEq_zero_iff_dvd.mpr x).trans (Nat.modEq_zero_iff_dvd.mpr y).symm
  exact ((Nat.ModEq.add_left_cancel' a m).cancel_left_of_coprime t.gcd_eq_one).eq_of_lt_of_lt
    (mem_range.mp a1) (mem_range.mp b1)

def banned (p : ℕ) (x y : Fr) := holes p x.1 x.2 ∪ holes p y.1 y.2

theorem two_holes {p : ℕ} {x y : Fr} (hp : p.Prime) (hq : p ∣ x.1) (hr : p ∣ y.1)
    (ha : x.2.Coprime x.1) (hb : y.2.Coprime y.1) : (banned p x y).card ≤ 2 :=
  (card_union_le _ _).trans (Nat.add_le_add (one_hole hp hq ha) (one_hole hp hr hb))

lemma nonres_phase (p n : ℕ) (hp : 0 < p) (hn : ¬p∣n) :
    (∑ k ∈ range p, e ((k:ℝ)/p*n)) = 0 := by
  have h : 0 < n%p := Nat.pos_of_ne_zero fun z => hn (Nat.dvd_of_mod_eq_zero z)
  rw [← sum_e_div_prime_eq_zero hp h (Nat.mod_lt n hp)]
  refine sum_congr rfl fun k _ => ?_
  rw [← e_add_int ((↑(n%p:ℕ):ℝ)*k/p) (↑(k*(n/p):ℕ))]
  congr 1
  have v : (↑(n%p:ℕ):ℝ)+(p:ℝ)*↑(n/p:ℕ)=n := by exact_mod_cast Nat.mod_add_div n p
  simp only [Int.cast_natCast,Nat.cast_mul]
  field_simp
  linear_combination -(k:ℝ)*v

lemma translate_phase (p i j : ℕ) (a b : ℝ) (hp : 0 < p) (hn : ¬p∣i+j) :
    (∑ k ∈ range p, e ((a+(k:ℝ)/p)*i)*e ((b+(k:ℝ)/p)*j)) = 0 := by
  have u (k : ℕ) : e ((a+(k:ℝ)/p)*i)*e ((b+(k:ℝ)/p)*j) =
       e (a*i+b*j)*e ((k:ℝ)/p*↑(i+j:ℕ)) := by
    rw [← e_add,← e_add,Nat.cast_add];ring_nf
  simp_rw [u]
  rw [← mul_sum,nonres_phase p (i+j) hp hn,mul_zero]

lemma offset_nonres (p i j h s t : ℕ) (hv : 4*h ≤ (i+j)%p) (hi : 2*h ≤ i)
    (hj : 2*h ≤ j) (hs : s < 2*h) (ht : t < 2*h) : ¬ p ∣ (i-s)+(j-t) := by
  intro d
  have m : i+j = (i-s+(j-t))+(s+t) := by omega
  rw [m,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,zero_add,Nat.mod_mod] at hv
  have := Nat.mod_le (s+t) p
  omega
end
end BlueMobius
#print axioms BlueMobius.two_holes
#print axioms BlueMobius.translate_phase