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
    exact c.trans ⟨And.left,fun t => ⟨t,gcd⟩⟩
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
  generalize n/p = z at *
  push_cast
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


def slide (p k : ℕ) (x : Fr) : Fr :=
  (x.1, (x.2+(x.1/p)*k)%x.1)

def wraps (p k : ℕ) (x : Fr) : ℤ := ((x.2+(x.1/p)*k)/x.1 : ℕ)

lemma slide_angle (p k : ℕ) (x : Fr) (hp : 0 < p) (hx : 0 < x.1) (hd : p ∣ x.1) :
    fareyFraction x + (k:ℝ)/p = fareyFraction (slide p k x) + (wraps p k x : ℝ) := by
  let a := x.2+(x.1/p)*k
  have h : (↑(a%x.1:ℕ):ℝ) + x.1*(wraps p k x:ℝ) = x.2+(↑(x.1/p:ℕ):ℝ)*k := by
    unfold wraps
    rw [Int.cast_natCast]
    exact_mod_cast Nat.mod_add_div a x.1
  have m : (p:ℝ)*(↑(x.1/p:ℕ):ℝ) = x.1 := by exact_mod_cast Nat.mul_div_cancel' hd
  change (x.2:ℝ)/x.1 + (k:ℝ)/p = (↑(a%x.1:ℕ):ℝ)/x.1 + (wraps p k x:ℝ)
  field_simp
  linear_combination -(p:ℝ)*h - (k:ℝ)*m

lemma slide_phase (p k n : ℕ) (x : Fr) (hp : 0 < p) (hx : 0 < x.1) (hd : p ∣ x.1) :
    e (fareyFraction (slide p k x)*n) = e ((fareyFraction x+(k:ℝ)/p)*n) := by
  rw [slide_angle p k x hp hx hd,add_mul,← e_add_int (fareyFraction (slide p k x)*n)
    (wraps p k x * (n:ℤ))]
  simp

lemma guard_slide (p k N : ℕ) (x y : Fr) (hp : 0 < p)
    (hx : 0 < x.1) (hy : 0 < y.1) (ha : p ∣ x.1) (hb : p ∣ y.1) :
    localEdge N (slide p k x) (slide p k y) ↔ localEdge N x y := by
  have trans (u v : Fr) (hu : 0 < u.1) (hv : 0 < v.1) (ha : p ∣ u.1) (hb : p ∣ v.1) :
      nearWing N (slide p k u) (slide p k v) ↔ nearWing N u v := by
    have e : fareyFraction (slide p k v) - fareyFraction (slide p k u) =
        fareyFraction v - fareyFraction u + (↑(wraps p k u - wraps p k v : ℤ) : ℝ) := by
      rw [Int.cast_sub]
      linarith [slide_angle p k u hp hu ha,slide_angle p k v hp hv hb]
    unfold nearWing
    rw [e,distToInt_add_intCast];rfl
  unfold localEdge
  rw [trans x y hx hy ha hb,trans y x hy hx hb ha]

lemma wave_slide (N X h i p k : ℕ) (x : Fr) (hp : 0 < p)
    (hx : 0 < x.1) (hd : p ∣ x.1) (hh : 2*h ≤ X) (hi : X < i) :
    waveC N X h i (slide p k x) = trueCoeff N x.1 *
      ∑ d ∈ range h, (e ((fareyFraction x+(k:ℝ)/p)*↑(i-d:ℕ)) -
         e ((fareyFraction x+(k:ℝ)/p)*↑(i-h-d:ℕ))) := by
  rw [waveC,ite_eq_left hi,amp,mul_assoc,phasor _ h i (by omega)]
  simp_rw [slide_phase p k _ x hp hx hd]
  rfl

lemma phase_block (p i j h : ℕ) (a b : ℝ) (hp : 0 < p) (hv : 4*h ≤ (i+j)%p)
    (hi : 2*h ≤ i) (hj : 2*h ≤ j) :
    (∑ k ∈ range p, (∑ d ∈ range h, (e ((a+(k:ℝ)/p)*↑(i-d:ℕ)) -
         e ((a+(k:ℝ)/p)*↑(i-h-d:ℕ)))) *
       (∑ d ∈ range h, (e ((b+(k:ℝ)/p)*↑(j-d:ℕ)) -
         e ((b+(k:ℝ)/p)*↑(j-h-d:ℕ))))) = 0 := by
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun d hd => ?_
  rw [sum_comm]
  refine sum_eq_zero fun t ht => ?_
  have da := mem_range.mp hd
  have db := mem_range.mp ht
  have w (u v : ℕ) (hu : u < 2*h) (hw : v < 2*h) :=
    translate_phase p (i-u) (j-v) a b hp (offset_nonres p i j h u v hv hi hj hu hw)
  simp only [sub_mul,mul_sub,sum_sub_distrib,Nat.sub_sub]
  rw [w d t (by omega) (by omega),w d (h+t) (by omega) (by omega),
      w (h+d) t (by omega) (by omega),w (h+d) (h+t) (by omega) (by omega)]
  ring

theorem complete_slide (N X M h p : ℕ) (x y : Fr) (hp : 0 < p)
    (hx : 0 < x.1) (hy : 0 < y.1) (ha : p ∣ x.1) (hb : p ∣ y.1)
    (hh : 2*h ≤ X) (hv : 4*h ≤ M%p) :
    (∑ k ∈ range p, cell N X M h (slide p k x) (slide p k y)) = 0 := by
  unfold cell
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  by_cases e : X < i
  · by_cases f : X < M-i
    · have g := mem_range.mp hi
      have v : 4*h ≤ (i+(M-i))%p := by rw [show i+(M-i)=M by omega];exact hv
      rw [← Complex.re_sum]
      simp_rw [wave_slide N X h i p _ x hp hx ha hh e,wave_slide N X h (M-i) p _ y hp hy hb hh f,
        mul_mul_mul_comm (trueCoeff N x.1) _ (trueCoeff N y.1),← mul_sum]
      rw [phase_block p i (M-i) h _ _ hp v (by omega) (by omega),mul_zero,Complex.zero_re]
    · simp [waveC,f]
  · simp [waveC,e]
end
end BlueMobius
#print axioms BlueMobius.complete_slide
#print axioms BlueMobius.two_holes

open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

lemma slide_inj (p : ℕ) (x : Fr) (hp : 0 < p) (hx : 0 < x.1) (ha : p ∣ x.1) :
    Set.InjOn (fun k => slide p k x) (range p : Finset ℕ) := by
  intro i hi j hj e
  have f : x.2+x.1/p*i ≡ x.2+x.1/p*j [MOD x.1] := congrArg Prod.snd e
  have v := Nat.ModEq.add_left_cancel' x.2 f
  have z := Nat.div_pos (Nat.le_of_dvd hx ha) hp
  have d : x.1/p*i ≡ x.1/p*j [MOD (x.1/p)*p] := by rw [Nat.div_mul_cancel ha];exact v
  exact (Nat.ModEq.mul_left_cancel' z.ne' d).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)

lemma slide_frs (p k : ℕ) (x : Fr) (hx : 0 < x.1) :
    slide p k x ∈ frs x.1 ↔ (x.2+x.1/p*k).Coprime x.1 := by
  have c (n : ℕ) : (n%x.1).Coprime x.1 ↔ n.Coprime x.1 := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec x.1 n,Nat.gcd_comm]
  simp [slide,frs,Nat.mod_lt _ hx,c]

lemma slide_distant (J p k : ℕ) (x y : Fr) (hp : 0 < p)
    (hx : 0 < x.1) (hy : 0 < y.1) (ha : p ∣ x.1) (hb : p ∣ y.1) :
    distant J (slide p k x) (slide p k y) ↔ distant J x y := by
  have f : gapC (slide p k x) (slide p k y) =
        gapC x y + (↑(wraps p k y - wraps p k x : ℤ) : ℝ) := by
    rw [Int.cast_sub]
    unfold gapC
    linarith [slide_angle p k x hp hx ha,slide_angle p k y hp hy hb]
  unfold distant
  rw [f,e_add_int]

def coOrbit (p : ℕ) (x y : Fr) :=
  (range p).filter (fun k => slide p k x ∈ frs x.1 ∧ slide p k y ∈ frs y.1)

lemma coOrbit_eq (p : ℕ) (x y : Fr) (hx : 0 < x.1) (hy : 0 < y.1) :
    coOrbit p x y = range p \ banned p x y := by
  ext k
  simp only [coOrbit,banned,holes,mem_filter,mem_sdiff,mem_union,slide_frs p k x hx,slide_frs p k y hy]
  tauto

lemma banned_sub (p : ℕ) (x y : Fr) : banned p x y ⊆ range p :=
  union_subset (filter_subset _ _) (filter_subset _ _)

theorem coOrbit_cancel (N X M h J l p : ℕ) (x y : Fr) (hp : 0 < p)
    (hx : 0 < x.1) (hy : 0 < y.1) (ha : p ∣ x.1) (hb : p ∣ y.1)
    (hh : 2*h ≤ X) (hv : 4*h ≤ M%p) :
    (∑ k ∈ coOrbit p x y, smoothX J (fun Y => cell N Y M h (slide p k x) (slide p k y)) l X) =
    -(∑ k ∈ banned p x y, smoothX J (fun Y => cell N Y M h (slide p k x) (slide p k y)) l X) := by
  rw [coOrbit_eq p x y hx hy,← add_eq_zero_iff_eq_neg,sum_sdiff (banned_sub p x y)]
  rw [← smooth_sum J l X (range p) (fun k Y => cell N Y M h (slide p k x) (slide p k y))]
  induction l generalizing X with
  | zero => exact complete_slide N X M h p x y hp hx hy ha hb hh hv
  | succ l ih =>
    rw [smoothX]
    rw [sum_eq_zero (fun t _ => ih (X+t) (by omega)),zero_div]

theorem joint_nonres (N h p : ℕ) (hv : 6*h ≤ N%p) :
    4*h ≤ N%p ∧ 4*h ≤ (N-h)%p ∧ 4*h ≤ (N-2*h)%p := by
  have t (d : ℕ) (hd : d ≤ 2*h) : 4*h ≤ (N-d)%p := by
    have r : d ≤ N := by have := Nat.mod_le N p;omega
    have e : N%p ≤ (N-d)%p+d := by
      calc
        _ = (N-d+d)%p := by rw [Nat.sub_add_cancel r]
        _ = ((N-d)%p+d%p)%p := Nat.add_mod _ _ _
        _ ≤ _ := (Nat.mod_le _ _).trans (Nat.add_le_add_left (Nat.mod_le d p) _)
    omega
  exact ⟨by omega,t h (by omega),t (2*h) le_rfl⟩
end
end BlueMobius
#print axioms BlueMobius.coOrbit_cancel
#print axioms BlueMobius.slide_inj
#print axioms BlueMobius.slide_distant
#print axioms BlueMobius.guard_slide
#print axioms BlueMobius.joint_nonres