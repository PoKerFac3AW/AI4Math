import RoughFifthBlueOuterResidue
import RoughFifthBlueExceptionalColumn

open Finset Filter
namespace RoughFifthSwitch

private theorem box_arithmetic {N : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N)) :
    t.2.2.Prime ∧ (t.1*t.2.1).Coprime N ∧ product t < N ∧
      product t + reflected N t = N ∧ 3 * product t < 2*N := by
  classical
  obtain ⟨hm,_,_,_,hc,_,hi⟩ := mem_filter.mp ht
  have hw := (mem_filter.mp (mem_product.mp (mem_product.mp hm).2).2).2
  change 3*(t.1*t.2.1)*t.2.2 < 2*N at hi
  have h : 3*product t < 2*N := by simpa only [product,mul_assoc] using hi
  exact ⟨hw,hc,by omega,Nat.add_sub_of_le (by omega),h⟩

/-- On an actual large-prime incidence both coefficient pairs are primitive.
In particular the local factors separate even when the cofactor is composite. -/
theorem blue_outer_line_primitive {N r : ℕ} (hN : 3^12 ≤ N) {t : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hd : r ∣ reflected N t) (hl : 2*t.2.2 ≤ r) :
    let a := t.1*t.2.1
    let m := reflected N t/r
    a*t.2.2 + m*r = N ∧ a.Coprime m ∧ (a*m).Coprime N ∧
      singularFactor (a*m*N) = singularFactor (a*N) * singularFactor m := by
  let a := t.1*t.2.1
  let w := t.2.2
  let m := reflected N t/r
  obtain ⟨hw,hcop,hp,he,_⟩ := box_arithmetic ht
  have hm : m*r = reflected N t := Nat.div_mul_cancel hd
  have hline : a*w+m*r=N := by rw [hm]; exact he
  have hm₀ : 0 < m := Nat.pos_of_mul_pos_right (show 0 < m*r by rw [hm]; exact Nat.sub_pos_of_lt hp)
  have hmw : m < w := by
    by_contra! h
    have hh : w*w ≤ m*r := Nat.mul_le_mul h (by change 2*w ≤ r at hl; omega)
    have hs : N < w*w := by simpa only [pow_two,w] using blue_third_prime_above_sqrt hN ht
    exact hs.not_ge (hh.trans (hm.le.trans (Nat.sub_le ..)))
  have ham : a.Coprime m := Nat.coprime_of_dvd fun p hprime ha hm' => by
    have hdN : p ∣ N := hline ▸ dvd_add (ha.trans (dvd_mul_right a w)) (hm'.trans (dvd_mul_right m r))
    exact Nat.not_coprime_of_dvd_of_dvd hprime.one_lt ha hdN hcop
  have hmN : m.Coprime N := Nat.coprime_of_dvd fun p hprime hpm hpN => by
    have haw : p ∣ a*w := by
      have h := Nat.dvd_sub hpN (hpm.trans (dvd_mul_right m r))
      rwa [← hline,Nat.add_sub_cancel] at h
    rcases hprime.dvd_mul.mp haw with hpa | hpw
    · exact Nat.not_coprime_of_dvd_of_dvd hprime.one_lt hpa hpN hcop
    · have heq := (Nat.prime_dvd_prime_iff_eq hprime hw).mp hpw
      have hp_le : p ≤ m := Nat.le_of_dvd hm₀ hpm
      rw [heq] at hp_le
      exact hmw.not_ge hp_le
  have hall := Nat.coprime_mul_iff_left.mpr ⟨hcop,hmN⟩
  refine ⟨hline,ham,hall,?_⟩
  rw [singularFactor_mul hall,singularFactor_mul ham,singularFactor_mul hcop]
  ring

theorem blue_outer_line_local_roots {N r ℓ : ℕ} (hN : 3^12 ≤ N) {t : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hd : r ∣ reflected N t) (hl : 2*t.2.2 ≤ r)
    (hℓ : ℓ.Prime) :
    let a := t.1*t.2.1
    let m := reflected N t/r
    switchRootCount ℓ a m t.2.2 r = (if ℓ ∣ a*m*N then 1 else 2) := by
  obtain ⟨he,ha,hc,_⟩ := blue_outer_line_primitive hN ht hd hl
  exact switch_bad_classes_card hℓ he ha hc

private theorem line_cut {a w m r N : ℕ} (he : a*w+m*r=N) (hm : 0 < m) :
    2*w ≤ r ↔ (a+2*m)*w ≤ N := by
  rw [← he,add_mul,Nat.add_le_add_iff_left,show 2*m*w=m*(2*w) by ring]
  exact (Nat.mul_le_mul_left_iff hm).symm

/-- For the whole central window the outer cutoff already holds when 4m ≤ a. -/
theorem blue_outer_deep_full_window {N m r : ℕ} {t : Triple}
    (ht : t ∈ switchBox N (blueCut N)) (hm : 0 < m) (hfac : m*r=reflected N t)
    (hdeep : 4*m ≤ t.1*t.2.1) : 2*t.2.2 ≤ r := by
  obtain ⟨_,_,_,he,hi⟩ := box_arithmetic ht
  have h := Nat.mul_le_mul_right t.2.2 hdeep
  change (t.1*t.2.1)*t.2.2+reflected N t = N at he
  change 3*((t.1*t.2.1)*t.2.2) < 2*N at hi
  rw [← hfac] at he
  apply (line_cut he hm).mpr
  rw [add_mul]
  rw [show 4*m*t.2.2 = 4*(m*t.2.2) by ring] at h
  rw [show 2*m*t.2.2 = 2*(m*t.2.2) by ring]
  omega

/-- Cofactor switch on a real original row. The same set of permitted column
primes occurs on both sides and the strict original window stays inside ht. -/
private theorem row_cofactor_switch {N : ℕ} {t : Triple} (ht : t ∈ switchBox N (blueCut N))
    (P : Finset ℕ) (hP : ∀ r ∈ P, Nat.Prime r) (F : ℕ → ℝ) :
    let n := reflected N t
    let a := t.1*t.2.1
    (∑ r ∈ P.filter (fun r => r ∣ n ∧ 2*t.2.2 ≤ r), F r) =
      ∑ m ∈ (Ico 1 a).filter (fun m => m ∣ n ∧ n/m ∈ P ∧ (a+2*m)*t.2.2 ≤ N), F (n/m) := by
  classical
  let n := reflected N t
  let a := t.1*t.2.1
  obtain ⟨_,_,hp,he,_⟩ := box_arithmetic ht
  have hn : 0 < n := Nat.sub_pos_of_lt hp
  have inv (d : ℕ) (hd : d ∣ n) : n/(n/d)=d := Nat.div_div_self hd hn.ne'
  refine sum_bij' (fun r _ => n/r) (fun m _ => n/m) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hrP,hd,hl⟩ := mem_filter.mp hr
    have hpos : 0 < n/r := Nat.div_pos (Nat.le_of_dvd hn hd) (hP r hrP).pos
    have hline : a*t.2.2+(n/r)*r=N := by rw [Nat.div_mul_cancel hd]; exact he
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hpos,(blue_large_outer_residue ht (hP r hrP) hd hl).2.1⟩,
      Nat.div_dvd_of_dvd hd,(by change n/(n/r) ∈ P; rwa [inv r hd]),(line_cut hline hpos).mp hl⟩
  · intro m hm
    obtain ⟨hI,hd,hr,hl⟩ := mem_filter.mp hm
    have hline : a*t.2.2+m*(n/m)=N := by rw [Nat.mul_div_cancel' hd]; exact he
    exact mem_filter.mpr ⟨hr,Nat.div_dvd_of_dvd hd,(line_cut hline (mem_Ico.mp hI).1).mpr hl⟩
  · exact fun r hr => inv r (mem_filter.mp hr).2.1
  · exact fun m hm => inv m (mem_filter.mp hm).2.1
  · exact fun r hr => congrArg F (inv r (mem_filter.mp hr).2.1).symm

/-- Exact (a,m)-grouping for any real row weight, including signed weights
and survivor masks. The inner filter retains the primality of w from S,
the primality of the reconstructed r from P, and the exact moving endpoint. -/
theorem blue_outer_cofactor_sum {N : ℕ} (P : Finset ℕ) (hP : ∀ r ∈ P, Nat.Prime r)
    (S : Finset Triple) (hS : S ⊆ switchBox N (blueCut N)) (F : ℕ → Triple → ℝ) :
    (∑ t ∈ S, ∑ r ∈ P.filter (fun r => r ∣ reflected N t ∧ 2*t.2.2 ≤ r), F r t) =
      ∑ a ∈ S.image (fun t => t.1*t.2.1), ∑ m ∈ Ico 1 a,
        ∑ t ∈ (S.filter (fun t => t.1*t.2.1=a)).filter (fun t =>
          m ∣ reflected N t ∧ reflected N t/m ∈ P ∧ (a+2*m)*t.2.2 ≤ N),
          F (reflected N t/m) t := by
  classical
  let A := fun t : Triple => t.1*t.2.1
  let g := fun t : Triple => ∑ r ∈ P.filter (fun r => r ∣ reflected N t ∧ 2*t.2.2 ≤ r), F r t
  change ∑ t ∈ S, g t = _
  rw [← sum_fiberwise_of_maps_to (t:=S.image A) (fun t ht => mem_image_of_mem A ht) g]
  apply sum_congr rfl
  intro a _
  let U := S.filter (fun t => A t=a)
  let H := fun (m : ℕ) (t : Triple) =>
    m ∣ reflected N t ∧ reflected N t/m ∈ P ∧ (a+2*m)*t.2.2 ≤ N
  calc
    ∑ t ∈ U, g t = ∑ t ∈ U, ∑ m ∈ Ico 1 a,
        if H m t then F (reflected N t/m) t else 0 := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨htS,ha⟩ := mem_filter.mp ht
      change t.1*t.2.1=a at ha
      have hs := row_cofactor_switch (hS htS) P hP (fun r => F r t)
      simpa only [g,H,ha,sum_filter] using hs
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      exact (sum_filter (s:=U) (p:=H m) (f:=fun t => F (reflected N t/m) t)).symm

#print axioms blue_outer_line_primitive
#print axioms blue_outer_line_local_roots
#print axioms blue_outer_deep_full_window
#print axioms blue_outer_cofactor_sum

noncomputable def outerCofactorSign (D m : ℕ) : ℝ := by
  classical
  exact (if ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ D ∧ D < m ∧ m=p*q then 1 else 0) -
    (if D < m ∧ m.Prime then 1 else 0)

/-- On the entire large-r side of any surviving row set, the sign of the
two distinguished classes depends only on m, exactly, before any estimate.
W can be log r/log n, its frozen version, or a rectangle indicator. -/
theorem blue_outer_signed_lines :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, (∀ r ∈ P, Nat.Prime r ∧ reverseLevel N < r) →
      ∀ S ⊆ afterCloseTwoVisible N, ∀ W : ℕ → Triple → ℝ,
      let T := twoVisibleCrossings N (afterCloseTwoVisible N)
      let V := roughNegativeRows N (afterCloseTwoVisible N \ T)
      (∑ t ∈ S, ∑ r ∈ P.filter (fun r => r ∣ reflected N t ∧ 2*t.2.2 ≤ r),
        ((if t ∈ T then (1:ℝ) else 0) - (if t ∈ V then 1 else 0))*W r t) =
      ∑ a ∈ S.image (fun t => t.1*t.2.1), ∑ m ∈ Ico 1 a, outerCofactorSign (reverseLevel N) m *
        ∑ t ∈ (S.filter (fun t => t.1*t.2.1=a)).filter (fun t =>
          m ∣ reflected N t ∧ reflected N t/m ∈ P ∧ (a+2*m)*t.2.2 ≤ N), W (reflected N t/m) t := by
  classical
  have grow : Tendsto reverseLevel atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [blue_cofactor_window_uniform,blue_square_cut_le_small_prime_limit,
    grow.eventually_ge_atTop ((2*1)^12)] with N hb hcut hD P hP S hS W
  have hbox : afterCloseTwoVisible N ⊆ switchBox N (blueCut N) := sdiff_subset.trans (sdiff_subset.trans
    (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))))
  let G := fun (r : ℕ) (t : Triple) => outerCofactorSign (reverseLevel N) (reflected N t/r)*W r t
  calc
    _ = ∑ t ∈ S, ∑ r ∈ P.filter (fun r => r ∣ reflected N t ∧ 2*t.2.2 ≤ r), G r t := by
      apply sum_congr rfl
      intro t ht
      apply sum_congr rfl
      intro r hr
      obtain ⟨hrP,hd,hl⟩ := mem_filter.mp hr
      obtain ⟨hp,hDr⟩ := hP r hrP
      have hbt := hbox (hS ht)
      have hm := (blue_large_outer_residue hbt hp hd hl).2.1
      have hsq := hb 1 hD t hbt
      have hma : reflected N t/r ≤ (reverseLevel N)^2 := by omega
      obtain ⟨hpos,hneg⟩ := blue_small_cofactor_classes (hS ht) hp hDr hd hcut.1 hcut.2 hma
      simp only [G,outerCofactorSign,hpos,hneg]
    _ = _ := by
      rw [blue_outer_cofactor_sum P (fun r hr => (hP r hr).1) S (hS.trans hbox) G]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro m _
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      obtain ⟨htU,hd,_,_⟩ := mem_filter.mp ht
      have htS := (mem_filter.mp htU).1
      have hn : 0 < reflected N t := Nat.sub_pos_of_lt (box_arithmetic (hbox (hS htS))).2.2.1
      simp only [G,Nat.div_div_self hd hn.ne']

#print axioms blue_outer_signed_lines
end RoughFifthSwitch
