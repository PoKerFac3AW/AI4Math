import BlueSignedAtom
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

lemma packed_card {ι : Type*} (s : Finset ι) (x : ι → ℝ) (a b : ℝ)
    (ha : ∀ i ∈ s, a ≤ x i) (hb : ∀ i ∈ s, x i ≤ b)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i-x j|)
    (hn : s.Nonempty) : (s.card:ℝ) ≤ b-a+1 := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    obtain ⟨i,hi,hm⟩ := exists_min_image s x hn
    have h := ha i hi
    have k := hb i hi
    have c := card_erase_add_one hi
    have e : ((s.erase i).card:ℝ)+1=s.card := by exact_mod_cast c
    by_cases t : (s.erase i).Nonempty
    · have u := ih (s.erase i) (erase_ssubset hi) (a+1) (by
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        have g := hs j hj i hi hne
        rw [abs_of_nonneg (sub_nonneg.mpr (hm j hj))] at g
        linarith) (fun j hj => hb j (mem_of_mem_erase hj)) (fun j hj k hk =>
          hs j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)) t
      linarith
    · rw [not_nonempty_iff_eq_empty.mp t,card_empty,Nat.cast_zero] at e
      linarith

def nearWing (N : ℕ) (p r : ℕ × ℕ) : Prop :=
  r.1 ≤ 2*p.1 ∧ distToInt (fareyFraction r - fareyFraction p)*(p.1:ℝ)^2 ≤
    1 + Real.log N * p.1/N

open scoped Classical in
theorem degree (N : ℕ) (p : ℕ × ℕ) (hp : p ∈ fareyPairs N) :
    (((fareyPairs N).filter (nearWing N p)).card:ℝ) ≤ 9+8*Real.log N * p.1/N := by
  let q := (p.1:ℝ)
  have z := mem_Icc.mp (farey_denominator_mem hp)
  have hq : 0 < q := by unfold q; exact_mod_cast (show 0 < p.1 by omega)
  let f := fun r => fareyFraction r - fareyFraction p
  let x := fun r => 4*q^2*(f r - (round (f r):ℝ))
  let s := (fareyPairs N).filter (nearWing N p)
  let R := 4*(1 + Real.log N * q/N)
  have bound (r) (hr : r ∈ s) : |x r| ≤ R := by
    unfold x
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4*q^2)]
    change 4*q^2 * distToInt (fareyFraction r-fareyFraction p) ≤ _
    have w := (mem_filter.mp hr).2.2
    unfold R q;linarith
  have sep (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hne : i ≠ j) : 1 ≤ |x i-x j| := by
    obtain ⟨ai,bi⟩ := mem_filter.mp hi
    obtain ⟨aj,bj⟩ := mem_filter.mp hj
    have si : (i.1:ℝ) ≤ 2*q := by unfold q; exact_mod_cast bi.1
    have sj : (j.1:ℝ) ≤ 2*q := by unfold q; exact_mod_cast bj.1
    have yi := (mem_Icc.mp (farey_denominator_mem ai)).1
    have yj := (mem_Icc.mp (farey_denominator_mem aj)).1
    have a := (farey_pair_spacing ai aj hne).trans
      (distToInt_le_abs_sub _ (round (f i) - round (f j)))
    have b : (4*q^2)⁻¹ ≤ ((i.1:ℝ)*j.1)⁻¹ := by
      rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have u := mul_le_mul si sj (Nat.cast_nonneg _) (by positivity)
      linarith
    have e : x i-x j = 4*q^2*((fareyFraction i - fareyFraction j) -
        (↑(round (f i)-round (f j):ℤ):ℝ)) := by unfold x f;push_cast;ring
    rw [e,abs_mul,abs_of_pos (by positivity : 0 < 4*q^2)]
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < 4*q^2)).mp (b.trans a)
  have hn : 0 < N := by omega
  have yl := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
  by_cases t : s.Nonempty
  · have g := packed_card s x (-R) R (fun i hi => (abs_le.mp (bound i hi)).1)
      (fun i hi => (abs_le.mp (bound i hi)).2) sep t
    apply g.trans
    unfold R q;exact le_of_eq (by ring)
  · change (s.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp t,card_empty,Nat.cast_zero]
    positivity
end
end BlueMobius
#print axioms BlueMobius.degree