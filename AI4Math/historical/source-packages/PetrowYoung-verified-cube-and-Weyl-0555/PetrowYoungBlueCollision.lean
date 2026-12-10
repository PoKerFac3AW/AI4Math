import PetrowYoungBlueAmplify
import Mathlib.RingTheory.Coprime.Lemmas

open Finset Function
open scoped Classical
set_option maxHeartbeats 700000
namespace PetrowYoungCollision
noncomputable section

/-- Nonnegative version of the determinant ai−bj, translated by bH. -/
def det (H a b : ℕ) (z : Fin H × Fin H) : ℕ :=
  a*z.1.val + b*(H-z.2.val)

private lemma recover {x y q:ℕ} (hm : x%q=y%q) (hd : x/q=y/q) : x=y := by
  calc
    x = x%q + q*(x/q) := (Nat.mod_add_div x q).symm
    _ = y%q + q*(y/q) := by rw [hm, hd]
    _ = y := Nat.mod_add_div y q

/-- Uniform in interval shift c. For fixed coprime reduced multipliers b≤a,
a congruent determinant takes at most three actual values; each such value has
at most floor(H/a)+1 representations in two length-H intervals. -/
theorem reduced_pair_count {H q a b : ℕ} (hq : 0<q) (ha : 0<a) (hb : b≤a)
    (hcop : a.Coprime b) (hsize : a*H≤q) (c:ℕ) :
    (univ.filter fun z : Fin H × Fin H => det H a b z % q = c).card ≤ 3*(H/a+1) := by
  classical
  let S := univ.filter fun z : Fin H × Fin H => det H a b z % q = c
  have hd (z : Fin H × Fin H) : det H a b z / q < 3 := by
    apply (Nat.div_lt_iff_lt_mul hq).2
    dsimp [det]
    have h₁ := Nat.mul_le_mul_left a z.1.isLt.le
    have h₂ := (Nat.mul_le_mul hb (Nat.sub_le H z.2.val))
    omega
  let code (z:S) : Fin 3 × Fin (H/a+1) :=
    (⟨det H a b z.1 / q, hd _⟩,
     ⟨z.1.2.val / a,Nat.lt_succ_of_le (Nat.div_le_div_right z.1.2.isLt.le)⟩)
  have hi : Injective code := by
    intro s t h
    have hq' : det H a b s.val / q = det H a b t.val / q :=
      congrArg (fun v : Fin 3 × Fin (H/a+1) => v.1.val) h
    have hj' : s.val.2.val/a = t.val.2.val/a :=
      congrArg (fun v : Fin 3 × Fin (H/a+1) => v.2.val) h
    have he := recover ((mem_filter.mp s.prop).2.trans (mem_filter.mp t.prop).2.symm) hq'
    dsimp [det] at he
    have hs := s.val.2.isLt.le
    have ht := t.val.2.isLt.le
    zify [hs,ht] at he
    have hdvd : (a:ℤ) ∣ (b:ℤ)*((t.val.2.val:ℤ)-(s.val.2.val:ℤ)) := by
      refine ⟨(t.val.1.val:ℤ)-(s.val.1.val:ℤ),?_⟩
      linear_combination he
    have hmod := Nat.modEq_iff_dvd.mpr (hcop.isCoprime.dvd_of_dvd_mul_left hdvd)
    have hj := recover hmod hj'
    have hij : (s.val.1.val:ℤ) = (t.val.1.val:ℤ) := by
      rw [hj] at he
      nlinarith only [he, (show (0:ℤ)<a by exact_mod_cast ha)]
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by exact_mod_cast hij)) (Fin.ext hj)
  have hn := Fintype.card_le_of_injective code hi
  rw [Fintype.card_coe] at hn
  simpa only [Fintype.card_prod,Fintype.card_fin] using hn


/-- Collision count for two (not necessarily coprime) integer multipliers and
an arbitrary interval origin in Z/q.  Only the larger multiplier needs to be
a unit modulo q; its common divisor with the other multiplier is cancelled. -/
theorem pair_count {H q a b : ℕ} [NeZero q] (ha : 0<a) (hb : b≤a)
    (hunit : a.Coprime q) (hsize : a*H≤q) (N : ZMod q) :
    (univ.filter fun z : Fin H × Fin H =>
        (a:ZMod q)*(N+z.1.val)=(b:ZMod q)*(N+z.2.val)).card ≤
      3*(H/(a/a.gcd b)+1) := by
  classical
  let d := a.gcd b
  let A := a/d
  let D := b/d
  have hd : 0<d := Nat.gcd_pos_of_pos_left b ha
  have hda : d∣a := Nat.gcd_dvd_left a b
  have hdb : d∣b := Nat.gcd_dvd_right a b
  have haa : d*A = a := Nat.mul_div_cancel' hda
  have hbb : d*D = b := Nat.mul_div_cancel' hdb
  have hu := (ZMod.isUnit_iff_coprime d q).2 (hunit.of_dvd_left hda)
  have hA : 0<A := Nat.div_pos (Nat.le_of_dvd ha hda) hd
  have hD : D≤A := Nat.div_le_div_right hb
  have hAD : A.Coprime D := Nat.coprime_div_gcd_div_gcd hd
  have hAH : A*H≤q := (Nat.mul_le_mul_right H (Nat.div_le_self _ _)).trans hsize
  let c : ZMod q := (D:ZMod q)*H + ((D:ZMod q)-A)*N
  apply le_trans (Finset.card_le_card (t:= univ.filter fun z => det H A D z % q = c.val) ?_)
    (reduced_pair_count (NeZero.pos q) hA hD hAD hAH c.val)
  intro z hz
  have hraw := (Finset.mem_filter.mp hz).2
  have hred : (A:ZMod q)*(N+z.1.val)=(D:ZMod q)*(N+z.2.val) := by
    apply hu.mul_left_cancel
    simpa only [← mul_assoc,← Nat.cast_mul,haa,hbb] using hraw
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  dsimp [det,c]
  push_cast [Nat.cast_sub z.2.isLt.le]
  linear_combination hred


/-- Fixing the common divisor d, at most a/d choices of the other multiplier
remain; the factor a/d precisely cancels the denominator of the per-pair
bound on summing the row. -/
theorem gcd_row {H a : ℕ} (ha : 0<a) :
    ∑ b ∈ Icc 1 a, (H/(a/a.gcd b)+1) ≤ a.divisors.card*(H+a) := by
  classical
  have maps (b) (_ : b ∈ Icc 1 a) : a.gcd b ∈ a.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,ha.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to' maps (fun d => H/(a/d)+1)]
  calc
    _ ≤ ∑ _d ∈ a.divisors, (H+a) := by
      apply sum_le_sum
      intro d hd
      let S := (Icc 1 a).filter fun b => a.gcd b=d
      have dvd (b:ℕ) (hb : b∈S) : d ∣ b := by
        rw [← (mem_filter.mp hb).2]
        exact Nat.gcd_dvd_right _ _
      have d0 := Nat.pos_of_mem_divisors hd
      have hs : S.image (fun b => b/d) ⊆ Icc 1 (a/d) := by
        intro v hv
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
        have hba := mem_Icc.mp (mem_filter.mp hb).1
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hba.1 (dvd b hb)) d0,
          Nat.div_le_div_right hba.2⟩
      have hinj : Set.InjOn (fun b => b/d) S := by
        intro b hb c hc e
        have he := congrArg (fun n => d*n) e
        simpa [Nat.mul_div_cancel' (dvd b hb),Nat.mul_div_cancel' (dvd c hc)] using he
      have hc := card_le_card hs
      rw [card_image_iff.mpr hinj,Nat.card_Icc] at hc
      have hc' : S.card ≤ a/d := by simpa only [Nat.add_sub_cancel] using hc
      change (∑ _b ∈ S, (H/(a/d)+1)) ≤ H+a
      rw [sum_const,smul_eq_mul]
      calc
        _ ≤ (a/d)*(H/(a/d)+1) := Nat.mul_le_mul_right _ hc'
        _ = (a/d)*(H/(a/d))+(a/d) := by ring
        _ ≤ H+a := Nat.add_le_add (Nat.mul_div_le ..) (Nat.div_le_self ..)
    _ = _ := by simp


def pairMass {H q : ℕ} [NeZero q] (a b:ℕ) (N : ZMod q) : ℕ :=
  (univ.filter fun z : Fin H × Fin H =>
    (a:ZMod q)*(N+z.1.val)=(b:ZMod q)*(N+z.2.val)).card

private lemma pairMass_swap {H q : ℕ} [NeZero q] (a b:ℕ) (N : ZMod q) :
    pairMass (H:=H) a b N = pairMass (H:=H) b a N := by
  classical
  simp only [pairMass,Finset.card_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [eq_comm]

/-- The total collision count is controlled by a single summed divisor
function, uniformly in the interval shift and for any set of unit multipliers. -/
theorem aggregate_pairs {H q A : ℕ} [NeZero q] (U : Finset ℕ) (N : ZMod q)
    (hU : U ⊆ Icc 1 A) (hu : ∀ a∈U, a.Coprime q) (hsize : A*H≤q) :
    (∑ a ∈ U, ∑ b ∈ U, pairMass (H:=H) a b N) ≤
      6*(H+A)*(∑ a ∈ U, a.divisors.card) := by
  classical
  let f (a b : ℕ) := if b≤a then pairMass (H:=H) a b N else 0
  have row (a) (ha:a∈U) : ∑ b ∈ U, f a b ≤ 3*(H+A)*a.divisors.card := by
    have ha' := mem_Icc.mp (hU ha)
    have subset : U.filter (fun b => b≤a) ⊆ Icc 1 a := fun b hb =>
      mem_Icc.mpr ⟨(mem_Icc.mp (hU (mem_filter.mp hb).1)).1,(mem_filter.mp hb).2⟩
    calc
      _ = ∑ b ∈ U.filter (fun b => b≤a), pairMass (H:=H) a b N := by
        simp [f,Finset.sum_filter]
      _ ≤ ∑ b ∈ U.filter (fun b => b≤a), 3*(H/(a/a.gcd b)+1) := by
        apply sum_le_sum
        intro b hb
        exact pair_count ha'.1 (mem_filter.mp hb).2 (hu a ha)
          ((Nat.mul_le_mul_right H ha'.2).trans hsize) N
      _ ≤ ∑ b ∈ Icc 1 a, 3*(H/(a/a.gcd b)+1) := sum_le_sum_of_subset_of_nonneg subset (by simp)
      _ = 3*∑ b ∈ Icc 1 a, (H/(a/a.gcd b)+1) := (mul_sum ..).symm
      _ ≤ 3*(a.divisors.card*(H+a)) := Nat.mul_le_mul_left _ (gcd_row ha'.1)
      _ ≤ _ := by rw [mul_comm a.divisors.card,mul_assoc];gcongr; exact ha'.2
  have hh (a b) : pairMass (H:=H) a b N ≤ f a b + f b a := by
    by_cases h : b≤a
    · exact (show pairMass (H:=H) a b N = f a b by simp [f,h]).le.trans (Nat.le_add_right ..)
    · have h' : a≤b := by omega
      simp [f,h,h',pairMass_swap (H:=H) a b N]
  have hrow := sum_le_sum row
  calc
    _ ≤ ∑ a ∈ U, ∑ b ∈ U, (f a b + f b a) := sum_le_sum fun a _ => sum_le_sum fun b _ => hh a b
    _ = (∑ a ∈ U, ∑ b ∈ U, f a b) + (∑ a ∈ U, ∑ b ∈ U, f a b) := by
      simp_rw [sum_add_distrib]
      congr 1
      rw [sum_comm]
    _ ≤ (∑ a ∈ U, 3*(H+A)*a.divisors.card) + (∑ a ∈ U, 3*(H+A)*a.divisors.card) :=
      Nat.add_le_add hrow hrow
    _ = _ := by rw [← mul_sum];ring


open PetrowYoungAmplification

private theorem mult_energy_identity {T X : Type*} [Fintype X] [DecidableEq X] (s : Finset T) (φ:T→X) :
    (∑ x, (mult s φ x)^2) =
    ∑ t ∈ s, ∑ u ∈ s, if φ u=φ t then 1 else 0 := by
  classical
  calc
    _ = ∑ x, ∑ _t ∈ s.filter (fun t => φ t=x), mult s φ x := by
      apply sum_congr rfl
      intro x _
      simp [mult,sq]
    _ = ∑ t ∈ s, mult s φ (φ t) := Finset.sum_fiberwise_of_maps_to'
      (fun _ _ => Finset.mem_univ _) _
    _ = _ := by simp only [mult,Finset.card_filter]

private theorem ratio_eq {q:ℕ} (a b x y:ZMod q) (ha : IsUnit a) (hb:IsUnit b) :
    a⁻¹*x=b⁻¹*y ↔ b*x=a*y := by
  have h₁ : (a*b)*(a⁻¹*x)=b*x := by
    calc
      _ = (a*a⁻¹)*(b*x) := by ring
      _ = _ := by rw [a.mul_inv_of_unit ha,one_mul]
  have h₂ : (a*b)*(b⁻¹*y)=a*y := by
    calc
      _ = (b*b⁻¹)*(a*y) := by ring
      _ = _ := by rw [b.mul_inv_of_unit hb,one_mul]
  rw [←h₁,←h₂,(ha.mul hb).mul_right_inj]

/-- The full Burgess multiplicity bound, for an arbitrary shifted interval and
an arbitrary set of unit multipliers up to A, for AH≤q. -/
theorem interval_energy {H q A:ℕ} [NeZero q] (U : Finset ℕ) (N : ZMod q)
    (hU : U ⊆ Icc 1 A) (hu : ∀ a∈U, a.Coprime q) (hsize : A*H≤q) :
    (∑ x : ZMod q, (mult (U ×ˢ (univ : Finset (Fin H)))
       (fun t : ℕ × Fin H => (t.1:ZMod q)⁻¹*(N+t.2.val)) x)^2) ≤
       6*(H+A)*(∑ a ∈ U, a.divisors.card) := by
  classical
  rw [mult_energy_identity]
  simp_rw [sum_product]
  apply le_trans ?_ (aggregate_pairs (H:=H) U N hU hu hsize)
  apply le_of_eq
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [pairMass_swap (H:=H) a b]
  unfold pairMass
  rw [card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have he := ratio_eq (b:ZMod q) (a:ZMod q) (N+j.val) (N+i.val)
    ((ZMod.isUnit_iff_coprime b q).2 (hu b hb)) ((ZMod.isUnit_iff_coprime a q).2 (hu a ha))
  simp only [he, eq_comm]


open PetrowYoungMoment
/-- Explicit averaged interval estimate modulo a prime square. All arithmetic
collision budgets on the right have been discharged.  No assumption on N. -/
theorem shifted_square_interval {H p A B r:ℕ} [Fact p.Prime] [NeZero (p^2)]
    (U : Finset ℕ) (N : ZMod (p^2)) (hr : 0<r) (hB : B≤p)
    (hU : U ⊆ Icc 1 A) (hu : ∀ a∈U, a.Coprime (p^2)) (hsize : A*H≤p^2)
    (χ : DirichletCharacter ℂ (p^2)) (hc : χ.IsPrimitive) :
    ‖∑ a ∈ U, ∑ i : Fin H, ∑ j : Fin B, χ ((N+(i.val:ZMod (p^2)))-(a:ZMod (p^2))*shift (p:=p) j)‖^(2*r) ≤
    ((U.card:ℝ)*H)^(2*(r-1)) *
    (6*(H+A : ℕ)*(∑ a∈U, a.divisors.card) : ℕ) *
    ((B:ℝ)^(2*r)*(4*r*p) + ((r:ℝ)^(2*r)*(B:ℝ)^r)*(p:ℝ)^2) := by
  classical
  let s := U ×ˢ (univ:Finset (Fin H))
  let φ (t:ℕ × Fin H) : ZMod (p^2) := (t.1:ZMod (p^2))⁻¹*(N+t.2.val)
  let F (x:ZMod (p^2)) : ℝ := ‖∑ j : Fin B, χ (x-shift (p:=p) j)‖
  let Y (t:ℕ × Fin H) := ∑ j : Fin B, χ (N+t.2.val-(t.1:ZMod (p^2))*shift (p:=p) j)
  have hF (x) : 0≤ F x := norm_nonneg _
  have hs : ‖∑ t ∈ s, Y t‖ ≤ ∑ t ∈ s, F (φ t) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro t ht
    have hu' := (ZMod.isUnit_iff_coprime t.1 (p^2)).2 <| hu _ (mem_product.mp ht).1
    have he : Y t = χ (t.1:ZMod (p^2))*∑ j : Fin B, χ (φ t-shift (p:=p) j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← map_mul]
      dsimp [φ]
      rw [mul_sub,← mul_assoc,ZMod.mul_inv_of_unit _ hu',one_mul]
    rw [he,norm_mul]
    obtain ⟨u,huu⟩ := hu'
    rw [← huu,χ.unit_norm_eq_one,one_mul]
  have hE : ∑ x, (mult s φ x:ℝ)^2 ≤ (6*(H+A)*(∑ a∈U, a.divisors.card):ℕ) := by
    exact_mod_cast interval_energy U N hU hu hsize
  have hM := complete_short_shift_moment hr hB χ hc
  have ht := (pow_le_pow_left₀ (norm_nonneg _) hs (2*r)).trans (weighted_amplify s φ F hF hr)
  have hs' : (s.card:ℝ)=(U.card:ℝ)*H := by simp [s,card_product]
  rw [hs'] at ht
  have w0 : 0 ≤ ((U.card:ℝ)*H)^(2*(r-1)) := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  have e0 : (0:ℝ) ≤ ((6*(H+A)*(∑ a∈U, a.divisors.card):ℕ):ℝ) := Nat.cast_nonneg _
  have mom0 : 0 ≤ ∑ x, F x ^ (2*r) := Finset.sum_nonneg fun x _ => pow_nonneg (hF x) _
  have hS := mul_le_mul (mul_le_mul_of_nonneg_left hE w0) hM mom0 (mul_nonneg w0 e0)
  simpa only [s,Y,sum_product] using ht.trans hS

end
end PetrowYoungCollision

#print axioms PetrowYoungCollision.reduced_pair_count


#print axioms PetrowYoungCollision.pair_count

#print axioms PetrowYoungCollision.gcd_row

#print axioms PetrowYoungCollision.aggregate_pairs

#print axioms PetrowYoungCollision.interval_energy

#print axioms PetrowYoungCollision.shifted_square_interval
