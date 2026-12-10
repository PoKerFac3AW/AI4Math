import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

open Polynomial Finset
namespace PetrowYoungLocal
noncomputable section
variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- A square-zero translation makes each nonstationary fiber into an exact
cancelling orbit. A multiplier is tracked explicitly, without any factor estimate. -/
theorem nonstationary_fiber (F : R[X]) (φ : R → ℂ) (hm : ∀ x y, φ (x*y) = φ x * φ y)
    (δ b c : R) (hnil : δ^2 = 0) (hs : δ * F.derivative.eval b = δ*c*F.eval b)
    (ht : φ (1+δ*c) ≠ 1) :
    (∑ x : R, if δ*x=δ*b then φ (F.eval x) else 0) = 0 := by
  classical
  let G : R → ℂ := fun x => if δ*x=δ*b then φ (F.eval x) else 0
  have hδ : δ * δ = 0 := by simpa only [pow_two] using hnil
  have hpoly (P : R[X]) (x : R) (hx : δ*x=δ*b) : δ*P.eval x = δ*P.eval b := by
    obtain ⟨u,hu⟩ := Polynomial.sub_dvd_eval_sub x b P
    have he : δ*(P.eval x - P.eval b) = 0 := by
      rw [hu, ← mul_assoc, mul_sub, hx, sub_self, zero_mul]
    exact sub_eq_zero.mp (by simpa only [mul_sub] using he)
  have hstep (x : R) : G (x+δ) = φ (1+δ*c)*G x := by
    dsimp [G]
    rw [mul_add, hδ, add_zero]
    by_cases hx : δ*x=δ*b
    · simp only [hx, if_true]
      rw [F.eval_add_of_sq_eq_zero x δ hnil]
      have h1 := hpoly F.derivative x hx
      have h2 := hpoly F x hx
      have hf : F.eval x + F.derivative.eval x * δ = (1+δ*c)*F.eval x := by
        linear_combination h1 + hs - c*h2
      rw [hf, hm]
    · simp [hx]
  have hshift : (∑ x : R, G (x+δ)) = ∑ x : R, G x :=
    Equiv.sum_comp (Equiv.addRight δ) G
  simp_rw [hstep] at hshift
  rw [← Finset.mul_sum] at hshift
  have hc : (φ (1+δ*c)-1) * (∑ x : R, G x) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr ht)

theorem modulus_square_fiber (p : ℕ) [NeZero (p^2)] (χ : DirichletCharacter ℂ (p^2))
    (F : (ZMod (p^2))[X]) (b c : ZMod (p^2))
    (hs : (p : ZMod (p^2))*F.derivative.eval b = (p : ZMod (p^2))*c*F.eval b)
    (hc : χ (1+(p : ZMod (p^2))*c) ≠ 1) :
    (∑ x : ZMod (p^2), if (p : ZMod (p^2))*x=(p : ZMod (p^2))*b then χ (F.eval x) else 0) = 0 := by
  have hnil : (p : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  exact nonstationary_fiber F χ (fun x y => map_mul χ x y) _ b c hnil hs hc


lemma pow_one_add_square_zero {S : Type*} [CommRing S] (y : S) (hy : y^2=0) (n : ℕ) :
    (1+y)^n = 1+(n:S)*y := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      linear_combination (n:S) * hy

/-- A primitive character modulo m² cannot kill 1+m c for a unit c.
Every element in the kernel of (Z/m²)ˣ → (Z/m)ˣ is a power of this generator. -/
theorem primitive_detects_square_kernel (m : ℕ) (hm : 1 < m) [NeZero (m^2)]
    (χ : DirichletCharacter ℂ (m^2)) (hχ : χ.IsPrimitive) (c : (ZMod (m^2))ˣ) :
    χ (1+(m : ZMod (m^2))*(c : ZMod (m^2))) ≠ 1 := by
  classical
  intro hbad
  have hd : m ∣ m^2 := ⟨m, by ring⟩
  have hnil : (m : ZMod (m^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hy : ((m : ZMod (m^2))*(c : ZMod (m^2))) ^ 2 = 0 := by rw [mul_pow, hnil, zero_mul]
  have hfactor : χ.FactorsThrough m := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
    intro u hu
    have hker : ZMod.unitsMap hd u = 1 := hu
    have hz : (m:ℤ) ∣ ((u.val.val:ℤ)-1) := by
      rw [← Units.val_inj, Units.val_one, ZMod.unitsMap_def, Units.coe_map] at hker
      have hval : ZMod.castHom hd (ZMod m) u.val = ((u.val.val:ℤ):ZMod m) := by simp
      rwa [MonoidHom.coe_ofClass, hval, ← Int.cast_one, eq_comm,
        ZMod.intCast_eq_intCast_iff_dvd_sub] at hker
    obtain ⟨a,ha⟩ := hz
    have hu' : (u : ZMod (m^2)) - 1 = (m : ZMod (m^2))*(a : ZMod (m^2)) := by
      have ht := congrArg (fun k : ℤ => (k : ZMod (m^2))) ha
      simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_one,Int.cast_mul,ZMod.natCast_zmod_val] using ht
    let z : ZMod (m^2) := (a:ZMod (m^2))*(↑c⁻¹ : ZMod (m^2))
    have he : (z.val : ZMod (m^2))*(c:ZMod (m^2)) = (a:ZMod (m^2)) := by
      simp [z,mul_assoc]
    have hpow : (1+(m:ZMod (m^2))*(c:ZMod (m^2)))^z.val = (u:ZMod (m^2)) := by
      rw [pow_one_add_square_zero _ hy]
      have h' : (z.val : ZMod (m^2))*((m:ZMod (m^2))*(c:ZMod (m^2))) =
          (m:ZMod (m^2))*(a : ZMod (m^2)) := by
        rw [← he]
        ring
      rw [h']
      linear_combination -hu'
    rw [MonoidHom.mem_ker, ← Units.val_inj, MulChar.coe_toUnitHom, Units.val_one, ← hpow,
        map_pow, hbad, one_pow]
  have hdcond := χ.conductor_dvd_of_mem_conductorSet ((χ.mem_conductorSet_iff).2 hfactor)
  rw [show χ.conductor = m^2 from hχ] at hdcond
  have hle := Nat.le_of_dvd (by omega : 0 < m) hdcond
  nlinarith

theorem primitive_square_nonstationary (m : ℕ) [NeZero (m^2)] (hm : 1 < m)
    (χ : DirichletCharacter ℂ (m^2)) (hχ : χ.IsPrimitive) (F : (ZMod (m^2))[X])
    (b : ZMod (m^2)) (c : (ZMod (m^2))ˣ)
    (hder : (m:ZMod (m^2))*F.derivative.eval b = (m:ZMod (m^2))*(c:ZMod (m^2))*F.eval b) :
    (∑ x : ZMod (m^2), if (m : ZMod (m^2))*x=(m : ZMod (m^2))*b then χ (F.eval x) else 0) = 0 :=
  modulus_square_fiber m χ F b c hder (primitive_detects_square_kernel m hm χ hχ c)


/-- In particular an ordinary unit-valued simple point is a nonstationary class.
This is the cancellation used off the stationary locus in a Burgess moment. -/
theorem vanish_at_unit_derivative (m : ℕ) [NeZero (m^2)] (hm : 1 < m)
    (χ : DirichletCharacter ℂ (m^2)) (hχ : χ.IsPrimitive) (F : (ZMod (m^2))[X])
    (b : ZMod (m^2)) (hF : IsUnit (F.eval b)) (hF' : IsUnit (F.derivative.eval b)) :
    (∑ x : ZMod (m^2), if (m : ZMod (m^2))*x=(m : ZMod (m^2))*b then χ (F.eval x) else 0) = 0 := by
  obtain ⟨u,hu⟩ := hF
  obtain ⟨v,hv⟩ := hF'
  refine primitive_square_nonstationary m hm χ hχ F b (v*u⁻¹) ?_
  rw [← hu, ← hv, Units.val_mul, mul_assoc, mul_assoc, Units.inv_mul, mul_one]


private theorem mul_eval_congr {S : Type*} [CommRing S] (P : S[X]) {x b d : S}
    (hx : d*x=d*b) : d*P.eval x = d*P.eval b := by
  obtain ⟨k,hk⟩ := Polynomial.sub_dvd_eval_sub x b P
  apply sub_eq_zero.mp
  rw [← mul_sub, hk, ← mul_assoc, mul_sub, hx, sub_self, zero_mul]

private theorem shift_eval {S : Type*} [CommRing S] (P : S[X]) {x b d c : S}
    (hd : d^2=0) (hx : d*x=d*b) (hs : d*P.derivative.eval b = d*c*P.eval b) :
    P.eval (x+d) = (1+d*c)*P.eval x := by
  rw [P.eval_add_of_sq_eq_zero x d hd]
  linear_combination mul_eval_congr P.derivative hx + hs - c * mul_eval_congr P hx

/-- The rational/completed-shift version: away from stationary points of the
logarithmic derivative difference, the balanced character moment vanishes. -/
theorem balanced_noncancel_phase (m : ℕ) [NeZero (m^2)] (hm : 1 < m)
    (χ : DirichletCharacter ℂ (m^2)) (hχ : χ.IsPrimitive) (F G : (ZMod (m^2))[X])
    (b f g : ZMod (m^2))
    (hF : (m:ZMod (m^2))*F.derivative.eval b = (m:ZMod (m^2))*f*F.eval b)
    (hG : (m:ZMod (m^2))*G.derivative.eval b = (m:ZMod (m^2))*g*G.eval b)
    (hphase : χ (1+(m:ZMod (m^2))*(f-g)) ≠ 1) :
    (∑ x : ZMod (m^2), if (m : ZMod (m^2))*x=(m : ZMod (m^2))*b then
      χ (F.eval x) / χ (G.eval x) else 0) = 0 := by
  classical
  let d : ZMod (m^2) := m
  have hd : d^2=0 := by change (m : ZMod (m^2))^2=0; rw [←Nat.cast_pow,ZMod.natCast_self]
  have hd' : d*d=0 := by simpa only [pow_two] using hd
  have hn : χ (1+d*(f-g)) ≠ 1 := hphase
  have hgunit : IsUnit (1+d*g) := by
    refine IsNilpotent.isUnit_one_add ⟨2,?_⟩
    rw [mul_pow,hd,zero_mul]
  have hgχ : χ (1+d*g) ≠ 0 := MulChar.apply_ne_zero_iff.mpr hgunit
  have hmul : (1+d*(f-g))*(1+d*g) = 1+d*f := by
    linear_combination ((f-g)*g) * hd
  have hχmul := congrArg χ hmul
  rw [map_mul] at hχmul
  let S : ZMod (m^2) → ℂ := fun x => if d*x=d*b then χ (F.eval x) / χ (G.eval x) else 0
  have hstep (x : ZMod (m^2)) : S (x+d) = χ (1+d*(f-g))*S x := by
    dsimp [S]
    rw [mul_add, hd', add_zero]
    by_cases hx : d*x=d*b
    · simp only [hx,ite_true]
      rw [shift_eval F hd hx hF, shift_eval G hd hx hG, map_mul, map_mul, ← hχmul,
        mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hgχ]
    · simp [hx]
  have hzsum : (∑ x, S (x+d)) = ∑ x, S x := Equiv.sum_comp (Equiv.addRight d) S
  simp_rw [hstep] at hzsum
  rw [← Finset.mul_sum] at hzsum
  have hzero : (χ (1+d*(f-g))-1)*(∑ x, S x) = 0 := by rw [sub_mul, one_mul, hzsum, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hn)


theorem balanced_square_fiber (m : ℕ) [NeZero (m^2)] (hm : 1 < m)
    (χ : DirichletCharacter ℂ (m^2)) (hχ : χ.IsPrimitive) (F G : (ZMod (m^2))[X])
    (b f g : ZMod (m^2))
    (hF : (m:ZMod (m^2))*F.derivative.eval b = (m:ZMod (m^2))*f*F.eval b)
    (hG : (m:ZMod (m^2))*G.derivative.eval b = (m:ZMod (m^2))*g*G.eval b)
    (hfg : IsUnit (f-g)) :
    (∑ x : ZMod (m^2), if (m : ZMod (m^2))*x=(m : ZMod (m^2))*b then
      χ (F.eval x) / χ (G.eval x) else 0) = 0 := by
  apply balanced_noncancel_phase m hm χ hχ F G b f g hF hG
  obtain ⟨z,hz⟩ := hfg
  rw [←hz];exact primitive_detects_square_kernel m hm χ hχ z


/-- At a regular residue (F and G both units), the actual exceptional equation is
the vanishing of F'G-FG' mod p. At all unit Wronskians the local sum is zero. -/
theorem balanced_vanish_of_wronskian_unit (m : ℕ) [NeZero (m^2)] (hm : 1 < m)
    (χ : DirichletCharacter ℂ (m^2)) (hχ : χ.IsPrimitive) (F G : (ZMod (m^2))[X])
    (b : ZMod (m^2)) (hF : IsUnit (F.eval b)) (hG : IsUnit (G.eval b))
    (hW : IsUnit (F.derivative.eval b * G.eval b - F.eval b * G.derivative.eval b)) :
    (∑ x : ZMod (m^2), if (m:ZMod (m^2))*x=(m:ZMod (m^2))*b then
      χ (F.eval x)/χ (G.eval x) else 0) = 0 := by
  obtain ⟨u,hu⟩ := hF
  obtain ⟨v,hv⟩ := hG
  let f := F.derivative.eval b * (↑u⁻¹ : ZMod (m^2))
  let g := G.derivative.eval b * (↑v⁻¹ : ZMod (m^2))
  have hf : f*F.eval b = F.derivative.eval b := by simp [f, ←hu,mul_assoc]
  have hg : g*G.eval b = G.derivative.eval b := by simp [g, ←hv,mul_assoc]
  have hWr : F.derivative.eval b * G.eval b - F.eval b * G.derivative.eval b =
      (f-g)*(F.eval b * G.eval b) := by rw [← hf, ← hg]; ring
  rw [hWr] at hW
  apply balanced_square_fiber m hm χ hχ F G b f g
  · rw [mul_assoc,hf]
  · rw [mul_assoc,hg]
  · exact isUnit_of_mul_isUnit_left hW


/-- Natural reduction modulo p, explicitly separate from the multiplication-by-p
endomorphism whose fibers are the additive classes in the stationary phase step. -/
abbrev red (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (show p ∣ p^2 from ⟨p,by ring⟩) _

lemma red_eq_iff_mul_eq {p : ℕ} [NeZero p] [NeZero (p^2)] (x y : ZMod (p^2)) :
    red p x = red p y ↔ (p:ZMod (p^2))*x = (p:ZMod (p^2))*y := by
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast,map_natCast,
    ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  simpa only [pow_two] using (Nat.ModEq.mul_left_cancel_iff' (NeZero.ne p)).symm

private lemma isUnit_of_red_ne_zero {p : ℕ} [Fact p.Prime] [NeZero (p^2)]
    (x : ZMod (p^2)) (hx : red p x ≠ 0) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out (by decide : 0 < 2)).mpr
  intro hd
  apply hx
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

lemma card_fiber_le {p : ℕ} [NeZero p] [NeZero (p^2)] (b : ZMod p) :
    (Finset.univ.filter (fun x : ZMod (p^2) => red p x = b)).card ≤ p := by
  classical
  let J := Finset.univ.filter (fun x : ZMod (p^2) => red p x = b)
  let j : ZMod (p^2) → Fin p := fun x => ⟨x.val / p, (Nat.div_lt_iff_lt_mul (NeZero.pos p)).2
    (by simpa only [←pow_two] using x.val_lt)⟩
  have hle : J.card ≤ (Finset.univ : Finset (Fin p)).card := by
    refine Finset.card_le_card_of_injOn j (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy hj
    have hxy : red p x = red p y := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast, map_natCast,
      ZMod.natCast_eq_natCast_iff'] at hxy
    have hq : x.val / p = y.val / p := congrArg Fin.val hj
    have hval : x.val = y.val := by
      calc x.val = x.val % p + p * (x.val/p) := (Nat.mod_add_div _ _).symm
           _ = y.val % p + p * (y.val/p) := by rw [hxy,hq]
           _ = y.val := Nat.mod_add_div _ _
    simpa using congrArg (fun n : ℕ => (n : ZMod (p^2))) hval
  simpa [J] using hle

lemma balanced_norm_le_one {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (a b : ZMod n) :
    ‖χ a / χ b‖ ≤ 1 := by
  by_cases hb : IsUnit b
  · obtain ⟨v,rfl⟩ := hb
    simpa only [norm_div,χ.unit_norm_eq_one,div_one] using χ.norm_le_one a
  · simp [χ.map_nonunit hb]


/-- A complete square-root bound for the balanced character sum modulo a prime
square. The sole nondegeneracy assumption is testable over the field F_p.
The estimate is p times the number-of-roots degree, uniformly in the lifts. -/
theorem complete_prime_square_bound (p : ℕ) [Fact p.Prime] [NeZero (p^2)]
    (χ : DirichletCharacter ℂ (p^2)) (hpχ : χ.IsPrimitive)
    (F G : (ZMod (p^2))[X])
    (hP : ((F*G*(F.derivative*G-F*G.derivative)).map (red p)) ≠ 0) :
    ‖∑ x : ZMod (p^2), χ (F.eval x) / χ (G.eval x)‖ ≤
      (((F*G*(F.derivative*G-F*G.derivative)).map (red p)).natDegree : ℝ) * (p:ℝ) := by
  classical
  let P := ((F*G*(F.derivative*G-F*G.derivative)).map (red p))
  let f : ZMod (p^2) → ℂ := fun x => χ (F.eval x) / χ (G.eval x)
  let J := fun b : ZMod p => Finset.univ.filter (fun x : ZMod (p^2) => red p x = b)
  let S := fun b : ZMod p => ∑ x ∈ J b, f x
  let B := Finset.univ.filter (fun b : ZMod p => P.eval b=0)
  have hsplit : ∑ b : ZMod p, S b = ∑ x : ZMod (p^2), f x := by
    simp only [S,J,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    exact Fintype.sum_ite_eq (red p y) (fun _ => f y)
  have hcancel (b : ZMod p) (hb : P.eval b ≠ 0) : S b = 0 := by
    let u : ZMod (p^2) := b.val
    have hu : red p u = b := by change (red p) (b.val : ZMod (p^2)) = b; rw [map_natCast, ZMod.natCast_zmod_val]
    have hred : red p (F.eval u) ≠ 0 ∧ red p (G.eval u) ≠ 0 ∧
        red p (F.derivative.eval u*G.eval u-F.eval u*G.derivative.eval u) ≠ 0 := by
      rw [← hu] at hb
      simp only [P, Polynomial.eval_map_apply, Polynomial.eval_mul, Polynomial.eval_sub, map_mul,
        map_sub, mul_ne_zero_iff] at hb ⊢
      exact ⟨hb.1.1,hb.1.2,hb.2⟩
    have hc := balanced_vanish_of_wronskian_unit p (Fact.out : p.Prime).one_lt χ hpχ F G u
      (isUnit_of_red_ne_zero _ hred.1) (isUnit_of_red_ne_zero _ hred.2.1)
      (isUnit_of_red_ne_zero _ hred.2.2)
    simp only [S,J,f,Finset.sum_filter]
    simp_rw [← hu, red_eq_iff_mul_eq]
    exact hc
  have hnorm (b : ZMod p) : ‖S b‖ ≤ (p:ℝ) := by
    calc
      _ ≤ ∑ x ∈ J b, ‖f x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ J b, (1:ℝ) := Finset.sum_le_sum fun x _ => balanced_norm_le_one χ _ _
      _ = ((J b).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_fiber_le b
  have hcard : B.card ≤ P.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro b hb
    exact (Polynomial.mem_roots hP).2 (Finset.mem_filter.mp (show b ∈ B from hb)).2
  have hremove : ∑ b ∈ B, S b = ∑ b : ZMod p, S b := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b _ hb
    exact hcancel b (by simpa only [B,Finset.mem_filter,Finset.mem_univ,true_and] using hb)
  change ‖∑ x : ZMod (p^2), f x‖ ≤ (P.natDegree : ℝ)*(p:ℝ)
  rw [← hsplit, ← hremove]
  calc
    _ ≤ ∑ b ∈ B, ‖S b‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ B, (p : ℝ) := Finset.sum_le_sum fun b _ => hnorm b
    _ = (B.card:ℝ)*(p:ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg p)


/-- Polynomial of shifts in one half of a completed 2r-th moment. -/
def shiftedProd {K ι : Type*} [CommRing K] [Fintype ι] (a : ι → K) : K[X] :=
  ∏ i : ι, (X-C (a i))

lemma mapped_shiftedProd {K L ι : Type*} [CommRing K] [CommRing L] [Fintype ι]
    (φ : K →+* L) (a : ι → K) : (shiftedProd a).map φ = shiftedProd (fun i => φ (a i)) := by
  simp only [shiftedProd, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

private lemma shiftedProd_nonzero {K ι : Type*} [Field K] [Fintype ι] (a : ι → K) :
    shiftedProd a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (monic_X_sub_C (a i)).ne_zero

lemma shiftedProd_degree {K ι : Type*} [Field K] [Fintype ι] (a : ι → K) :
    (shiftedProd a).natDegree ≤ Fintype.card ι := by
  apply (Polynomial.natDegree_prod_le _ _).trans
  simp [natDegree_X_sub_C]

lemma wronskian_of_solitary {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    (a : ι → K) (b : κ → K) (j : ι)
    (hA : ∀ i, i≠j → a i≠a j) (hB : ∀ i, b i≠a j) :
    (shiftedProd a).derivative*shiftedProd b - shiftedProd a*(shiftedProd b).derivative ≠ 0 := by
  classical
  let H : K[X] := ∏ i ∈ Finset.univ.erase j, (X-C (a i))
  have hf : shiftedProd a = (X-C (a j))*H := by
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have hH : H.eval (a j) ≠ 0 := by
    simp only [H,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hA i (Finset.mem_erase.mp hi).1).symm
  have hB' : (shiftedProd b).eval (a j) ≠ 0 := by
    simp only [shiftedProd,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hB i).symm
  intro hz
  have he := congrArg (Polynomial.eval (a j)) hz
  rw [hf] at he
  simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.derivative_mul,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C, sub_self,
    zero_mul,one_mul,add_zero,zero_add] at he
  exact (mul_ne_zero hH hB') he

/-- In the actual Burgess 2r-shift moment, a single numerator shift distinct from
all the others modulo p supplies the nondegeneracy automatically. The complete
p²-sum is at most 4 r p, uniformly in the chosen lifts. -/
theorem complete_prime_square_of_solitary {r p : ℕ} [Fact p.Prime] [NeZero (p^2)]
    (χ : DirichletCharacter ℂ (p^2)) (hpχ : χ.IsPrimitive)
    (a b : Fin r → ZMod (p^2)) (j : Fin r)
    (hA : ∀ i, i ≠ j → red p (a i) ≠ red p (a j))
    (hB : ∀ i, red p (b i) ≠ red p (a j)) :
    ‖∑ x : ZMod (p^2), χ ((shiftedProd a).eval x) / χ ((shiftedProd b).eval x)‖ ≤
      (4:ℝ)*(r:ℝ)*(p:ℝ) := by
  let F := shiftedProd a
  let G := shiftedProd b
  let f := shiftedProd (fun i => red p (a i))
  let g := shiftedProd (fun i => red p (b i))
  have hmap : (F*G*(F.derivative*G-F*G.derivative)).map (red p) =
      f*g*(f.derivative*g-f*g.derivative) := by
    simp only [F,G,f,g,Polynomial.map_mul,Polynomial.map_sub,←Polynomial.derivative_map,mapped_shiftedProd]
  have hW : f.derivative*g-f*g.derivative ≠ 0 := wronskian_of_solitary _ _ j hA hB
  have hnon : (F*G*(F.derivative*G-F*G.derivative)).map (red p) ≠ 0 := by
    rw [hmap]
    exact mul_ne_zero (mul_ne_zero (shiftedProd_nonzero _) (shiftedProd_nonzero _)) hW
  have hdeg : (f*g*(f.derivative*g-f*g.derivative)).natDegree ≤ 4*r := by
    have h1 : f.natDegree ≤ r := by simpa [f] using shiftedProd_degree (fun i => red p (a i))
    have h2 : g.natDegree ≤ r := by simpa [g] using shiftedProd_degree (fun i => red p (b i))
    have h3 := Polynomial.natDegree_derivative_le f
    have h4 := Polynomial.natDegree_derivative_le g
    have h5 := Polynomial.natDegree_mul_le (p:=f) (q:=g)
    have h6 := Polynomial.natDegree_mul_le (p:=f.derivative) (q:=g)
    have h7 := Polynomial.natDegree_mul_le (p:=f) (q:=g.derivative)
    have h8 := Polynomial.natDegree_sub_le (f.derivative*g) (f*g.derivative)
    have h9 := Polynomial.natDegree_mul_le (p:=f*g) (q:=f.derivative*g-f*g.derivative)
    omega
  have ht := complete_prime_square_bound p χ hpχ F G hnon
  rw [hmap] at ht
  apply ht.trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) (Nat.cast_nonneg p)

end
end PetrowYoungLocal
#print axioms PetrowYoungLocal.modulus_square_fiber

#print axioms PetrowYoungLocal.primitive_square_nonstationary

#print axioms PetrowYoungLocal.vanish_at_unit_derivative

#print axioms PetrowYoungLocal.balanced_square_fiber

#print axioms PetrowYoungLocal.balanced_vanish_of_wronskian_unit

#print axioms PetrowYoungLocal.complete_prime_square_bound

#print axioms PetrowYoungLocal.complete_prime_square_of_solitary
