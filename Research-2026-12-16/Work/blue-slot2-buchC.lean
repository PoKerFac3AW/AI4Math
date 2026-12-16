import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
theorem rosser_even_first_failure (rosser_prime_euler_identity : ∀ (S : Finset ℕ),
  let V := fun d : ℕ =>
    ∏ p ∈ S.filter (fun p => d = 1 ∨ p < d.minFac), (1 - 1/(p:ℝ));
  (∀ p ∈ S, p.Prime) → ∀ d : ℕ,
    V d + ∑ p ∈ S.filter (fun p => d = 1 ∨ p < d.minFac), V p / (p:ℝ) = 1) (rosser_descending_edge_sum : ∀ (U Y : Finset ℕ) (C : ℕ → Finset ℕ) (V : ℕ → ℝ),
    (∀ d ∈ U, 1 ≤ d) →
    (∀ d ∈ U, ∀ p ∈ C d, p.Prime ∧ (d = 1 ∨ p < d.minFac) ∧ d*p ∈ Y) →
    (∀ y ∈ Y, 2 ≤ y ∧ y/y.minFac ∈ U ∧ y.minFac ∈ C (y/y.minFac)) →
    (∀ y ∈ Y, V y = V y.minFac) →
    (∑ d ∈ U, ∑ p ∈ C d, V p / (d*p:ℕ)) = ∑ y ∈ Y, V y / y) : ∀ n D : ℕ, 1 ≤ D →
    let G : ℕ → ℕ → Prop := Nat.rec (motive := fun _ => ℕ → Prop) (fun d => d = 1)
      (fun j prev d => 2 ≤ d ∧ d.minFac ^ 4 < n ∧
      (d/d.minFac = 1 ∨ d.minFac < (d/d.minFac).minFac) ∧
      (Even (j+1) → d * d.minFac ^ 2 < D) ∧ prev (d/d.minFac))
    let P := @Finset.filter ℕ (fun d : ℕ => ∃ j : ℕ, Even j ∧ G j d) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D)
    let M := @Finset.filter ℕ (fun d : ℕ => ∃ j : ℕ, Odd j ∧ G j d) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D)
    let S := (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p^4 < n)
    let C := fun d : ℕ => S.filter (fun p => d = 1 ∨ p < d.minFac)
    let V := fun d : ℕ => ∏ p ∈ C d, (1 - 1/(p:ℝ))
    (∑ d ∈ P, 1/(d:ℝ)) - ∑ d ∈ M, 1/(d:ℝ) =
      V 1 - ∑ d ∈ M, ∑ p ∈ (C d).filter (fun p => D ≤ d*p^3), V p / (d*p:ℕ) := by
  classical
  intro n D hD G P M S C V
  let L := fun d => (C d).filter (fun p => d*p^3 < D)
  have root : 1 ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hD⟩,0,(by simp : Even (0:ℕ)),rfl⟩
  have hS (p : ℕ) (hp : p ∈ S) := (Finset.mem_filter.mp hp).2.1
  have hu (d : ℕ) (h : d ∈ P) := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
  have hv (d : ℕ) (h : d ∈ M) := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
  have hd (d p : ℕ) (hd1 : 1 ≤ d) (hp : p ∈ C d) :
      (d*p).minFac = p ∧ 2 ≤ d*p := by
    obtain ⟨hps,ho⟩ := Finset.mem_filter.mp hp
    have hr := hS p hps
    have hd2 := hr.two_le.trans (Nat.le_mul_of_pos_left p hd1)
    have ht := Nat.minFac_prime (show d*p ≠ 1 by omega)
    refine ⟨le_antisymm (Nat.minFac_le_of_dvd hr.two_le (dvd_mul_left p d)) ?_,hd2⟩
    rcases ht.dvd_mul.mp (Nat.minFac_dvd (d*p)) with h|h
    · rcases ho with h1|hlt
      · exact (ht.not_dvd_one (h1 ▸ h)).elim
      · exact hlt.le.trans (Nat.minFac_le_of_dvd ht.two_le h)
    · exact ((Nat.prime_dvd_prime_iff_eq ht hr).mp h).ge
  have up (j d p : ℕ) (hj : G j d) (hd1 : 1 ≤ d) (hp : p ∈ C d)
      (hl : Even (j+1) → d*p^3 < D) : G (j+1) (d*p) := by
    obtain ⟨he,h2⟩ := hd d p hd1 hp
    obtain ⟨hps,ho⟩ := Finset.mem_filter.mp hp
    have hr := hS p hps
    exact ⟨h2,by rw [he]; exact (Finset.mem_filter.mp hps).2.2,
      by rw [he,Nat.mul_div_cancel _ hr.pos]; exact ho,
      fun h => by rw [he, mul_assoc, ← pow_succ']; exact hl h,
      by rw [he,Nat.mul_div_cancel _ hr.pos]; exact hj⟩
  have down (y : ℕ) (hb : y ∈ Finset.Icc 1 D) (hy : 2 ≤ y) (hs : y.minFac^4 < n)
      (ho : y/y.minFac = 1 ∨ y.minFac < (y/y.minFac).minFac) :
      y/y.minFac ∈ Finset.Icc 1 D ∧ y.minFac ∈ C (y/y.minFac) := by
    have hr := Nat.minFac_prime (show y ≠ 1 by omega)
    have hl := Nat.minFac_le (show 0 < y by omega)
    have hu' := (Finset.mem_Icc.mp hb).2
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos hl hr.pos,(Nat.div_le_self _ _).trans hu'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.pos,hl.trans hu'⟩,hr,hs⟩,ho⟩⟩
  have vv (y : ℕ) (h : 2 ≤ y) : V y = V y.minFac := by
    have hr := Nat.minFac_prime (show y ≠ 1 by omega)
    unfold V C
    simp [show y ≠ 1 by omega,hr.ne_one]
  have pos :
      (∑ d ∈ P, ∑ p ∈ C d, V p / (d*p:ℕ)) = ∑ y ∈ M, V y / y := by
    refine rosser_descending_edge_sum P M C V hu ?_ ?_ ?_
    · intro d h p hp
      obtain ⟨hps,ho⟩ := Finset.mem_filter.mp hp
      have hpd := (Finset.mem_Icc.mp (Finset.mem_filter.mp hps).1).2
      have h1 := hu _ h
      obtain ⟨_,j,hj,hg⟩ := Finset.mem_filter.mp h
      have hle : d*p ≤ D := by
        rcases ho with h0|hlt
        · simpa [h0] using hpd
        · cases j with
          | zero =>
            have e : d = 1 := hg
            have := (hS p hps).two_le
            simp [e] at hlt
            omega
          | succ j =>
            have hcut := hg.2.2.2.1 hj
            exact (Nat.mul_le_mul_left d (hlt.le.trans (Nat.le_self_pow (by decide) _))).trans hcut.le
      refine ⟨hS p hps,(Finset.mem_filter.mp hp).2,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(hd d p h1 hp).2.trans' (by decide),hle⟩,j+1,
        Nat.not_even_iff_odd.mp (by rw [Nat.even_add_one]; exact not_not.mpr hj),
        up j d p hg h1 hp (fun e => (Nat.even_add_one.mp e hj).elim)⟩⟩
    · intro y h
      obtain ⟨hb,j,hj,hg⟩ := Finset.mem_filter.mp h
      cases j with
      | zero => exact (Nat.not_even_iff_odd.mpr hj (by simp : Even (0:ℕ))).elim
      | succ j =>
        obtain ⟨h2,hs,ho,_,hg⟩ := hg
        obtain ⟨h1,hp⟩ := down y hb h2 hs ho
        exact ⟨h2,Finset.mem_filter.mpr ⟨h1,j,by simpa [Nat.even_add_one] using Nat.not_even_iff_odd.mpr hj,hg⟩,hp⟩
    · intro y h
      obtain ⟨_,j,hj,hg⟩ := Finset.mem_filter.mp h
      cases j with
      | zero => exact (Nat.not_even_iff_odd.mpr hj (by simp : Even (0:ℕ))).elim
      | succ j => exact vv y hg.1
  have neg :
      (∑ d ∈ M, ∑ p ∈ L d, V p / (d*p:ℕ)) = ∑ y ∈ P.erase 1, V y / y := by
    refine rosser_descending_edge_sum M (P.erase 1) L V hv ?_ ?_ ?_
    · intro d h p hp
      obtain ⟨hcp,hcut⟩ := Finset.mem_filter.mp hp
      obtain ⟨hps,ho⟩ := Finset.mem_filter.mp hcp
      have h1 := hv d h
      obtain ⟨_,j,hj,hg⟩ := Finset.mem_filter.mp h
      have h2 := (hd d p h1 hcp).2
      have hle := (Nat.mul_le_mul_left d (Nat.le_self_pow (by decide : 3 ≠ 0) p)).trans hcut.le
      exact ⟨hS p hps,ho, Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,hle⟩,j+1,Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hj),
        up j d p hg h1 hcp (fun _ => hcut)⟩⟩⟩
    · intro y h
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp h
      obtain ⟨hb,j,hj,hg⟩ := Finset.mem_filter.mp hy
      cases j with
      | zero => exact (hne hg).elim
      | succ j =>
        obtain ⟨h2,hs,ho,hl,hg⟩ := hg
        obtain ⟨h1,hp⟩ := down y hb h2 hs ho
        refine ⟨h2,Finset.mem_filter.mpr ⟨h1,j,Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hj),hg⟩,
          Finset.mem_filter.mpr ⟨hp,?_⟩⟩
        rw [show 3 = 2+1 by rfl,pow_succ', ← mul_assoc, Nat.div_mul_cancel (Nat.minFac_dvd y)]
        exact hl hj
    · intro y h
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp h
      have := hu y hy
      exact vv y (by omega)
  have row (d : ℕ) : 1/(d:ℝ) = V d / d + ∑ p ∈ C d, V p / (d*p:ℕ) := by
    have e : V d + ∑ p ∈ C d, V p / p = 1 := rosser_prime_euler_identity S hS d
    calc
      _ = (V d + ∑ p ∈ C d, V p / p) / d := by rw [e]
      _ = _ := by
        rw [add_div]
        apply congrArg ((V d / (d:ℝ)) + ·)
        rw [div_eq_mul_inv,Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.cast_mul]
        ring
  have cut (d : ℕ) :
      (∑ p ∈ C d, V p / (d*p:ℕ)) =
      (∑ p ∈ L d, V p / (d*p:ℕ)) +
      (∑ p ∈ (C d).filter (fun p => D ≤ d*p^3), V p / (d*p:ℕ)) := by
    simpa only [L,not_lt] using
      (Finset.sum_filter_add_sum_filter_not (C d) (fun p => d*p^3 < D) (fun p => V p /(d*p:ℕ))).symm
  rw [Finset.sum_congr (rfl : P = P) (fun d _ => row d), Finset.sum_add_distrib, pos,
      Finset.sum_congr (rfl : M = M) (fun d _ => row d), Finset.sum_add_distrib]
  conv_lhs => rhs; rhs; rw [Finset.sum_congr rfl (fun d _ => cut d), Finset.sum_add_distrib, neg]
  have h := Finset.add_sum_erase P (fun y => V y / (y:ℝ)) root
  simp only [Nat.cast_one,div_one] at h
  linarith only [h]
#print axioms rosser_even_first_failure

