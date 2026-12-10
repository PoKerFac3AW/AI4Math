import PetrowYoungBlueContent
import Mathlib.Data.Nat.GCD.Basic
open Finset Polynomial PetrowYoungHensel
open scoped Classical
namespace PetrowYoungDepth
noncomputable section
set_option maxHeartbeats 700000
/-- Extract the largest common p-power from two integer coefficients, capped
at the modulus depth. No assumptions of distinctness or invertibility. -/
theorem extract (p:ℕ) (k:ℕ) (A B:ℤ) : ∃ e:ℕ, e≤k ∧ ∃ a b:ℤ,
    A=(p:ℤ)^e*a ∧ B=(p:ℤ)^e*b ∧ (e=k ∨ ¬(p:ℤ)∣a ∨ ¬(p:ℤ)∣b) := by
  induction k generalizing A B with
  | zero => exact ⟨0,le_rfl,A,B,by simp,by simp,Or.inl rfl⟩
  | succ k ih =>
    by_cases h:(p:ℤ)∣A ∧ (p:ℤ)∣B
    · rcases h with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      obtain ⟨e,he,a',b',hA,hB,h⟩:=ih a b
      refine ⟨e+1,by omega,a',b',?_,?_,h.imp_left (fun e=>by omega)⟩
      · rw [ha,hA,pow_succ];ring
      · rw [hb,hB,pow_succ];ring
    · push_neg at h
      refine ⟨0,by omega,A,B,by simp,by simp,Or.inr ?_⟩;tauto

/-- Arbitrary quotient fibers modulo M over a divisor n, controlled by the
literal quotient c=M/n, not by an extra factor of n. -/
theorem fiber {n M c:ℕ} [NeZero n] [NeZero M] (hM:M=n*c)
    (ρ:ZMod M→+*ZMod n) (b:ZMod n) :
    (univ.filter (fun x:ZMod M=>ρ x=b)).card≤c := by
  let S:=univ.filter (fun x:ZMod M=>ρ x=b)
  let f (x:ZMod M):Fin c:=⟨x.val/n,(Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
    (by rw [Nat.mul_comm c n,←hM];exact x.val_lt)⟩
  have hh : S.card≤(univ:Finset (Fin c)).card := by
    apply card_le_card_of_injOn f (fun _ _=>mem_univ _)
    intro x hx y hy he
    have hxy : ρ x=ρ y := (mem_filter.mp (show x∈S from hx)).2.trans (mem_filter.mp (show y∈S from hy)).2.symm
    rw [←ZMod.natCast_zmod_val x,←ZMod.natCast_zmod_val y,map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff'] at hxy
    have hq : x.val/n=y.val/n := congrArg Fin.val he
    have hv:x.val=y.val := by
      calc x.val = x.val%n+n*(x.val/n) := (Nat.mod_add_div ..).symm
           _ = y.val%n+n*(y.val/n) := by rw [hxy,hq]
           _ = y.val := Nat.mod_add_div .. 
    simpa using congrArg (fun j:ℕ=>(j:ZMod M)) hv
  simpa [S] using hh

theorem image_cost {n M c:ℕ} [NeZero n] [NeZero M] (hM:M=n*c)
    (ρ:ZMod M→+*ZMod n) (T:Finset (ZMod M)) :
    T.card ≤ (T.image ρ).card*c := by
  classical
  calc
    _ = ∑ b∈T.image ρ, (T.filter fun x=>ρ x=b).card := by
      simpa using (Finset.sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem ρ hx) (fun _=>1:ZMod M→ℕ)).symm
    _ ≤ ∑ _b∈T.image ρ,c := by
      apply sum_le_sum;intro b _
      apply le_trans _ (fiber hM ρ b)
      exact Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ T))
    _ = _ := by simp

/-- Manual, ring-hom invariant cancellation of the extracted scalar:
p^e P(z)=0 mod n*p^e implies P(z)=0 mod n. -/
theorem cancel_content {n M c:ℕ} [NeZero n] [NeZero M] (hc:0<c) (hM:M=n*c)
    (ρ:ZMod M→+*ZMod n) {z:ZMod M} (h:(c:ZMod M)*z=0) : ρ z=0 := by
  rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  rw [←ZMod.natCast_zmod_val z,←Nat.cast_mul,ZMod.natCast_eq_zero_iff] at h
  have hd : n*c∣c*z.val := Eq.mp (congrArg (fun j:ℕ=>j∣c*z.val) hM) h
  exact (Nat.dvd_of_mul_dvd_mul_right hc (by simpa only [Nat.mul_comm c z.val] using hd))

end
end PetrowYoungDepth
#print axioms PetrowYoungDepth.image_cost
#print axioms PetrowYoungDepth.cancel_content