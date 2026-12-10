import PetrowYoungBlueStationary
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Squarefree

open Finset Function Polynomial PetrowYoungLocal PetrowYoungStationary
open scoped Classical
namespace PetrowYoungCRT
noncomputable section

abbrev component {m:ℕ} (p : m.primeFactors) : ZMod m →+* ZMod (p:ℕ) :=
  ZMod.castHom (Nat.dvd_of_mem_primeFactors p.prop) _

def zeros {m:ℕ} [NeZero m] (P:(ZMod m)[X]) := univ.filter (fun x:ZMod m => P.eval x=0)

private def primeEquiv (m:ℕ) (hm:Squarefree m) :
    ZMod m ≃+* (∀ p:m.primeFactors, ZMod (p:ℕ)) := by
  have he : (∏ p:m.primeFactors, (p:ℕ))=m := by
    exact (Finset.prod_coe_sort m.primeFactors (fun p:ℕ => p)).trans (Nat.prod_primeFactors_of_squarefree hm)
  apply (ZMod.ringEquivCongr he.symm).trans
  apply ZMod.prodEquivPi (fun p:m.primeFactors => (p:ℕ))
  intro i j hij
  exact (Nat.prime_of_mem_primeFactors i.prop).coprime_iff_not_dvd.mpr <| by
    intro hd
    have hj := Nat.prime_of_mem_primeFactors j.prop
    exact hij (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors i.prop) hj).mp hd))

/-- For a squarefree m, the number of zeros mod m is bounded by (in fact
equals) the product of the numbers of zeros modulo its prime divisors. -/
theorem crt_roots {m:ℕ} [NeZero m] (hm:Squarefree m) (P:(ZMod m)[X]) :
    (zeros P).card ≤ ∏ p:m.primeFactors, (@zeros p.val ⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
      (P.map (component p))).card := by
  classical
  let e := primeEquiv m hm
  letI (p:m.primeFactors):NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
  have he (x:ZMod m) (p:m.primeFactors) : e x p = component p x := by
    have h := Subsingleton.elim ((Pi.evalRingHom (fun p:m.primeFactors => ZMod (p:ℕ)) p).comp e.toRingHom)
      (component p)
    exact DFunLike.congr_fun h x
  let J (p:m.primeFactors) := zeros (P.map (component p))
  let f (x:zeros P) (p:m.primeFactors) : J p := ⟨e x.val p,mem_filter.mpr ⟨mem_univ _,by
    rw [he,Polynomial.eval_map_apply,(mem_filter.mp x.prop).2,map_zero]⟩⟩
  have hf : Injective f := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    funext p
    exact congrArg (fun z:∀ j:m.primeFactors, J j => (z p).val) h
  have hh := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,Fintype.card_pi,J] using hh

/-- In a good component the degree controls the count, while a component
where every coefficient vanishes costs its full prime. -/
theorem crt_roots_degenerate {m:ℕ} [NeZero m] (hm:Squarefree m) (P:(ZMod m)[X]) (D:ℕ)
    (hdegree:∀ p:m.primeFactors,(P.map (component p)).natDegree≤D) :
    (zeros P).card≤ ∏ p:m.primeFactors, if P.map (component p)=0 then (p:ℕ) else D := by
  apply (crt_roots hm P).trans
  apply prod_le_prod'
  intro p _
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.prop⟩
  by_cases h : P.map (component p)=0
  · simpa [h,zeros,ZMod.card] 
  · rw [if_neg h]
    apply le_trans _ (hdegree p)
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    exact (Polynomial.mem_roots h).mpr (mem_filter.mp hx).2
end
end PetrowYoungCRT
#print axioms PetrowYoungCRT.crt_roots_degenerate

