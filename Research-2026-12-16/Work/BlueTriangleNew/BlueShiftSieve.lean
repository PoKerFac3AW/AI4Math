import Conjectures.Goldbach.CentralSieveUpper

/- Uses the Selberg API from the local CentralSieveUpper, adapted there
from OpenAI/openai/math, Apache License 2.0, revision 3344da59991ed94f9ba711217b29c1d760badfa6.
Here the sieved polynomial is x(x+h), not the Goldbach x(h-x). -/
open Finset OAI OAI.Problem337
namespace BlueShiftSieve
noncomputable section
set_option maxHeartbeats 1200000

lemma roots (h d : ℕ) [NeZero d] :
    (univ.filter (fun x : ZMod d => x*(x+h)=0)).card = goldbachSieveRootCount h d := by
  rw [goldbachSieveRootCount_eq_filter_card]
  apply card_bij' (fun x _ => -x) (fun x _ => -x)
  · intros; simp
  · intros; simp
  · intro x hx
    have he := (mem_filter.mp hx).2
    simp only [mem_filter, mem_univ, true_and, sub_neg_eq_add,neg_mul,neg_eq_zero]
    rw [add_comm]; exact he
  · intro x hx
    have he := (mem_filter.mp hx).2
    simp only [mem_filter, mem_univ, true_and,neg_mul,neg_eq_zero]
    rw [add_comm,← sub_eq_add_neg]; exact he

lemma discrepancy (a N h d : ℕ) [NeZero d] :
    |(((Ico a (a+N)).filter fun x => d ∣ x*(x+h)).card : ℝ) -
      goldbachSieveDensity h d * N| ≤ goldbachSieveRootCount h d := by
  have hi := zmod_predicate_Ico_discrepancy d (fun x : ZMod d => x*(x+h)=0) a N
  rw [roots h d] at hi
  have he : ((Ico a (a+N)).filter fun x => d ∣ x*(x+h)) =
      ((Ico a (a+N)).filter fun (x : ℕ) => (x:ZMod d)*(x+h)=0) := by
    apply filter_congr
    intro x _
    rw [← Nat.cast_add,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  rw [he,goldbachSieveDensity_apply,div_mul_eq_mul_div,mul_comm]
  exact hi

def sieve (a N h P : ℕ) (hh : 2 ∣ h) (hP : Squarefree P) :=
  PrimePairSieve.imageSieve (Ico a (a+N)) (fun x => x*(x+h)) P hP
    (goldbachSieveDensity h) (goldbachSieveDensity_isMultiplicative h)
    (fun p hp _ => goldbachSieveDensity_prime_pos h p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one h p hp (fun _ => hh))

lemma rem (a N h P d : ℕ) (hh : 2 ∣ h) (hP : Squarefree P) [NeZero d] :
    |(sieve a N h P hh hP).rem d| ≤ goldbachSieveRootCount h d := by
  unfold sieve
  rw [PrimePairSieve.imageSieve_rem,Nat.card_Ico, Nat.add_sub_cancel_left]
  exact discrepancy a N h d

theorem rough (a N h P z : ℕ) (hh : 2 ∣ h) (hP : Squarefree P) (hz : 1 ≤ z) :
    (((Ico a (a+N)).filter fun x => P.Coprime (x*(x+h))).card:ℝ) ≤
    (N:ℝ)/GoldbachSelberg.denominator h P z + (z:ℝ)^2*(1+Real.log z)^4 := by
  let s := sieve a N h P hh hP
  have hr (d : ℕ) (hd : d ∈ P.divisors) (e : ℕ) (he : e ∈ P.divisors) :
      |s.rem (Nat.lcm d e)| ≤ (2:ℝ)^d.primeFactors.card * (2:ℝ)^e.primeFactors.card := by
    let : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
    let : NeZero e := ⟨(Nat.pos_of_mem_divisors he).ne'⟩
    let : NeZero (Nat.lcm d e) := ⟨Nat.lcm_ne_zero (NeZero.ne d) (NeZero.ne e)⟩
    have hd' := goldbachSieveRootCount_le_two_pow h d (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
    have he' := goldbachSieveRootCount_le_two_pow h e (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors he))
    refine (rem a N h P _ hh hP).trans ?_
    exact_mod_cast (goldbachSieveRootCount_lcm_le h d e).trans (Nat.mul_le_mul hd' he')
  have H := SelbergOptimal.siftedSum_le_log_error s hz hr
  have hm : s.totalMass = (N:ℝ) := by simp [s,sieve,PrimePairSieve.imageSieve]
  have hn : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator h P z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d hd
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  rw [hm,hn] at H
  exact (PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _).symm.trans_le H

#print axioms rough
end
end BlueShiftSieve

