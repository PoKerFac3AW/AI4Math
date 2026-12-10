import PetrowYoungBlueLocalContent
import PetrowYoungBlueCRT
open Finset Function Polynomial PetrowYoungCRT
open scoped Classical
namespace PetrowYoungRadical
noncomputable section
set_option maxHeartbeats 850000
theorem unit_of_all_residues {n:ℕ} [NeZero n] (z:ZMod n)
    (hh:∀ p:n.primeFactors, component p z≠0) : IsUnit z := by
  rw [←ZMod.natCast_zmod_val z,ZMod.isUnit_iff_coprime]
  by_contra bad
  obtain ⟨p,hp,ha,hm⟩:=Nat.Prime.not_coprime_iff_dvd.mp bad
  let j:n.primeFactors:=⟨p,Nat.mem_primeFactors.mpr ⟨hp,hm,NeZero.ne n⟩⟩
  apply hh j
  rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact ha

/-- Over arbitrarily nonsquarefree n, a set of roots simple at every residue
prime maps injectively to its tuple of reductions. Taylor factorization proves
uniqueness at every depth at once; no CRT surjectivity assumption. -/
theorem count {n:ℕ} [NeZero n] (P:(ZMod n)[X]) (T:Finset (ZMod n)) (D:ℕ)
    (hh:∀ x∈T,P.eval x=0 ∧ ∀ p:n.primeFactors,component p (P.derivative.eval x)≠0)
    (hd:∀p:n.primeFactors,(P.map (component p)).natDegree≤D) :
    T.card≤D^n.primeFactors.card := by
  classical
  letI (p:n.primeFactors):Fact p.val.Prime:=⟨Nat.prime_of_mem_primeFactors p.prop⟩
  letI (p:n.primeFactors):NeZero p.val:=⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
  let J (p:n.primeFactors):=T.image (component p)
  let f (x:T) (p:n.primeFactors):J p:=⟨component p x.val,mem_image_of_mem _ x.prop⟩
  have inj:Injective f := by
    intro x y he
    let d:=x.val-y.val
    have hz (p:n.primeFactors):component p d=0 := by
      have ha:=congrArg (fun v:∀p:n.primeFactors,J p=>(v p).val) he
      dsimp only [d];rw [map_sub];exact sub_eq_zero.mpr ha
    obtain ⟨c,heq⟩:=P.exists_mul_sq_add_linear_part_eq_eval_add y.val d
    rw [show y.val+d=x.val by dsimp [d];ring,(hh _ x.prop).1,(hh _ y.prop).1,add_zero] at heq
    have hu:IsUnit (c*d+P.derivative.eval y.val) := unit_of_all_residues _ <| by
      intro p;rw [map_add,map_mul,hz p,mul_zero,zero_add];exact (hh _ y.prop).2 p
    have hx : (c*d+P.derivative.eval y.val)*d=0 := by linear_combination heq
    exact Subtype.ext (sub_eq_zero.mp (hu.mul_right_injective (by simpa using hx)))
  have hJ (p:n.primeFactors): (J p).card≤D := by
    let R:=P.map (component p)
    by_cases h0:R=0
    · have ht:T=∅ := eq_empty_iff_forall_notMem.mpr <| by
        intro x hx;apply (hh x hx).2 p
        rw [←Polynomial.eval_map_apply,←Polynomial.derivative_map]
        change R.derivative.eval _=0;rw [h0];simp
      simp [J,ht]
    · apply le_trans _ (hd p)
      apply Polynomial.card_le_degree_of_subset_roots
      intro y hy
      obtain ⟨x,hx,rfl⟩:=mem_image.mp (show y∈T.image (component p) from hy)
      apply (Polynomial.mem_roots h0).mpr
      change (P.map (component p)).eval (component p x)=0
      rw [Polynomial.eval_map_apply,(hh x hx).1,map_zero]
  have hh': T.card≤∏p:n.primeFactors,(J p).card := by simpa only [Fintype.card_coe,Fintype.card_pi] using Fintype.card_le_of_injective f inj
  calc
    _ ≤ _ := hh'
    _ ≤ ∏ _p:n.primeFactors,D := by apply Finset.prod_le_prod';intro p _;exact hJ p
    _ = _ := by simp
end
end PetrowYoungRadical
#print axioms PetrowYoungRadical.count