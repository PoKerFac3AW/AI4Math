import PetrowYoungBlueDirichletPoly
import PetrowYoungBlueConductor
open Finset PetrowYoungDirichletPoly PetrowYoungBlueConductor
open scoped Classical
namespace PetrowYoungDirichletPoly
noncomputable section
set_option maxHeartbeats 850000
variable {d:ℕ} [NeZero d]
/-- Arithmetic collision multiplicity: for a given product residue and its
quotient by d there is only one natural product, having at most τ divisors. -/
theorem arithmetic_collisions {X D:ℕ} (s:Finset ℕ) (hs:∀ i ∈ s, 0 < i ∧ i ≤ X)
    (hD:∀j,0<j → j≤X^2 → j.divisors.card≤D) (z:ZMod d) :
    ((s×ˢs).filter (fun ij=>((ij.1*ij.2:ℕ):ZMod d)=z)).card≤(X^2/d+1)*D := by
  let T:=(s×ˢs).filter (fun ij=>((ij.1*ij.2:ℕ):ZMod d)=z)
  let label (ij:ℕ×ℕ):=(ij.1*ij.2)/d
  have prop ij (ht:ij∈T) : 0 < ij.1*ij.2 ∧ ij.1*ij.2 ≤ X^2:=by
    obtain ⟨h₁,h₂⟩:=mem_product.mp (mem_filter.mp ht).1
    exact ⟨Nat.mul_pos (hs _ h₁).1 (hs _ h₂).1,by rw [sq];exact Nat.mul_le_mul (hs _ h₁).2 (hs _ h₂).2⟩
  have hlabel ij (ht:ij∈T):label ij∈range (X^2/d+1):=mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (prop _ ht).2))
  have hcnt (j:ℕ) : (T.filter (fun v=>label v=j)).card≤D:=by
    let Tj:=T.filter (fun v=>label v=j)
    by_cases hne:Tj.Nonempty
    · obtain ⟨v,hv⟩:=hne
      let k:=v.1*v.2
      have hp:=prop v (mem_filter.mp hv).1
      have same (r:ℕ×ℕ) (hr:r∈Tj):r.1*r.2=k:=by
        have eq:=((mem_filter.mp (mem_filter.mp hr).1).2).trans ((mem_filter.mp (mem_filter.mp hv).1).2).symm
        rw [ZMod.natCast_eq_natCast_iff'] at eq
        have hq : r.1*r.2/d=k/d := (mem_filter.mp hr).2.trans (mem_filter.mp hv).2.symm
        calc
          _ = r.1*r.2%d + d*(r.1*r.2/d) := (Nat.mod_add_div ..).symm
          _ = k%d+d*(k/d) := by rw [eq,hq]
          _ = _ := Nat.mod_add_div ..
      let f (r:Tj):k.divisors:=⟨r.val.1,Nat.mem_divisors.mpr ⟨⟨r.val.2,(same r.val r.prop).symm⟩,hp.1.ne'⟩⟩
      have inj:Function.Injective f:=by
        intro r t e
        have he:r.val.1=t.val.1:=congrArg Subtype.val e
        have hi:0<t.val.1:=(hs _ (mem_product.mp (mem_filter.mp (mem_filter.mp t.prop).1).1).1).1
        have ep: r.val.1*r.val.2=t.val.1*t.val.2:=(same r.val r.prop).trans (same t.val t.prop).symm
        rw [he] at ep
        exact Subtype.ext (Prod.ext he (Nat.eq_of_mul_eq_mul_left hi ep))
      have h:Tj.card≤k.divisors.card:=by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
      exact h.trans (hD k hp.1 hp.2)
    · have h:Tj=∅:=not_nonempty_iff_eq_empty.mp hne
      change Tj.card≤D;rw [h];simp
  change T.card≤_
  rw [card_eq_sum_card_fiberwise hlabel]
  apply (sum_le_sum (fun j _=>hcnt j)).trans_eq
  simp

noncomputable def asUnit (d n:ℕ) : (ZMod d)ˣ :=
  if h:IsUnit (n:ZMod d) then h.unit else 1

theorem asUnit_coe {n:ℕ} (hn:n.Coprime d) : (asUnit d n:ZMod d)=(n:ZMod d) := by
  have h:IsUnit (n:ZMod d):= (ZMod.isUnit_iff_coprime ..).mpr hn
  simp [asUnit,h]
/-- Unconditional four-character average for every finite Dirichlet
polynomial on [1,X], any coefficient/cutoff/twist. -/
theorem arithmetic_fourth {X D:ℕ} (s:Finset ℕ) (hs:∀ i ∈ s, 0 < i ∧ i ≤ X ∧ i.Coprime d)
    (hD:∀j,0<j → j≤X^2 → j.divisors.card≤D) (a:ℕ→ℂ) :
    (∑ ψ:DirichletCharacter ℂ d,‖∑ i∈s,a i*ψ (i:ZMod d)‖^4)≤
      d.totient*((X^2/d+1)*D:ℕ)*(∑ i∈s,‖a i‖^2)^2 := by
  have hK (z:(ZMod d)ˣ) : ((s×ˢs).filter fun ij=>asUnit d ij.1*asUnit d ij.2=z).card≤(X^2/d+1)*D:=by
    apply le_trans (card_le_card (t:=((s×ˢs).filter (fun ij=>((ij.1*ij.2:ℕ):ZMod d)=(z:ZMod d)))) ?_) (arithmetic_collisions (d:=d) s (fun i hi=>⟨(hs i hi).1,(hs i hi).2.1⟩) hD (z:ZMod d))
    intro ij hij
    obtain ⟨ht,he⟩:=mem_filter.mp hij
    have h:=congrArg (fun t:(ZMod d)ˣ=>(t:ZMod d)) he
    simp only [Units.val_mul,asUnit_coe (hs _ (mem_product.mp ht).1).2.2,asUnit_coe (hs _ (mem_product.mp ht).2).2.2] at h
    exact mem_filter.mpr ⟨ht,by simpa only [Nat.cast_mul] using h⟩
  have h:=fourth_le s (asUnit d) a _ hK
  have e (ψ:DirichletCharacter ℂ d) : poly s (asUnit d) a ψ=∑ i∈s,a i*ψ (i:ZMod d):=by
    unfold poly;apply sum_congr rfl;intro i hi;rw [asUnit_coe (hs i hi).2.2]
  simpa only [e] using h
end
end PetrowYoungDirichletPoly
#print axioms PetrowYoungDirichletPoly.arithmetic_fourth