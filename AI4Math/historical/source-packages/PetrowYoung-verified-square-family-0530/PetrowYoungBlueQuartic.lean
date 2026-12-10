import PetrowYoungBlueActive
open Finset Polynomial PetrowYoungLocal PetrowYoungStationary PetrowYoungHensel PetrowYoungMoment
open scoped Classical
namespace PetrowYoungFourth
noncomputable section
set_option maxHeartbeats 800000

theorem reduced_solitary {p B r:ℕ} [Fact p.Prime] (hB:B≤p) (v:Positions r→Fin B) (hv:¬exceptional v) :
    shiftedProd (fun j:Fin r=>((v (.inl j)).val:ZMod p)) ≠
      shiftedProd (fun j:Fin r=>((v (.inr j)).val:ZMod p)) := by
  classical
  have hi : ∃ i,∀ j,j≠i → v j≠v i := by
    by_contra! h;apply hv;intro i;obtain ⟨j,hj,h⟩:=h i;exact ⟨j,hj.symm,h.symm⟩
  obtain ⟨i,hi⟩:=hi
  have huv (j) (hj:j≠i) : ((v j).val:ZMod p) ≠ ((v i).val:ZMod p) := by
    intro ee;apply hi j hj;apply Fin.ext
    simpa only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ((v j).isLt.trans_le hB),
      Nat.mod_eq_of_lt ((v i).isLt.trans_le hB)] using ee
  intro he
  let x:ZMod p:=(v i).val
  have hh:=congrArg (eval x) he
  simp only [shiftedProd,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hh
  cases i with
  | inl i =>
    have hz: (∏ j:Fin r, (x-((v (.inl j)).val:ZMod p)))=0 :=
      Finset.prod_eq_zero (mem_univ i) (by simp [x])
    have hne: (∏ j:Fin r, (x-((v (.inr j)).val:ZMod p)))≠0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (Ne.symm (huv (.inr j) (by simp)))
    exact hne (hh.symm.trans hz)
  | inr i =>
    have hz: (∏ j:Fin r, (x-((v (.inr j)).val:ZMod p)))=0 :=
      Finset.prod_eq_zero (mem_univ i) (by simp [x])
    have hne: (∏ j:Fin r, (x-((v (.inl j)).val:ZMod p)))≠0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (Ne.symm (huv (.inl j) (by simp)))
    exact hne (hh.trans hz)

/-- Sharp square-root cancellation in a nonexceptional quartic correlation
modulo any even prime power p^(2k), without a smoothness assumption, for
the whole shift box 0≤v<B≤p at every odd prime. -/
theorem lifted_quartic {p k B:ℕ} [Fact p.Prime] [NeZero (p^k)] [NeZero ((p^k)^2)]
    (hk:0<k) (hm:1<p^k) (h2:(2:ZMod p)≠0) (hB:B≤p)
    (χ:DirichletCharacter ℂ ((p^k)^2)) (hc:χ.IsPrimitive) (v:Positions 2→Fin B) (hv:¬exceptional v) :
    ‖corr χ v‖ ≤ 4*(p^k:ℕ) := by
  classical
  let m:=p^k
  let π:=down p k hk
  let a (j:Fin 2) : ZMod p := (v (.inl j)).val
  let b (j:Fin 2) : ZMod p := (v (.inr j)).val
  let F:=shiftedProd (fun j:Fin 2=>shift (p:=m) (v (.inl j)))
  let G:=shiftedProd (fun j:Fin 2=>shift (p:=m) (v (.inr j)))
  let W:=(F.derivative*G-F*G.derivative).map (red m)
  let P:=F.map (red m)
  let Q:=G.map (red m)
  let T:=univ.filter (fun z:ZMod m => W.eval z=0 ∧ IsUnit (P.eval z) ∧ IsUnit (Q.eval z))
  have hP:P.map π=shiftedProd a := by simp only [P,F,mapped_shiftedProd,a,shift,map_natCast]
  have hQ:Q.map π=shiftedProd b := by simp only [Q,G,mapped_shiftedProd,b,shift,map_natCast]
  have hW : W.map π=wr (shiftedProd a) (shiftedProd b) := by
    unfold W wr
    simp only [Polynomial.map_sub,Polynomial.map_mul,←Polynomial.derivative_map,←hP,←hQ,P,Q]
  have hA:shiftedProd a=quadratic (a 0) (a 1) := by simp only [quadratic,shiftedProd,Fin.prod_univ_two]
  have hD:shiftedProd b=quadratic (b 0) (b 1) := by simp only [quadratic,shiftedProd,Fin.prod_univ_two]
  have hne : shiftedProd a≠shiftedProd b := reduced_solitary hB v hv
  have hsimple (z) (hz:z∈T) : W.eval z=0 ∧ π (W.derivative.eval z)≠0 := by
    obtain ⟨h0,hu,_⟩:=(mem_filter.mp hz).2
    refine ⟨h0,?_⟩
    intro hbad
    apply hne
    rw [hA,hD]
    apply quadratic_rigidity h2 (x:=π z)
    · rw [←hA,←hP,Polynomial.eval_map_apply]
      exact (hu.map π).ne_zero
    · rw [←hA,←hD,←hW,Polynomial.eval_map_apply,h0,map_zero]
    · rw [←hA,←hD,←hW,Polynomial.derivative_map,Polynomial.eval_map_apply,hbad]
  have hcount := active_count hk W T hsimple
  have hdg : (W.map π).natDegree ≤ 4 := by
    rw [hW];unfold wr
    have h₁ : (shiftedProd a).natDegree≤2 := by simpa using shiftedProd_degree a
    have h₂ : (shiftedProd b).natDegree≤2 := by simpa using shiftedProd_degree b
    have h₃ := natDegree_derivative_le (shiftedProd a)
    have h₄ := natDegree_derivative_le (shiftedProd b)
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_mul_le ..).trans (by omega))
      ((natDegree_mul_le ..).trans (by omega)))
  have hbudget := active_budget hm χ hc F G
  change ‖corr χ v‖≤(T.card:ℝ)*m at hbudget
  exact hbudget.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount.trans hdg) (Nat.cast_nonneg m))
end
end PetrowYoungFourth
#print axioms PetrowYoungFourth.lifted_quartic
