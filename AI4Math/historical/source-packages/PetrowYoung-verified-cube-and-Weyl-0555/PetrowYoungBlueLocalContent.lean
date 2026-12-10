import PetrowYoungBlueDepth
open Finset Polynomial PetrowYoungHensel PetrowYoungContent PetrowYoungDepth
open scoped Classical
namespace PetrowYoungLocalContent
noncomputable section
set_option maxHeartbeats 750000

lemma map_G {R S:Type*} [CommRing R] [CommRing S] (ρ:R→+*S) (c d:R) :
    (G c d).map ρ=G (ρ c) (ρ d) := by simp [G]
lemma map_normalized {R S:Type*} [CommRing R] [CommRing S] (ρ:R→+*S) (a b c d:R) :
    (normalized a b c d).map ρ=normalized (ρ a) (ρ b) (ρ c) (ρ d) := by
  simp [normalized,G,lin,←Polynomial.derivative_map]
lemma degree {K:Type*} [Field K] (a b c d:K) : (normalized a b c d).natDegree≤3 := by
  have hg:(G c d).natDegree≤2 := by
    unfold G
    exact (natDegree_mul_le ..).trans (by simp)
  have hl:(lin a b).natDegree≤1 := by
    unfold lin;apply (natDegree_add_le ..).trans
    apply max_le
    · exact (natDegree_mul_le ..).trans (by simp)
    · simp
  unfold normalized
  apply (natDegree_sub_le ..).trans
  apply max_le
  · exact (natDegree_mul_le ..).trans (by simpa using hg.trans (by decide:2≤3))
  · exact (natDegree_mul_le ..).trans (by have := natDegree_derivative_le (G c d);omega)

/-- Every normalized odd-prime-power active-root budget costs at most
3 p^e, where e is the truncated common valuation of the two coefficient
differences. Holds without an upper bound on the original shift box. -/
theorem normalized_cost {p k l e:ℕ} [Fact p.Prime] [NeZero (p^k)] [NeZero (p^l)]
    (h2:(2:ZMod p)≠0) (hl:0<l) (he:k=l+e)
    (a b c d:ℤ) (hn:¬(p:ℤ)∣a ∨ ¬(p:ℤ)∣b) (T:Finset (ZMod (p^k)))
    (ht:∀x∈T, (p^e:ℕ)*(normalized (a:ZMod (p^k)) b c d).eval x=0 ∧
      IsUnit ((G (c:ZMod (p^k)) d).eval x)) :
    T.card≤3*p^e := by
  let ρ : ZMod (p^k)→+*ZMod (p^l) := ZMod.castHom (pow_dvd_pow _ (by omega:l≤k)) _
  let π:=down p l hl
  let P:=(normalized (a:ZMod (p^l)) b c d)
  let G0:=(G (c:ZMod (p^l)) d)
  have hk:p^k=p^l*p^e := by rw [he,pow_add]
  have hJ:=image_cost hk ρ T
  have hd (y) (hy:y∈T.image ρ) : P.eval y=0 ∧ π (P.derivative.eval y)≠0 := by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    obtain ⟨hz,hu⟩:=ht x hx
    have hpos:0<p^e := pow_pos (Fact.out:p.Prime).pos _
    have hz' := cancel_content hpos hk ρ hz
    have hmap : P.eval (ρ x)=0 := by
      rw [←Polynomial.eval_map_apply,map_normalized,map_intCast,map_intCast,map_intCast,map_intCast] at hz'
      exact hz'
    have hu' : IsUnit (G0.eval (ρ x)) := by
      have hh:=hu.map ρ
      rw [←Polynomial.eval_map_apply,map_G,map_intCast,map_intCast] at hh
      exact hh
    have hP : P.map π=normalized (a:ZMod p) b c d := by
      simp only [P,map_normalized,map_intCast]
    have hG : G0.map π=G (c:ZMod p) d := by simp only [G0,map_G,map_intCast]
    refine ⟨hmap,?_⟩
    rw [←Polynomial.eval_map_apply,←Polynomial.derivative_map,hP]
    apply nonsingular h2 _ _ _
    · simpa only [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd] using hn
    · rw [←hG,Polynomial.eval_map_apply];exact (hu'.map π).ne_zero
    · rw [←hP,Polynomial.eval_map_apply,hmap,map_zero]
  have hh:=active_count hl P (T.image ρ) hd
  have hpD:(P.map π).natDegree≤3 := by simp only [P,map_normalized,map_intCast];apply degree
  exact hJ.trans (Nat.mul_le_mul_right _ (hh.trans hpD))
end
end PetrowYoungLocalContent
#print axioms PetrowYoungLocalContent.normalized_cost