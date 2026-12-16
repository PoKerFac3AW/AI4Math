import BlueNearCell
open Finset AnalyticNumberTheory.SieveMethods TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section
open scoped Classical

theorem denom_sum (N P U : ℕ) (f : Fr → ℝ) (hu : U ≤ N) :
    (∑ p ∈ fareyPairs N, if p.1 ∈ Ioc P U then f p else 0) =
      ∑ q ∈ Ioc P U, ∑ p ∈ frs q, f p := by
  have e : ((fareyPairs N).filter fun p => p.1 ∈ Ioc P U) = (Ioc P U).biUnion frs := by
    ext p
    rw [mem_filter, fareyPairs,mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨⟨q,hq,t⟩,hb⟩
      refine ⟨q,?_,t⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp t
      exact hb
    · rintro ⟨q,hq,t⟩
      have g := mem_Ioc.mp hq
      refine ⟨⟨q,mem_Icc.mpr (by omega),t⟩,?_⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp t
      exact hq
  rw [← sum_filter,e,sum_biUnion]
  intro q _ r _ hqr
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,a⟩ := mem_image.mp hy
  exact hqr (Prod.mk.inj a).1.symm

def guardDen (P Q T U : ℕ) (p r : Fr) : Prop :=
  p.1 ∈ Ioc P U ∧ r.1 ∈ Ioc P U ∧ p.1 ≠ r.1 ∧ Q < max p.1 r.1 ∧ T < p.1*r.1

lemma freq_narrow (N X M h P Q T U : ℕ) (hu : U ≤ N) (hx : 2*h ≤ X) :
    freq N X M h (guardDen P Q T U) = narrowed N X M h P Q T U := by
  let g (p r : Fr) := if p.1 ≠ r.1 ∧ Q < max p.1 r.1 ∧ T < p.1*r.1 then cell N X M h p r else 0
  have step (p : Fr) : (∑ r ∈ fareyPairs N, if guardDen P Q T U p r then cell N X M h p r else 0) =
      if p.1 ∈ Ioc P U then ∑ b ∈ Ioc P U, ∑ r ∈ frs b, g p r else 0 := by
    by_cases t : p.1 ∈ Ioc P U
    · rw [ite_eq_left t,← denom_sum N P U (g p) hu]
      refine sum_congr rfl fun r _ => ?_
      by_cases u : r.1 ∈ Ioc P U <;> simp [guardDen,g,t,u]
    · simp [guardDen,t]
  unfold freq narrowed
  simp_rw [step]
  rw [denom_sum N P U _ hu]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have za := mem_Ioc.mp ha
  have zb := mem_Ioc.mp hb
  rw [cell_pack N X M h a b (by omega) (by omega) hx]
  have v (p r : Fr) (hp : p ∈ frs a) (hr : r ∈ frs b) :
      g p r = if a ≠ b ∧ Q < max a b ∧ T < a*b then cell N X M h p r else 0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    simp [g]
  by_cases t : a ≠ b ∧ Q < max a b ∧ T < a*b
  · rw [ite_eq_left t]
    exact sum_congr rfl fun p hp => sum_congr rfl fun r hr => by rw [v p r hp hr,ite_eq_left t]
  · rw [ite_eq_right t]
    exact sum_eq_zero fun p hp => sum_eq_zero fun r hr => by rw [v p r hp hr,ite_eq_right t]

def farFreq (N X M h P Q T U : ℕ) :=
  freq N X M h (fun p r => guardDen P Q T U p r ∧ ¬ localEdge N p r)

theorem freq_cost (N X M h P Q T U : ℕ) (hn : 2 ≤ N) (hm : M ≤ N) (hu : U ≤ N) (hx : 2*h ≤ X) :
    |narrowed N X M h P Q T U - farFreq N X M h P Q T U| ≤ 6860 * Real.exp 6 * N * h * Real.log N := by
  rw [← freq_narrow N X M h P Q T U hu hx]
  exact remove_local N X M h (guardDen P Q T U) hn hm
end
end BlueMobius
#print axioms BlueMobius.freq_cost