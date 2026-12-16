import TriangleSharpSym
import BlueCenteredPhysical
open Finset BlueCenteredPhysical
namespace TriangleSharp
noncomputable section

def accum (N : ℕ) := ∑ i ∈ range (N+1), tri i raw raw

lemma accum_zero : accum 0 = 0 := by simp [accum,tri]
lemma accum_step (n : ℕ) : accum (n+1) = accum n + tri (n+1) raw raw := by
  unfold accum; rw [sum_range_succ]

lemma smooth_eq (N h : ℕ) : smooth raw N h = accum N - accum (N-h) := by
  induction h with
  | zero => simp [smooth]
  | succ h ih =>
    have box : tri (N-h) raw raw = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
        if a+b ≤ N-h then raw a * raw b else 0 := by
      have e (a : ℕ) : (Icc 1 N).filter (fun b => a+b ≤ N-h) = Icc 1 (N-h-a) := by
        ext; simp; omega
      simp_rw [← sum_filter,e]
      exact sum_subset (Icc_subset_Icc le_rfl (Nat.sub_le _ _)) (by
        intro a ha hb
        simp only [mem_Icc] at ha hb
        simp [show N-h-a=0 by omega])
    have d : smooth raw N (h+1) = smooth raw N h + tri (N-h) raw raw := by
      rw [box]; unfold smooth
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b hb => ?_
      have := (mem_Icc.mp ha).1
      split
      · rw [show min (h+1) (N+1-a-b) = min h (N+1-a-b)+1 by omega]
        push_cast; ring
      · rw [show min (h+1) (N+1-a-b) = min h (N+1-a-b) by omega,add_zero]
    rw [d,ih]
    by_cases hh : h < N
    · have t := accum_step (N-(h+1))
      rw [show N-(h+1)+1=N-h by omega] at t
      linarith
    · simp [show N-h=0 by omega,show N-(h+1)=0 by omega,tri]

def mean (N h : ℕ) := (accum (N+h)-accum (N-h))/(2*h)
def band (N h : ℕ) := (corr raw N h - corr raw (N+2*h) h)/(4*h)

theorem doubling (N h : ℕ) : mean N h = band N h + mean N (2*h) := by
  unfold mean band
  simp only [reflect,smooth_eq,show N+2*h-h=N+h by omega,Nat.add_sub_cancel]
  push_cast
  by_cases e : h = 0
  · simp [e]
  field_simp
  ring

theorem cascade (N H k : ℕ) :
    mean N H = (∑ j ∈ range k, band N (2^j*H)) + mean N (2^k*H) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_assoc,ih,pow_succ',mul_assoc,← doubling]

end
end TriangleSharp
#print axioms TriangleSharp.cascade
