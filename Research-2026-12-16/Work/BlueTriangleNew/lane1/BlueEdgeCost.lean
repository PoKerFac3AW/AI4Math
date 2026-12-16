import BlueEndpointCut
import BlueUnionTarget
open Finset TriangleSharp BlueCenteredPhysical TriangleSpectrum
namespace BlueMobius
noncomputable section

def edgeCost (C : ℝ) := 3*(256*C+980*Real.exp 6+128)

lemma edge_cost (N X M h P Q T D : ℕ) (C : ℝ)
    (hn : 3 ≤ N) (hp : 1 ≤ P) (hp' : P ≤ h) (hh : h ≤ N)
    (hs : P^3 ≤ N*h) (hD : 2*D ≤ N) (he : D^4 ≤ N^3) (ha : P ≤ N-D)
    (hb : Q ≤ N-D) (hg : T ≤ N-D)
    (hx : 2*h+1 ≤ X) (hm : M ≤ N) (hc : 0 ≤ C) (s : SelbergInput C) :
    |survivor N X M h P Q T - narrowed N X M h P Q T (N-D)| ≤
      edgeCost C*N*h*Real.log N := by
  let A := packSum N X h (Ioc P N)
  let B := packSum N X h (Ioc (N-D) N)
  let u := 1+Real.log N
  have hl := log_lower N (by omega)
  have hu : 1 ≤ u := by unfold u; linarith
  have hu' : u ≤ 3*Real.log N := by unfold u; linarith
  have hv : 0 < u := by linarith
  have ex : packSum N X h (Ioc P (N-D)) = fun i => A i - B i := by
    funext i
    unfold A B packSum
    have e : Ioc P N = Ioc P (N-D) ∪ Ioc (N-D) N := by ext x; simp; omega
    have d : Disjoint (Ioc P (N-D)) (Ioc (N-D) N) := by
      apply disjoint_left.mpr
      intro x a b
      exact (not_lt.mpr (mem_Ioc.mp a).2) (mem_Ioc.mp b).1
    rw [e,sum_union d,add_sub_cancel_right]
  have c : cv A A M - cv (fun i => A i-B i) (fun i => A i-B i) M = 2*cv A B M - cv B B M := by
    have z := cv_swap A B M
    unfold cv at *
    simp only [sub_mul,mul_sub,sum_sub_distrib]
    linarith
  have pb : power2 B M ≤ 64*N*h := (power_mono _ hm).trans (endpoint_energy _ _ _ _ (by omega) hD he)
  have pa : power2 A M ≤ (256*C+784*Real.exp 6)*u^2*N*h :=
    tail_power N X h P M C hn hp hp' hh hs hx hm hc s
  have w : 2*|cv A B M| ≤ (256*C+784*Real.exp 6+64)*N*h*u := by
    apply le_of_mul_le_mul_left _ hv
    rw [← mul_assoc,mul_comm u]
    apply (cv_young A B M u hv.le).trans
    apply (add_le_add pa (mul_le_mul_of_nonneg_left pb (sq_nonneg u))).trans
    exact le_of_eq (by ring)
  have v : |cv B B M| ≤ 64*N*h*u := by
    linarith [cv_young B B M 1 (by norm_num),mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 64*(N:ℝ)*h)]
  have y : |upperDiag N X M h P (N-D)| ≤ 4*N*h*(49*Real.exp 6*u) :=
    (upper_diag_cost N X M h P (N-D) hm).trans
      (mul_le_mul_of_nonneg_left (true_weight N) (by positivity))
  rw [edge_difference N X M h P Q T (N-D) (by omega) hb hg,ex,c]
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]) v)) y).trans
  unfold edgeCost
  linarith [mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ (256*C+980*Real.exp 6+128)*N*h)]

end
end BlueMobius
#print axioms BlueMobius.edge_cost