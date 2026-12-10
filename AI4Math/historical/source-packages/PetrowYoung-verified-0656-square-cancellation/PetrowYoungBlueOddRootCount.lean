import PetrowYoungBlueBalancedZero
open Finset Polynomial PetrowYoungBalancedDigit PetrowYoungHensel
open scoped Classical
namespace PetrowYoungOddComplete
noncomputable section
set_option maxHeartbeats 850000
variable {R S:Type*} [CommRing R] [CommRing S]
def W (a b c d:R):R[X]:=C (a+b-c-d)*X^2+C (2*(c*d-a*b))*X+C (a*b*(c+d)-(a+b)*c*d)
lemma eval_W (a b c d x:R) : (W a b c d).eval x=PetrowYoungBalancedDigit.slope a b x*quad c d x-quad a b x*PetrowYoungBalancedDigit.slope c d x:=by
  simp [W,quad,PetrowYoungBalancedDigit.slope];ring
lemma eval_W' (a b c d x:R) : (W a b c d).derivative.eval x=2*(quad c d x-quad a b x):=by
  simp [W,quad,derivative_mul];ring
@[simp] lemma mapW (π:R→+*S) (a b c d:R): (W a b c d).map π=W (π a) (π b) (π c) (π d):=by
  simp [W,map_ofNat]
lemma degree_W (a b c d:R) : (W a b c d).natDegree≤2:=by unfold W;compute_degree

theorem count {p k:ℕ} [Fact p.Prime] [NeZero (p^k)] (hk:0<k) (h2:(2:ZMod p)≠0)
    (a b c d:ZMod (p^k)) (hd:let π:=down p k hk;π (a+b)≠π (c+d) ∨ π (a*b)≠π (c*d)) :
    (univ.filter (fun z:ZMod (p^k)=>(W a b c d).eval z=0 ∧ down p k hk (quad a b z)≠0 ∧ down p k hk (quad c d z)≠0)).card≤2:=by
  let π:=down p k hk
  let T:=univ.filter (fun z:ZMod (p^k)=>(W a b c d).eval z=0 ∧ π (quad a b z)≠0 ∧ π (quad c d z)≠0)
  have hs (z) (hz:z∈T) : (W a b c d).eval z=0 ∧ π ((W a b c d).derivative.eval z)≠0 :=by
    obtain ⟨h0,hu,hv⟩:=(mem_filter.mp hz).2
    refine ⟨h0,?_⟩
    intro hh
    rw [eval_W',map_mul,map_ofNat,map_sub] at hh
    have he : π (quad c d z)=π (quad a b z):=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
    have h:=congrArg π h0
    rw [eval_W,map_sub,map_mul,map_mul,map_zero,sub_eq_zero,he] at h
    have h1:π (PetrowYoungBalancedDigit.slope a b z)=π (PetrowYoungBalancedDigit.slope c d z):=mul_right_cancel₀ hu (h.trans (mul_comm ..))
    simp only [PetrowYoungBalancedDigit.slope,map_sub,map_mul,map_ofNat] at h1
    have e:π a+π b=π c+π d:=by linear_combination -h1
    simp only [quad,map_mul,map_sub] at he
    have e':π a*π b=π c*π d:=by linear_combination -he+(π z)*e
    rcases hd with hd|hd
    · exact hd (by simpa only [map_add] using e)
    · exact hd (by simpa only [map_mul] using e')
  exact (active_count hk (W a b c d) T hs).trans (by rw [mapW];exact degree_W ..)
end
end PetrowYoungOddComplete
#print axioms PetrowYoungOddComplete.count