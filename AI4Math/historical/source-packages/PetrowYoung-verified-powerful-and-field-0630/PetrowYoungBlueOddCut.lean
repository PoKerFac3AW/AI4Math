import PetrowYoungBlueCoalescedFiber
import PetrowYoungBlueOddRootCount
import PetrowYoungBlueAllContent
open PetrowYoungBalancedDigit PetrowYoungOddComplete PetrowYoungContent PetrowYoungDepth
open Finset Polynomial
open scoped Classical
namespace PetrowYoungCoalesced
noncomputable section
set_option maxHeartbeats 850000
/-- Translation averaging permits removal of nonstationary base points
without choosing a system of representatives for their cosets. -/
theorem averaged_cut {Q M:ℕ} [NeZero Q] [NeZero M] (f:ZMod Q→ℂ)
    (hn:∀ x,‖f x‖≤1) (shift:ZMod M→ZMod Q) (T:Finset (ZMod Q))
    (hz:∀ x,x∉T→(∑ j:ZMod M,f (x+shift j))=0) :
    ‖∑ x:ZMod Q,f x‖≤(T.card:ℝ):=by
  classical
  let S x:=∑ j:ZMod M,f (x+shift j)
  have he:(∑ x:ZMod Q,S x)=(M:ℂ)*(∑ x:ZMod Q,f x):=by
    dsimp [S];rw [sum_comm]
    have e (j:ZMod M):(∑ x:ZMod Q,f (x+shift j))=∑ x:ZMod Q,f x:=Equiv.sum_comp (Equiv.addRight (shift j)) f
    simp_rw [e];simp [ZMod.card,nsmul_eq_mul]
  have hsub:(∑ x∈T,S x)=∑ x:ZMod Q,S x:=sum_subset (subset_univ _) (fun x _ hx=>hz x hx)
  have hS x:‖S x‖≤(M:ℝ):=by
    calc
      _ ≤ ∑ j:ZMod M,‖f (x+shift j)‖:=norm_sum_le _ _
      _ ≤ ∑ _j:ZMod M,(1:ℝ):=sum_le_sum (fun j _=>hn _)
      _ = _ :=by simp [ZMod.card]
  have hb:(M:ℝ)*‖∑ x:ZMod Q,f x‖≤(M:ℝ)*(T.card:ℝ):=by
    calc
      _ = ‖(M:ℂ)*(∑ x:ZMod Q,f x)‖:=by simp
      _ = ‖∑ x∈T,S x‖:=by rw [hsub,he]
      _ ≤ ∑ x∈T,‖S x‖:=norm_sum_le _ _
      _ ≤ ∑ _x∈T,(M:ℝ):=sum_le_sum (fun x _=>hS x)
      _ = _ :=by simp [mul_comm]
  exact le_of_mul_le_mul_left hb (by exact_mod_cast NeZero.pos M)

lemma wronskian {R:Type*} [CommRing R] (a b c d:R):
    W a b c d=(G a b).derivative*G c d-G a b*(G c d).derivative:=by
  have h2:C (2:R)=(2:R[X]):=map_ofNat C 2
  simp [W,G,derivative_mul,h2];ring

theorem active_count {m:ℕ} [NeZero m] (a b c d:ℤ) (T:Finset (ZMod m))
    (hT:∀ x∈T,(W (a:ZMod m) b c d).eval x=0 ∧ IsUnit (quad (c:ZMod m) d x)) :
    ∃ g:ℕ,g∣m ∧ (g:ℤ)∣c+d-a-b ∧ (g:ℤ)∣a*b-c*d ∧ T.card≤(8*3^m.primeFactors.card)*g:=by
  obtain ⟨g,n,hg,hn,he,A,B,u,v,w,hA,hB,hbez⟩:=PetrowYoungGlobal.reduce m (NeZero.pos m) (c+d-a-b) (a*b-c*d)
  refine ⟨g,⟨n,he.trans (Nat.mul_comm ..)⟩,⟨A,hA⟩,⟨B,hB⟩,?_⟩
  letI :NeZero n:=⟨hn.ne'⟩
  have hfac:G (a:ZMod m) b-G (c:ZMod m) d=C (g:ZMod m)*lin (A:ZMod m) B:=by
    have hA':(c:ZMod m)+d-a-b=(g:ZMod m)*A:=by exact_mod_cast congrArg (fun z:ℤ=>(z:ZMod m)) hA
    have hB':(a:ZMod m)*b-c*d=(g:ZMod m)*B:=by exact_mod_cast congrArg (fun z:ℤ=>(z:ZMod m)) hB
    simp only [PetrowYoungUnbounded.diff,hA',hB',lin,map_mul];ring
  have hW:=PetrowYoungContent.split hfac
  have hc:=PetrowYoungAllSquare.normalized_all hg he A B u v w c d hbez T (fun x hx=>by
    obtain ⟨hy,hu⟩:=hT x hx
    rw [wronskian,hW,Polynomial.eval_mul,Polynomial.eval_C] at hy
    exact ⟨hy,by simpa [G,quad] using hu⟩)
  have hsub:n.primeFactors⊆m.primeFactors:=by
    intro l hl;exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hl,
      (Nat.dvd_of_mem_primeFactors hl).trans ⟨g,he⟩,NeZero.ne m⟩
  exact hc.trans (Nat.mul_le_mul_right g (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide:0<3) (card_le_card hsub))))
end
end PetrowYoungCoalesced
#print axioms PetrowYoungCoalesced.active_count
#print axioms PetrowYoungCoalesced.averaged_cut