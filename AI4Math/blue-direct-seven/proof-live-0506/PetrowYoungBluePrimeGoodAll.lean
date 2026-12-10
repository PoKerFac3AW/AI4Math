import PetrowYoungBlueSingletonWeil
open Finset Polynomial PetrowYoungSingleton PetrowYoungField PetrowYoungCRT PetrowYoungBalancedDigit PetrowYoungWeights PetrowYoungGeneral PetrowYoungMoment PetrowYoungLocal
open scoped Classical
namespace PetrowYoungAll
noncomputable section
set_option maxHeartbeats 1350000
def quartic {p:ℕ} [NeZero p] (χ:DirichletCharacter ℂ p) (a b c d:ZMod p):ℂ:=
  ∑x:ZMod p,χ (quad a b x)/χ (quad c d x)
lemma swap_start {p:ℕ} [NeZero p] (χ:DirichletCharacter ℂ p) (a b c d:ZMod p):
    quartic χ a b c d=quartic χ b a c d:=by
  unfold quartic;apply sum_congr rfl;intro x _;simp only [quad,mul_comm (x-b) (x-a)]
lemma swap_sides {p:ℕ} [NeZero p] (χ:DirichletCharacter ℂ p) (a b c d:ZMod p):
    quartic χ a b c d=quartic (χ⁻¹) c d a b:=by
  unfold quartic;apply sum_congr rfl;intro x _;simp [MulChar.inv_apply_eq_inv',div_eq_mul_inv,mul_comm]

theorem prime_good {p:ℕ} [hp:Fact p.Prime] : Good p 2 48:=by
  intro B χ hc v i hi
  let f (j:Positions 2):=w p (v i) (v j)
  let J:=∏ j∈univ.erase i,f j
  have j0:0<J:=Finset.prod_pos (fun j hj=>by dsimp [f,w];rw [if_neg (hi j (mem_erase.mp hj).1)];exact Nat.gcd_pos_of_pos_left _ hp.out.pos)
  have j1:(1:ℝ)≤(J:ℝ):=by exact_mod_cast j0
  have p1:(1:ℝ)≤Real.sqrt p:=by rw [←Real.sqrt_one];exact Real.sqrt_le_sqrt (by exact_mod_cast hp.out.pos : (1:ℝ)≤p)
  change ‖corrQ χ v‖≤48*Real.sqrt (p:ℝ)*(J:ℝ)
  have triv (jp:p≤J):‖corrQ χ v‖≤48*Real.sqrt (p:ℝ)*(J:ℝ):=by
    apply (trivialQ χ v).trans
    have j:(p:ℝ)≤J:=by exact_mod_cast jp
    exact j.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
  by_cases small:p<3
  · have pp:p=2:=by have :=hp.out.two_le;omega
    apply (trivialQ χ v).trans
    have h:48*Real.sqrt (p:ℝ)≤48*Real.sqrt (p:ℝ)*(J:ℝ):=le_mul_of_one_le_right (by positivity) j1
    apply le_trans ?_ h
    have hh:(p:ℝ)≤2:=by exact_mod_cast (show p≤2 by omega)
    linarith
  let t (j:Positions 2):ZMod p:=(v j).val
  by_cases sep:∀j,j≠i→t j≠t i
  · have hχ:χ≠1:=by
      intro h;subst χ;have hh: (1:DirichletCharacter ℂ p).conductor=p:=hc
      rw [DirichletCharacter.conductor_one] at hh;omega
    have src (A B C D:ZMod p) (h₁:B≠A) (h₂:C≠A) (h₃:D≠A) (χ':DirichletCharacter ℂ p) (h:χ'≠1):
        ‖quartic χ' A B C D‖≤1+2*Real.sqrt p:=simple_prime (by omega) A B C D h₁ h₂ h₃ χ' h
    let a:=t (.inl 0);let b:=t (.inl 1);let c:=t (.inr 0);let d:=t (.inr 1)
    have he:corrQ χ v=quartic χ a b c d:=by rw [as_terms];simp [term,quartic,Fin.prod_univ_two,quad,a,b,c,d,t]
    rw [he]
    apply le_trans (b:=1+2*Real.sqrt p)
    · cases i with
      | inl i=>fin_cases i
               · exact src _ _ _ _ (sep (.inl 1) (by decide)) (sep (.inr 0) (by decide)) (sep (.inr 1) (by decide)) χ hχ
               · rw [swap_start];exact src _ _ _ _ (sep (.inl 0) (by decide)) (sep (.inr 0) (by decide)) (sep (.inr 1) (by decide)) χ hχ
      | inr i=>fin_cases i
               · rw [swap_sides];exact src _ _ _ _ (sep (.inr 1) (by decide)) (sep (.inl 0) (by decide)) (sep (.inl 1) (by decide)) χ⁻¹ (inv_ne_one.mpr hχ)
               · rw [swap_sides,swap_start];exact src _ _ _ _ (sep (.inr 0) (by decide)) (sep (.inl 0) (by decide)) (sep (.inl 1) (by decide)) χ⁻¹ (inv_ne_one.mpr hχ)
    · apply le_trans (b:=48*Real.sqrt (p:ℝ)) (by linarith);exact le_mul_of_one_le_right (by positivity) j1
  · push_neg at sep
    obtain ⟨j,hne,he⟩:=sep
    have hcast: (v j).val ≡ (v i).val [MOD p]:=(ZMod.natCast_eq_natCast_iff ..).mp he
    have hd:p∣Nat.dist (v i).val (v j).val:=by
      by_cases h:(v i).val≤(v j).val
      · rw [Nat.dist_eq_sub_of_le h];exact (Nat.modEq_iff_dvd' h).mp hcast.symm
      · rw [Nat.dist_eq_sub_of_le_right (by omega)];exact (Nat.modEq_iff_dvd' (by omega)).mp hcast
    have hw:p∣f j:=by dsimp [f,w];rw [if_neg (hi j hne)];exact Nat.dvd_gcd dvd_rfl hd
    exact triv (Nat.le_of_dvd j0 (hw.trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne,mem_univ _⟩))))
end
end PetrowYoungAll
#print axioms PetrowYoungAll.prime_good