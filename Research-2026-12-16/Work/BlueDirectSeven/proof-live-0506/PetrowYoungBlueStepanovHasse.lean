import PetrowYoungBlueStepanovIndependent
open Finset Polynomial
open scoped Classical
namespace PetrowYoungStepanov
noncomputable section
set_option maxHeartbeats 1050000
variable {F:Type*} [Field F]
abbrev Bi (F:Type*) [Field F]:=(F[X])[X]
/-- Coefficient of Taylor degree j has degree in the free coordinate ≤e+3j. -/
def wt (e:ℕ) (P:Bi F):Prop:=∀ j,(P.coeff j).natDegree≤e+3*j
lemma wt_mono {e k:ℕ} {P:Bi F} (h:wt e P) (he:e≤k):wt k P:=fun j=>(h j).trans (by omega)
lemma wt_add {e:ℕ} {P Q:Bi F} (hp:wt e P) (hq:wt e Q):wt e (P+Q):=by
  intro j;rw [coeff_add];exact natDegree_add_le_of_degree_le (hp j) (hq j)
lemma wt_mul {e f:ℕ} {P Q:Bi F} (hp:wt e P) (hq:wt f Q):wt (e+f) (P*Q):=by
  intro j;rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le;intro ij hij
  have he:=Finset.mem_antidiagonal.mp hij
  exact (natDegree_mul_le.trans (Nat.add_le_add (hp ij.1) (hq ij.2))).trans (by omega)
lemma wt_monomial {e j:ℕ} {f:F[X]} (h:f.natDegree≤e+3*j):wt e (monomial j f):=by
  intro n;by_cases he:j=n
  · subst n;simpa using h
  · simp [coeff_monomial_apply,he]
lemma wt_one:wt 0 (1:Bi F):=by
  change wt 0 (monomial 0 (1:F[X]));apply wt_monomial;simp
lemma wt_pow {e:ℕ} {P:Bi F} (h:wt e P) (n:ℕ):wt (e*n) (P^n):=by
  induction n with
  | zero => simpa using (wt_one (F:=F))
  | succ n ih => simpa only [pow_succ,Nat.mul_succ] using wt_mul ih h

def fpoly (b:F):F[X]:=X*(X+C b)
def hpoly (c d:F):F[X]:=(X+C c)*(X+C d)
def dpoly (b c d:F):F[X]:=fpoly b*hpoly c d
def shiftX (b c d:F):Bi F:=C X+monomial 1 (dpoly b c d)
def unitF (b c d:F):Bi F:=1+monomial 1 (((2:F[X])*X+C b)*hpoly c d)+monomial 2 (fpoly b*hpoly c d^2)
def unitH (b c d:F):Bi F:=1+monomial 1 (((2:F[X])*X+C c+C d)*fpoly b)+monomial 2 (hpoly c d*fpoly b^2)

lemma wt_shift (b c d:F):wt 1 (shiftX b c d):=by
  apply wt_add
  · change wt 1 (monomial 0 (X:F[X]));apply wt_monomial;simp
  · apply wt_monomial;dsimp [dpoly,fpoly,hpoly];compute_degree
lemma wt_unitF (b c d:F):wt 0 (unitF b c d):=by
  apply wt_add (wt_add wt_one _)
  · apply wt_monomial;dsimp [fpoly,hpoly];compute_degree
  · apply wt_monomial;dsimp [hpoly];compute_degree
lemma wt_unitH (b c d:F):wt 0 (unitH b c d):=by
  apply wt_add (wt_add wt_one _)
  · apply wt_monomial;dsimp [fpoly,hpoly];compute_degree
  · apply wt_monomial;dsimp [fpoly];compute_degree

/-- Division-free expansion of the shifted numerator and denominator;
both identities hold as polynomials and in every characteristic. -/
theorem shift_f (b c d:F):
    shiftX b c d*(shiftX b c d+C (C b))=C (fpoly b)*unitF b c d:=by
  simp only [shiftX,unitF,dpoly,fpoly,hpoly,←C_mul_X_pow_eq_monomial,map_mul,map_add,map_pow,map_ofNat,pow_one];ring
theorem shift_h (b c d:F):
    (shiftX b c d+C (C c))*(shiftX b c d+C (C d))=C (hpoly c d)*unitH b c d:=by
  simp only [shiftX,unitH,dpoly,fpoly,hpoly,←C_mul_X_pow_eq_monomial,map_mul,map_add,map_pow,map_ofNat,pow_one];ring

def constraintTerm {A B m:ℕ} (L:ℕ) (b c d θ:F) (v:symbols A B m):Bi F:=
    C (C (θ^v.2.2.val))*C (X^v.2.1.val)*shiftX b c d^v.1.val*
      unitF b c d^(L*v.2.2.val)*unitH b c d^(L*(m-1-v.2.2.val))
theorem constraint_degree {A B m:ℕ} (L:ℕ) (b c d θ:F) (v:symbols A B m) (j:ℕ):
    ((constraintTerm L b c d θ v).coeff j).natDegree≤v.1.val+v.2.1.val+3*j:=by
  have ha:wt 0 (C (C (θ^v.2.2.val)):Bi F):=by change wt 0 (monomial 0 _);apply wt_monomial;simp
  have hb:wt v.2.1.val (C (X^v.2.1.val):Bi F):=by change wt _ (monomial 0 _);apply wt_monomial;simp
  have h:=wt_mul (wt_mul (wt_mul (wt_mul ha hb) (wt_pow (wt_shift b c d) v.1.val)) (wt_pow (wt_unitF b c d) (L*v.2.2.val))) (wt_pow (wt_unitH b c d) (L*(m-1-v.2.2.val)))
  simpa only [constraintTerm,zero_mul,add_zero,zero_add,one_mul,Nat.add_comm v.2.1.val v.1.val] using h j
end
end PetrowYoungStepanov
#print axioms PetrowYoungStepanov.constraint_degree
#print axioms PetrowYoungStepanov.shift_f
#print axioms PetrowYoungStepanov.shift_h