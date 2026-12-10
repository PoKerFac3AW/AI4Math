import PetrowYoungBlueGeneralSpectralRadius
import PetrowYoungBlueAllModuliBurgess
open Finset Polynomial
open PetrowYoungStepanov (Bi symbols exponent)
open scoped Classical
namespace PetrowYoungHigh
noncomputable section
set_option maxHeartbeats 1200000
variable {F:Type*} [Field F] {r:ℕ}
def line (z:F):F[X]:=X+C z
def block (a:Fin r→F):F[X]:=∏ i,line (a i)
def omitOne (a:Fin r→F) (i:Fin r):F[X]:=∏ j∈univ.erase i,line (a j)
def tot (a b:Fin r→F):F[X]:=block a*block b
lemma block_factor (a:Fin r→F) (i:Fin r):block a=line (a i)*omitOne a i:=(mul_prod_erase univ _ (mem_univ i)).symm
lemma block_deg (a:Fin r→F):(block a).natDegree≤r:=by
  apply (natDegree_prod_le _ _).trans;simp [line]
lemma omit_deg (a:Fin r→F) (i:Fin r):(omitOne a i).natDegree≤r:=by
  apply (natDegree_prod_le _ _).trans;simp [line]
lemma tot_deg (a b:Fin r→F):(tot a b).natDegree≤2*r:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add (block_deg a) (block_deg b))).trans;omega
def shift (a b:Fin r→F):Bi F:=C X+monomial 1 (tot a b)
def atom (a b:Fin r→F) (i:Fin r):Bi F:=1+monomial 1 (omitOne a i*block b)
def side (a b:Fin r→F):Bi F:=∏ i,atom a b i
theorem shifted_line (a b:Fin r→F) (i:Fin r):
    shift a b+C (C (a i))=C (line (a i))*atom a b i:=by
  have h:tot a b=line (a i)*(omitOne a i*block b):=by rw [tot,block_factor a i];ring
  simp only [shift,atom,←C_mul_X_pow_eq_monomial,pow_one,h,map_mul,line,map_add];ring
def wt (k e:ℕ) (P:Bi F):Prop:=∀j,(P.coeff j).natDegree≤e+k*j
lemma wt_add {e k:ℕ} {P Q:Bi F} (hp:wt k e P) (hq:wt k e Q):wt k e (P+Q):=by
  intro j;rw [coeff_add];exact natDegree_add_le_of_degree_le (hp j) (hq j)
lemma wt_mul {e f k:ℕ} {P Q:Bi F} (hp:wt k e P) (hq:wt k f Q):wt k (e+f) (P*Q):=by
  intro j;rw [coeff_mul];apply natDegree_sum_le_of_forall_le;intro ij hij
  have he:=Finset.mem_antidiagonal.mp hij
  apply (natDegree_mul_le.trans (Nat.add_le_add (hp ij.1) (hq ij.2))).trans
  rw [←he,Nat.mul_add];omega
lemma wt_mono {e j k:ℕ} {f:F[X]} (h:f.natDegree≤e+k*j):wt k e (monomial j f):=by
  intro n;by_cases he:j=n
  · subst n;simpa using h
  · simp [coeff_monomial_apply,he]
lemma wt_one (k:ℕ):wt k 0 (1:Bi F):=by change wt k 0 (monomial 0 _);apply wt_mono;simp
lemma wt_pow {e k:ℕ} {P:Bi F} (h:wt k e P) (n:ℕ):wt k (e*n) (P^n):=by
  induction n with
  | zero=>simpa using wt_one (F:=F) k
  | succ n ih=>simpa only [pow_succ,Nat.mul_succ] using wt_mul ih h
lemma wt_shift (a b:Fin r→F):wt (2*r) 1 (shift a b):=by
  apply wt_add
  · change wt _ 1 (monomial 0 (X:F[X]));apply wt_mono;simp
  · apply wt_mono;have :=tot_deg a b;simp;omega
lemma wt_atom (a b:Fin r→F) (i:Fin r):wt (2*r) 0 (atom a b i):=by
  apply wt_add (wt_one _) (wt_mono ?_)
  have h: (omitOne a i*block b).natDegree≤r+r:=natDegree_mul_le.trans (Nat.add_le_add (omit_deg a i) (block_deg b))
  simp;omega
lemma wt_side (a b:Fin r→F):wt (2*r) 0 (side a b):=by
  have h (T:Finset (Fin r)):wt (2*r) 0 (∏ i∈T,atom a b i):=by
    induction T using Finset.induction_on with
    | empty=>simpa using wt_one (F:=F) (2*r)
    | @insert i T hi ih=>rw [prod_insert hi];simpa using wt_mul (wt_atom a b i) ih
  exact h univ
end
end PetrowYoungHigh
#print axioms PetrowYoungHigh.shifted_line
#print axioms PetrowYoungHigh.wt_side