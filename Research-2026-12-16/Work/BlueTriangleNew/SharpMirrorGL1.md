# A signed GL(1) reciprocity identity at the original fixed center

Paper identity. It does not assume GRH or give the missing global
estimate. Its main feature is that the true inner Mobius logarithm
cancels the Euler defect from the primitive numerator constraint.
The outer Gauss sum then cancels the root number up to elementary
factors, EVEN on nonunit shifts. No conjugation of one field.

Use BlueMirrorAssembly, X integer, one shell multiplier
 W0(alpha)=W(alpha) shell(X alpha/T)
extended smoothly by zero to the circle, and write
 J(t)=K(t) theta(X t/L^3)
on the real line, supported in |t|<=C L^3/X. Both numerator
kernels are exactly J, with no asymptotic substitution.
Let e(t)=exp(2 pi i t), e_q(t)=e(t/q), L=ceil(log(2X)).
Fix the first squarefree q>=2 and retain its outer factor b_q.
Fix g|q, i=q/g. The second denominator is q'=g j with
(j,q)=1, j>=1. Choose any sharp interval of j, in particular
one also imposing g i j>X or >X L^.05. Intersect with
1<=j<=3X/g. Empty intervals are zero. We also give a separate
formula for the complete j sum without auxiliary cutoff.

## 1. Exact lift, with zero determinant kept

Let u mod q and u' mod g j be primitive. On extending the two
periodized kernels and writing alpha=u/q+t, the second kernel
is J(t+k/(q j)) where k=u j-i u' after choosing the integer lift
of u'. The equality is exact on the circle by summing all integer
lifts. The convention q'=1, if present, gives no contribution
after recombining Fourier modes, since W0 is away from its
kernel. It can instead simply be omitted by the sharp interval.
Write W0(alpha)=sum_h w_h e(h alpha), M=X+h, and put
 F_M(y)=int_R J(t) J(t+y/q) e(M t) dt.
The signed shell pairing for these q,g, before multiplication by
b_q, is the sum with weights w_h of
 sum_{u mod q}^* e_q(M u)
 sum_{e|g} mu(e)
 sum_{j in interval,(j,q)=1} b_{g j}
 sum_{k in Z,(k,j)=1, k=u j mod i e} F_M(k/j).                   (1)
Here and below e in a divisor subscript is an integer.
In fact (u',j)=1 iff (k,j)=1 since (i,j)=1; e|u' iff
i e divides u j-k. Because u,j are units mod q, k is a
unit mod i e. This does not forbid primes of g/e in k.
Primes of g/e are handled by inclusion-exclusion, not dropped.
The k=0 term occurs exactly when i=e=j=1; it is the single
equal-center contribution c_q(M)b_q F_M(0) if j=1 is allowed,
c_q denoting the Ramanujan sum.

## 2. Character variables and exact Euler product

Set m=i e, and take all Dirichlet characters chi modulo m
(including modulus 1). For k!=0 the congruence in (1) is
 phi(m)^(-1) sum_chi chi(k) conjugate(chi(u j)).
Let chi* be its primitive inducing character, conductor f|m,
parity a in {0,1}. Define the Mellin test
 H_chi(w)=int_0^infty [F_M(y)+chi(-1)F_M(-y)] y^(w-1)dy.
It is rapidly decreasing on closed vertical strips by scaled
integration by parts away from its poles. In Re w>-1 only
the simple pole at 0 is possible, residue (1+chi(-1))F_M(0);
subtract a smooth cutoff constant at 0 to continue there.

Use z for the exact log_+(3X/(g j n)) in b_{g j}, and v for
the extra j cut, i.e. multiply by j^(-v). For all j combined
take v=0. For j0<=j<=j1 the rule for v is the Perron integral
   int_{Re v=1} ((j1+1/2)^v-(j0-1/2)^v) dv/(2 pi i v).
Use a symmetric finite height followed by the limit as detailed
below. All other vertical integrals include 1/(2 pi i).
With Re z=3, Re w=5/4 the contribution of nonzero k in (1)
is the sum over e,chi with weight
  mu(e) mu(g)/(g phi(m)) G_q(M,chi),
  G_q(M,chi)=sum_{u mod q}^* conjugate(chi(u)) e_q(Mu),
of the v rule applied to
 int_z (3X/g)^z dz/z^2 int_w H_chi(w) D(w,z,v) dw,               (2)
where
 D= L(w,chi)/L(1+z+v-w,bar chi)
       product_{p|i}(1-p^(-1-z))
       product_{p|g/e}(1-bar chi(p) p^(w-1-z-v))^(-1)
       product_{p not dividing q}
          (1+(p^(-1-z-v)-p^(-1-z))/(1-bar chi(p)p^(w-1-z-v))).
                                                                    (3)
All L functions unless starred use their indicated modulus,
not a primitive replacement. To see (3), open
 b_{gj}=mu(g)/g sum_{n,(n,g)=1} mu(j n)/(j n) log_+(3X/(g j n)).
For p outside q put A=chi(p)p^-w, B=bar chi(p)p^(w-1-z-v).
If p does not divide j then k may contain arbitrary powers and
n may contain one p. If p divides j then neither k nor n can.
The local sum is exactly
       (1-p^(-1-z))/(1-A) - B
      =(1-B+p^(-1-z-v)-p^(-1-z))/(1-A).                         (4)
At p|i only n is available. At p|e no variable is available.
At p|g/e only k is available. These give precisely (3).
Thus the infinite correction product is IDENTICALLY 1 when
v=0, for every z; this matching would fail with an independent
artificial Mobius cutoff. It is not 1 at a sharp j gate.

## 3. The legal contour shift and both boundary terms

At fixed z,v as above move w to Re w=-1/4. The denominator
L argument stays absolutely to the right of 1, as do all
auxiliary inverse factors; the last product is normally
convergent there. Standard polynomial vertical growth of the
numerator on a fixed strip and rapid Mellin decay suffice.
At w=1 only the principal character contributes. After undoing
z,v and summing over e,chi its residue for each M equals
       c_q(M) sum_{j allowed,(j,q)=1} b_{gj} phi(g j)
                int_R F_M(y)dy/q.                               (5)
Indeed the coprime k Euler residue for a fixed j contributes
phi(j)phi(m)/(j m) times j, the character average divides
by phi(m), and sum_{e|g}mu(e)/(i e)=phi(g)/q.
Now int F_M=q int J times int J(t)e(Mt)dt, and int J is the
constant Fourier coefficient of K (zero) up to the omitted
kernel tail. One may simply retain (5) exactly; in the original
assembly it is negligible by the uniform O(X^-9) kernel tail,
even summing outer q,g with |b_q|<<1/phi(q), and the original
shell Fourier l1 norm O(X/T). No positivity of the pairing is
used here.

At w=0 the odd tests have zero residue. For even nonprincipal
characters L(0,chi)=0 by the primitive functional equation;
the principal character modulo m>1 has a vanishing Euler factor.
Only m=1 remains. Since L(0,1 mod 1)=-1/2, the residue cancels
EXACTLY the k=0 term of (1). Directly, at fixed j the factor
sum_{k>=1,(k,j)=1} k^-w continues as
 zeta(w) product_{p|j}(1-p^-w), zero at 0 unless j=1.
This also verifies the cancellation with a sharp j gate.
Thus (1) is (5) plus (2) on the shifted w line, with no
separate diagonal to insert again. A later exclusion of the
whole q=q' block belongs in the j gate, not this bookkeeping.

## 4. The actual reciprocal multiplier

Since q is squarefree, r=q/f is coprime to f. The Chinese
remainder theorem gives, for all integers M, including zero,
 G_q(M,chi)=tau(bar chi*) chi*(M) bar chi*(r) c_r(M).            (6)
Here tau is the ordinary Gauss sum with positive exponential.
If (M,f)>1 the primitive sum is zero, not a reciprocal of a
nonunit. There is no such vanishing requirement at primes of r:
the factor c_r(M) must be retained there. For f=1 take the
primitive character identically 1, tau=1. For the other factors
define
 P_m(s,chi*)=product_{p|m/f}(1-chi*(p)p^-s),
 A_a(w)=Gamma((1-w+a)/2)/Gamma((w+a)/2).
On Re w=-1/4, multiplying just the L quotient in (3) by (6)
gives exactly
 i_complex^a sqrt(f) chi*(M) bar chi*(r) c_r(M)
    (f/pi)^(1/2-w) A_a(w)
    P_m(w,chi*) / P_m(1+z+v-w,bar chi*)
    L(1-w,bar chi*) / L(1+z+v-w,bar chi*).                       (7)
This uses the primitive functional equation and
tau(chi*)tau(bar chi*)=(-1)^a f. In particular the oscillatory
root number disappears for EACH character, before any norm.
All other factors in (3) still multiply (7).

For the COMPLETE j sum v=0, one may now shift z to -1/8.
Throughout that strip the inverse L argument on the new
w-line has real part >=9/8. There are no zero residues. Write
R(z) for (7) times the remaining finite products in (3)
with v=0. The z integral becomes the exact expression
   R(0) log(3X/g)+R'(0)
         + int_{Re z=-1/8} (3X/g)^z R(z) dz/z^2.                 (8)
At z=0 the primitive L quotient cancels entirely. Its logarithmic
derivative contributes
  -L'/L(1-w,bar chi*)=sum_n Lambda(n) bar chi*(n) n^(w-1)
absolutely. The other derivatives are finite Euler terms:
add sum_{p|i} log p/(p-1) and subtract
 sum_{p|q/f} log p * B_p/(1-B_p),
 B_p=bar chi*(p) p^(w-1).
The latter union combines m/f and g/e. These are logarithmic
factors multiplying R(0); (8) does not divide by vanishing
Ramanujan sums. The shifted remainder is retained, not assumed
small. A sharp independent j window uses (7) with its full
v rule and the correction in (3), NOT (8).

## 5. Convergence, sharp cuts, and provenance

All Euler and Mellin operations before moving w are absolutely
convergent at the stated real parts, for bounded Perron height;
the z integral has the exact squared denominator of the original
logarithm. On the original w line this logarithm can first be
restored by residue integration, leaving only g j n<=3X.
For the sharp gate the finite Perron error at height V>=2
on this finite list is O(X^2/V) per j, by the half-integer
endpoints and the standard integration-by-parts remainder
O((y/j)/(V |log(y/j)|)). This estimate applies to the combined
answer, not a separately absolutely convergent v integral.
For an explicit crude total bound one may use |F_M|<<X^2,
O(X^2) possible k per j, |b_q|<<L^2, and O(X) for each of
q,g,e,u,j and sum_h|w_h|<<X. Thus V=X^60 gives error
O(X^-30) even after these sums. The identical truncated
identity holds after the w shift including its residues.
The w and z lines after the shifts need no finite truncation.
Their absolute convergence for finite v height follows from
the fixed-strip estimates above; after (7) the primitive ratio
is between absolutely convergent lines. The h series is
absolutely convergent for fixed X by smoothness (M derivatives
of F grow at most polynomially; in fact y derivatives only
differentiate J). Formula (8) uses only v=0.

The local comparison with automated tools used the GitHub files
openai/math, lean/OAI/NumberTheory/DirichletL/Eisenstein/
SourceMellinInversion.lean (compactMellin_inversion and
weightedMellin_inversion) and google-deepmind/formal-papers,
PaperLib/NumberTheory/DirichletCharacter/GaussSum.lean.
The latter is not imported here. Mathlib's relevant interfaces
are DirichletCharacter.sum_char_inv_mul_char_eq and
DirichletCharacter.completedLFunction_one_sub. The singular
Mellin endpoint and the primitive/imprimitive passage require
the separate deductions above. In particular this paper identity
does not follow by declaring these tests admissible in Yang,
https://arxiv.org/pdf/2512.03305 Theorem D, which prescribes
specific minimal Eisenstein data and includes degenerate and
residual terms, or by a bound for a fixed-modulus bilinear
Kloosterman form. No such theorem is assumed.

What has and has not been removed: the double-L numerator
and ramified Gauss phase in the complete-gate residue have
been evaluated, at the actual shift M, and the logarithmic
derivative is an explicit arithmetic series. The sums over
conductors, the true shifted contour, and a nontrivial moving
gate are still present. No large-denominator bound or Lean
verification of this analytic identity is claimed.

