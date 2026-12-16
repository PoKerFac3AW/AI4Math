# Removing the 3 versus 1111 term in the two-sided HB reduction

A paper argument, under the same conventions as VaughanMirrorTwinHB.
This handles the COMPLETE first listed shape, including its reflection.
No conjectural trace-function estimates. In particular the 3 carries
an arbitrary complement of total exponent 1+O(δ), NOT necessarily a
single smooth variable. Still open are interactions with both shapes
from {22,211,1111}. This is not an unrestricted exponent improvement.

Put R=T^(1/7). Exponents below are in powers of R. We use tiny fixed
parameters in the order: κ=1/1000; then ξ sufficiently small compared
to κ; then δ sufficiently small compared to ξ; then the Poisson
truncation parameter s sufficiently small compared to δ. All constants
in O(ξ+δ) below are absolute. Factors R^o(1) include divisor costs.
We use Fouvry–Kowalski–Michel, A study in sums of products,
https://arxiv.org/pdf/1405.2293 Corollary 1.6(1), for four ordinary
Kloosterman sums modulo a prime at distinct affine arguments.

## 1. A short bilinear lemma at the exact exponents

Let q=q1 q2 be squarefree. Assume
 R^(.99)<=q1<=R^1.01,     R^2.99<=q2<=R^3.01.
Write Kl_q(x)=q^(-1/2) S(1,x;q), with the usual additive convention
 S(a,b;q)=sum_{z mod q}^* e_q(a z + b inv(z)).
For any unit c mod q, |α_a|,|β_t|<=R^o(1), with
        1<=a<=A=R^2.01,    1<=t<=B=R^1.01,    (t,q)=1,
we have
     |sum_{a,t} α_a β_t Kl_q(c a inv(t))| << R^2.94.              (1)
No coprimality of a with q is assumed.

Indeed Cauchy in a removes α. For t=t' the correlation over a
is O(A R^o(1)) by Weil. For t!=t' factor the product of the two
traces by CRT as F1(a)F2(a) with Fi periodic modulo qi and
bounded by R^o(1); multiplier constants may change by unit squares.
Use H=floor(R^.45) shifts by q1, applying Cauchy after translating.
The elementary inequality, for C(t,t') the correlation over a, is
 |C(t,t')|^2 << R^o(1) [A^2/H
     + (A/H) sum_{1<=h<H} |sum_{a in I_h} F2(a+h q1) conj(F2(a))| ].
For clarity, write the original sum H times with a replaced by
a+l q1, 1<=l<=H, and its translated interval indicator. Factor
F1(a) outside the l sum, apply Cauchy over the union of translated
intervals of length <=A+H q1<=2A, and expand. The resulting I_h
are intersections of two intervals of length A. Thus no additional
q1 channels are charged.

At any prime p|q2 not dividing h(t-t'), the four maps are
 x -> c_p x/t, c_p x/t', c_p(x+h q1)/t, c_p(x+h q1)/t'
with c_p a common nonzero constant. These are pairwise distinct:
the two slopes differ and the translations are nonzero. The tuple
is normal, so the cited prime estimate costs O(sqrt(p)) for EVERY
additive twist. Values at zero can be restored at bounded cost,
and the prime 2, if needed, can be estimated trivially. At bad primes
take O(p). CRT and ordinary interval completion modulo q2 therefore
give for the last sum the bound
     R^o(1) sqrt(q2) gcd(q2,h(t-t'))^(1/2).
Here A<q2, and the CRT complete Fourier transform is a product of
the corresponding prime transforms. For fixed nonzero t-t',
averaging the square-root gcd in h costs at most
 R^o(1) gcd(q2,t-t')^(1/2):
use sqrt(gcd(q2,h))<=sum_{d|q2,d|h} sqrt(d) and floor(H/d)<=H/d.
The remaining gcd factor averaged over distinct t,t' is likewise
R^o(1), by counting positive differences <=B. Consequently the mean
of |C|^2 over the B^2 pairs, including the diagonal with cost A^2/B,
is at most
         R^o(1)(A^2/H + A sqrt(q2) + A^2/B) <= A^2 R^(-.44+o(1)).
Cauchy gives a mean absolute correlation <=A R^(-.22+o(1)).
Inserting this into the first Cauchy gives A B R^(-.11+o(1))
which is stronger than (1). The argument allows intervals with
fewer terms by extending coefficients by zero.

## 2. Returning to the unaltered HB expression

We use (b) of VaughanMirrorFourSevenths with i=t n, j as modulus.
The variable n is the smooth free 3, t is its full complement
and j has four smooth factors of lengths R^(1+O(δ)) and all
other factors of total exponent O(δ). Use the smooth cutoffs and
the small-divisor reduction of VaughanMirrorTwinHB section 3
on the n side. Specifically after inserting the individual
coprimality (n,g m p)=1, its divisor h>R^(2ξ) is handled there by
the near-critical DI estimate with the individual h|n restriction.
For h<=R^(2ξ) put n=h n1 and absorb h in t, imposing (t,j)=1
on the resulting t. The same notation n,t will denote the new
variables. There is no need to open the j coprimality other than
(j,t n)=1. The log_+ cutoff in the free variable has the Fourier
tail estimate there; all larger than R^ξ modes are paid BEFORE
Poisson via the near-critical DI bound. For a fixed retained mode,
the smooth free profile has scaled derivatives of order k bounded
by R^(O(k ξ)+o(1)). Separate all smooth product weights first as
in that proof, including the tiny reciprocal phase if reversing.
This leaves the following expression, up to sums of total subpower
cost (or R^O(ξ) for the small divisors):
  sum_{j} b_j sum_{(t,j)=1} b'_t sum_{u>=1} b''_u
      sum_{(n,j)=1} W(n/F) e_j(±u inv(t n)),                      (2)
where j~R^(4+O(δ)), F=R^(3+O(ξ+δ)), t<=R^(1+O(ξ+δ)),
u<=R^(1+O(δ)), |b|<=R^o(1) and W is smooth on a fixed compact
positive interval as above. In particular b''_u does NOT depend
on n,t. The coefficient b_j vanishes unless j admits a divisor
w=R^(1+O(δ)) from its HB expansion. This is a support condition;
it costs only a divisor factor to sum over all possible such w.
The desired comparison scale is I J=R^(8+O(δ)).

Poisson on n in (2) gives
   F/j sum_{k in Z} What(k F/j) S(k, ±u inv(t); j).
The sign of k is immaterial. By smoothness we may take
 |k|<=R^(1+O(ξ+δ)) with arbitrary power error, choosing the
absolute constant sufficiently large. The k=0 contribution is
bounded by F/j times gcd(u,j), so costs O(R^(5+O(ξ+δ)+o(1)))
in total. Split the signs on the remaining range.

## 3. Removing exceptional factors without a coprimality shortcut

For every j the trivial Weil estimate for the normalized trace is
 R^o(1) sqrt(gcd(k,u,j)). The sum of this bound over k,u is
 <=R^(2+O(ξ+δ)+o(1)) by summing sqrt(d)/d^2 over d|j.
For gcd(k,u,j)>R^κ the same argument saves at least R^(-κ)
by the divisor count of j. Terms for which the full squarefull
part j0=prod_{p^a||j,a>=2} p^a exceeds R^κ save R^(-κ/2)
in the j count: sum the reciprocal tail of squarefull integers
using the representation a^2 b^3. These estimates save against
the target since F/sqrt(j)=R^(1+O(ξ+δ)) and the choices of
j,t,k,u number at most R^(7+O(ξ+δ)). The constants in ξ,δ
are taken small enough compared with κ.

For a remaining j let d=gcd(|k|,u,j/j0), fix d, and set
       m=j0 d <=R^(2κ),   q=j/m.
Then q is squarefree, (q,m)=1. If w is the chosen size-R divisor
of j, q1=gcd(w,q) and q2=q/q1 have exactly the ranges of section 1
since at most m was removed. Split t into its residue classes
modulo m (at most R^(2κ)). By CRT the m-part of the normalized
sum depends only on that residue and on k,u,j. It costs at most
R^κ by the trivial bound. For every p|q at least one of k,u is a
unit modulo p. Hence by scaling the unit variable on each prime,
and using symmetry of S, the normalized q-part is exactly
           Kl_q(±inv(m)^2 k u inv(t)).
This identity also holds when one of k,u is zero modulo p. It
would be wrong without separating the common bad primes first.

For fixed j,d and the t residue, combine a=|k|u. There are R^o(1)
representations and all conditions on k,u are independent of t
within the class. The resulting coefficients are bounded by R^(κ+o(1))
after taking out F/sqrt(j); the t coefficient is bounded as before.
Apply (1) with zeros outside the actual lengths. Restoring all
residues and the divisor count in d gives for (2) at most
         R^(4+1+2.94+3κ+O(ξ+δ)+o(1))
on the nonexceptional part. This saves a fixed power. This proof
uses the real j factorization, not a hypothesized common divisor of
independent integers. It needs no alteration of the sharp physical
taper or of the remaining HB shapes.
