# Arbitrary small-prime mass on the full sharp four-sevenths packet

Paper proof under ordinary RH. All constants may depend on the
fixed delta below. Use the original b_q, K, X and W of
BlueMirrorAssembly, not a change of regularization. Write
 X^.91<=T<=X, L=ceil(log(2X)), theta=4/7, 0<delta<=.05,
 Y(n)=product of all prime powers exactly dividing n at p<=T^.13.
Thus Y is the ENTIRE small-prime part, including multiplicities.
Let I be any interval contained in [T^theta,2T^theta]. On either
side independently use the exact mask
              q in I,     Y(q)>=T^delta.                         (1)
There is no prescribed number of factors, no carrier window and
no smoothness at either endpoint. Then the integral on this shell
  int W(alpha)e(X alpha) sum_{(q,q')=1} Zq(alpha) Zq'(alpha) d alpha
is O_delta(X L), with the displayed masks understood. Consequently
the sum of the moduli across the permitted shells is O_delta(X L^2).
This includes the entire determinant window, and q q'>X L by a
power. It does not handle Y(q)<T^delta on a general denominator.

This subsumes the unweighted sharp single-prime example of
SharpMirrorSinglePrime (SSP) section 5 at theta=4/7, but here even
the presence of a large prime is unnecessary. The approach is to
keep the full divisibility projection, and to transfer one Boolean
test through the exact Mobius Euler factors without creating
uncontrolled joint coprimality conditions in the long slots.

## 1. Axes

Prove (2) of SharpMirrorDyadicDivisor (SDD) for the mask (1).
The D=0 terms are handled by (3) there. The l=0 physical
diagonal of the full I with all d projections is bounded by
section 2 there, including the simultaneous Mertens argument.
The complement Y(q)<T^delta has q=P Y(q) with P consisting of
primes >T^.13, P>=T^(theta-delta)>T^(2theta-1+.1).
Thus precisely the physical large sieve argument in the same
section gives the desired diagonal bound on the complement,
hence on (1) by subtraction in the SAME vector norm.
Freezing and interpolation are unchanged. No off-axis or
signed inequality is subtracted.

## 2. A Boolean Euler expansion before Heath-Brown splitting

Use section 3 of SDD with its notations
 h=g i, h'=g j, (i,j)=1, i~A, j~B,
 q=g m i, q'=g m' j, d|q,d|q', hence d|g m m',
 U=C X^(2epsilon) A B/T,  1<=|lD|<=U.
The two b weights are opened in the original inner harmonic
variables n,n'. For fixed g,m,n and fixed projection d the first
weight, up to scalar and smooth normalizations, is
 mu(i) 1_{(i,g m n)=1} 1_{s|i} 1_{g m i in I}
      log_+(3X/(g m i n)) 1_{Y(i)>=T^delta/Y(gm)},             (2)
where s=d/(d,g m); it suffices to use squarefree d. This retains
the coprimality to n; the harmonic factors 1/(mn) are outside.
Use the analogous test on the second side. Throughout, g here
is internal, not the external gcd.

If Y(gm)>=T^delta leave mu(i) alone and take M=1 below. Otherwise
set R0=T^delta/Y(gm)>1, take the threshold R1=ceil(R0)-1/2.
On Re z=1/log X use Perron for the comparison Y(i)>R1.
The exact Dirichlet convolution identity is
  mu(i)Y(i)^z = sum_{M t=i} H_z(M) mu(t),
  H_z(M)=prod_{p|M}(1-p^z)   if all p|M satisfy p<=T^.13,
        =0                  otherwise.                           (3)
Indeed the local series at a marked p is
   (1-Xp)(1+(1-p^z)(Xp+Xp^2+...))=1-p^z Xp
in the formal local variable Xp. In particular powers of p
may be present in M, and there is NO extra coprimality between
M and t. One may omit all M<R0 before using truncated Perron:
each such M gives exactly zero after full inversion because
H_z(M) is a sum of +-a^z over a|rad(M), each a<=M<R1.
Equivalently, first expand these finitely many polynomials,
apply the step function, delete the zero terms and only then
represent the remaining step functions by truncated Perron.
The retained integral has cost O(log X) with error O(X^-100)
per input by polynomial height chosen sufficiently large.
All comparison arguments are integers against a half-integer
at polynomial scale. The norm bound |H_z(M)|<=2^omega(M) M^(1/log X)
is subpower. Hence in every surviving block
            f+log_T M >= delta,    f=log_T(gm).                   (4)

Expand mu(t) by VaughanMirrorFourSevenths (c), i.e. the short
threshold T^.01 and at most 121 total slots. Apply smooth
doubled partitions to free slots, and use doubled size bins on M
and all remaining factors. The conditions (i,g m n)=1 and s|i
are initially retained on the product. Numbers of tuples over
any product, and the number of possible assignments of the
prime divisors of s to their first dividing slot, are X^o(1).
For each prime assigned to a slot require its divisibility
there and its exclusion on all previous slots. These are
disjoint EXACT tests even after expanding the squarefree weight.
Apply the assignment after any further splitting of M.

## 3. The selection lemma

Use eta>0 sufficiently small compared with delta and section 5
below. Put b=1/7+eta, c=2/7-eta, b0=b-f. Nonempty U gives
f<=1/7+O(epsilon)+o(1), so b0>0. Let e be the exponent of the
lower size of M. Exponents of products below have errors o(1)
from fixed doubling constants. In particular f+e>=delta-o(1).
We seek an HB subset product of exponent v0 with
         v0<=c,   v0+e>=b0.
If there is such a choice, add a shortest increasing prime prefix
of M, with multiplicity, reaching b0-v0 when positive. Use
lower lengths of the HB slots for v0 and take the prefix
threshold min(lower length of M, T^(b0-v0)). The resulting first
factor v and remaining w have
        i=v w,    T^(b-f-o(1))<=V<<T^c,    VW0~A,                (5)
where V,W0 denote their dyadic lengths. Indeed without a prefix
this is immediate; with one the overshoot is <=.13 and
b0+.13<c. Choose the HB subset once for the size block.

If there is no such subset, every HB atom is either below b0-e
or above c. The empty subset shows b0-e>0. Two atoms above c
are impossible since their total with M would exceed theta-f:
theta-2c=2eta<delta. Starting from zero and adding the small
atoms cannot reach b0-e, since 2(b0-e)<c by (4). There must
therefore be exactly one large atom: the total exponent is
theta-f+o(1), not less than b0. This large atom is a genuine
free variable, with complementary length including M at most
T^(b-f+o(1)). The same analysis applies on the other side.

## 4. Exact prefix separation, including repeated primes

In the selected case write M=M1 M2 with prefix M1. If the
positive prefix threshold is >1 impose
  M1>=threshold,  M1/Pmax(M1)<threshold,
  Pmax(M1)<=Pmin(M2),
using infinity when M2=1. This uniquely describes the shortest
prefix even for repeated primes. For threshold <=1 take M1=1.
The only issue in separating H_z(M) is a possible shared boundary
prime. In the strict ordering case use H_z(M1) H_z(M2).
In the equality case use H_z(M2) times the product on M1 with
its largest prime omitted altogether (not just one occurrence).
There is no division by 1-p^z. The two factors are now separate
with the preceding subpower bounds. Both the strict and equality
tests separate by half-integer Perron on the integer endpoints
(equality by two opposite cuts or a difference), with bounded
polynomial sentinels. Likewise separate the M bin and M>=R0,
the dyadic i restrictions and the interval I. The positive part
of the logarithm can be separated by its bounded variation at
cost O(L) times the interval cost. This proves factorability,
not just existence of a divisor. The repeated-prime rule is
needed since after (3) mu(i) has already been expanded.

Apply the four-variable DI bound in SDD section 3 with (5);
its strict margins are retained. If the selected factor is on
the second side instead, use reciprocity as in SSP section 4.
The untouched side can be left with arbitrary bounded coefficients
at subpower cost. If expanding it first to perform the case
classification, it is still subpower by divisor multiplicity.
This proves the desired fixed power saving in all selected cases.

## 5. Genuine smooth long variables with forced progressions

In the remaining case use i=r d1, j=s1 c1 as in SSP section 4
(the symbol s1 is distinct from the projection test s). The
complements have sizes R<=T^(b-f+o(1)), S<=T^(b-f'+o(1)).
After the first-slot assignments in section 2, open every
coprimality test on the long variables against fixed integers
by divisor expansion. They are coprime to the product of g,m,n
on the first side, respectively g,m',n' on the other side, and
to the assigned exclusions. Thus we have just
          a1|d1,    a2|c1
for fixed steps obtained as lcm's; the number of choices is
subpower. The test (i,j)=1 remains inside the exponential sum.
The two scaled long weights are uniformly BV after division
by L: they include the sharp interval I and the positive-part
logarithm. The smooth joint Fourier weights from SDD are handled
as in SSP.

Take kappa>0 sufficiently small in terms of the fixed numerical
slack of SSP section 4, then eta<min(kappa,delta)/100, then
epsilon sufficiently small compared with eta. If a1>T^kappa
the weight on i has relative total mass O(X^o(1)T^(-kappa)),
since the multiples have this density on a doubled free interval
of length D1>>T^.41 (or are absent). Complete in c1 on the
other side as in SSP section 5. The additional step a2 causes
no loss: if (a2,i)>1 the sum is empty; otherwise complete after
c1=a2 z with a unit multiplier, a no larger full-period count,
and unchanged incomplete bound. The relative cost is
   X^(O(epsilon)+o(1)) T^(-kappa)
      [U/A + U sqrt(A) S/B] << X^(O(epsilon)+o(1)) T^(-kappa+eta).
The identical argument in the other orientation handles a2>T^kappa.
For smaller steps the same bound handles smoothing the BV weights
at width T^(-kappa) as in SSP section 5: an absolute error sum
over a progression is bounded by the absolute error sum over
the full interval.

Finally absorb the small a1,a2 into r,s1 and scale the long slots
by their inverses. The new short lengths are at most T^(.15)
and the new long lengths exceed T^.41 for small kappa.
If a new complement is 1 use the ordinary long-variable Weil
case of SSP. Otherwise apply exactly its five-variable bound
(Drappeau, https://arxiv.org/pdf/1504.05549 , Theorem 2.1, q=1):
the products of the new respective lengths are still A,B,
the multiplicities are subpower, and the three squared gaps
are at least .09,.045,.24 up to o(1). The normalized smoothing
derivatives cost O(kappa+epsilon) in the exponent, admissible
by choice of parameters. This proves a power saving throughout.
The harmonic sums, d|g m m' restriction and final signed
Cauchy step are those of SDD. This proves the assertion.

The remaining complement has Y(q)<T^delta and at most four
prime factors >T^.13. This is only a localization of the
missing terms, not a bound on them. In particular mixed terms
against uncontrolled complements need separate estimates.

