# True determinant reciprocity by a varying-level, two-cusp trace formula

Ordinary RH context of BlueMirrorAssembly. The following analytic
kernel bound uses no added hypothesis. It handles the full
INCOMPLETE-period kernel after the same w,j Cauchy as
VaughanHarperFactoredCross (VFC2), including nonunit shifts, hard
intervals, every g, and the physical offset X+h. It is not a
uniform saving at the central 4/7 pair; section 5 records exactly
what the resulting full-kernel estimate still costs there.

## 1. Form of the bound

Use doubled A=T^a, B=T^b for q,q', with .50<=a<=b<=.65,
and exclude q=q'. Put m=a+b-1, g=(q,q'), I=A/g,J=B/g.
In the VFC2 split before removing g, take v* of size T^z,
w* of size A/T^z, say m+eta<=z<=a-eta with fixed eta>0.
After removing d*=(g,v*) put v=v*/d*, w=w*/(g/d*),
V~T^z/d*, W~I/V. Thus V>=T^(eta-o(1)), W/J<<T^(-eta+o(1))
on the nonempty bins, since g<<L^3 AB/X. All arithmetic and
hard cuts must be separable as in VFC2, with cost X^o(1).
In particular one may use its deterministic first-witness
factor rule with any closed inner band and slack in z.
One may always dyadize an admissible factor band. As there,
only the aggregate chosen mask is being estimated.
An order or lcm cut separates by half-integer Perron at fixed g:
the factors of i=vw and of j are independent multiplicative
twists of uniformly bounded modulus. Order uses the relative
half-step comparison q/q'<1+1/(2X) for q<=q'. Perron height
X^40 suffices. No derivatives fall on the twists.

For the normalized Cauchy square (divided by (I J)^2, with
the lift c0 removed), a new bound, up to X^epsilon for every
fixed epsilon>0, is
   Z/V + Z^2/(W V^2)
      + (AB/T)^2 (T^z)^(3/2) (AB)^(-1/2)
                       (AB T^z)^theta / sqrt(g),                 (1)
where theta=7/64 and Z=AB/(T g) up to the harmless X^epsilon
slack. Here and below choose all truncation parameters small
enough in terms of epsilon. The first two terms are the exact
zero determinant and the complete Ramanujan period. The last
term comes from the genuinely nonzero dual frequencies; its
proof does not bound the Kloosterman sums separately.
In particular the last exponent at g=1 is
  2m + 3z/2 - (a+b)/2 + theta (a+b+z).                            (2)

## 2. Putting the actual hard kernel in trace form

Use VaughanMirrorSignedFull section 1 with its Fourier index h
and nonzero determinant k. The lift choices d,e|g give r=(d,e),
d0=d/r,e0=e/r,c0=g/(r d0 e0), M=(X+h)k/(c0 r) an integer.
Use p=(v,v'), v1=v/p, v2=v'/p and put
   D=M v2-M' v1,     R=e0 p v1 v2,    Q=R W.
The modulus at w is Rw, and the genuine phase in j is
     e_(Rw)(D inv(d0 j)).
The case D=0 is exactly the first term in (1), as H K V=o(X)
with H=X/T, K<<L^3 AB/(gX), since m+z<1 in this range.
The factors X/(AB), c0 and the h,k count are restored as in
VFC2. In particular
             |D| << L^3 AB V/(g c0 r p) << L^3 Q J d0.           (3)

For clarity about smoothness: BEFORE Cauchy absorb all separated
arithmetic w,j weights, including any upper-end interval and
Perron character, in the first Cauchy factor. Sharp v cuts may
stay in the inner v coefficients. The other square is majorized
by a smooth nonnegative product of doubled cutoffs equal to one
on the original w,j boxes. This is done BEFORE expanding that
square. Unit conditions relating v,k to w,j must remain.
The smooth K functions in the physical t variable and the
theta cutoffs have fixed-order scaled derivatives at most log
powers in w/W,j/J: the arguments use t and Xk/(g v w j)
of size O(L^3), not X+h alone. One can Fourier separate these
smooth weights as in SharpMirrorQuantitative (SMQ), or retain
both arguments through the Poisson transform below. All these
operations are on the genuine hard input. No smoothing error
proportional to the determinant window is assumed away.

For fixed v,v',k,h,k',h', expand extra j exclusions by j=u j1,
u|rad(g k k'), leaving (j,Rw)=1. Keep (d0,Rw)=1. Set
s=d0 u, so (s,Rw)=1 or the term is absent. Keep this condition
even if it was originally imposed in a dropped outer coefficient:
one may retain any nonnegative outer indicator under Cauchy.
Extra w exclusions against g,k,k' or the fixed v,v' can be
expanded by f|w with (f,s)=1, at divisor cost, putting w=f l.
Impose (l,s)=1. The level data now are
    R1=R f,   (R1,s)=1,    level n0=R1 s.
One may enforce (u,Rw)=1 exactly because j is a unit modulo Rw.
There are only subpower many u,f choices per tuple. If
u exceeds a fixed multiple of J or f of W the sum is empty.

For D nonzero Poisson in j1 has zero-frequency contribution
O((J/u)(D,Rw)/(Rw)) per w, since s is a unit modulo Rw.
The VFC2 harmonic average over w,p,v1,v2 applies even with the
extra restrictions, and gives the second term of (1).
The nonzero frequencies give a sum of
  J/u * S(D inv(s),n;R1 l)/(R1 l)
with smooth weights and 0<|n|<< X^epsilon N0,
  N0=Q u/J,       N0/n0=W/(d0 J)<<T^(-eta+o(1)).                (4)
When the indicated range is empty the nonzero contribution is
negligible; all larger frequencies cost arbitrary negative powers
by smooth Poisson truncation. The sign of n is unrestricted.

## 3. Uniform spectral input

The trace formula used here is the trivial-character two-cusp
identity as in Drappeau https://arxiv.org/pdf/1504.05549
sections 4.1-4.3, especially the normalization used to prove
(4.33) with q=1, and the spectral conventions and large sieve
of Pascadi https://arxiv.org/pdf/2611.34917 section 2.2.
The Kloosterman modulus in geometric normalization is R1 l sqrt(s),
with (l,s)=1; the ordinary sum is S(D inv(s),n;R1 l).
The cusps are infinity and 1/R1 at level R1 s; their ordering
may be exchanged by symmetry. The latter is an Atkin-Lehner
cusp: a determinant-one scaling is
   [sqrt(s), b/sqrt(s); R1 sqrt(s), a sqrt(s)],
where a s-b R1=1, so the transform is unitary at this level.
Thus quadratic estimates for a single cusp at infinity also
apply there, including the continuous-spectrum norm. For s=1
these are equivalent cusps. We may bound any diagonal term
separately by the same estimates (at most one n=|D|).

In normalized Hecke Fourier coefficients as in Blomer-Khan
https://arxiv.org/pdf/1706.01245 (3.6)-(3.12), (3.14) and
section 11, the squared spectral mass at ONE nonzero integer D,
at level n0 and bounded spectral height U>=1, is
        << X^epsilon (1+U)^O(1) |D|^(2 theta).                  (5)
This includes the full oldspace. Here are details to avoid a
coprimality requirement on D. For new level n1|n0 and old index
M0|n0/n1 use (3.10),(3.11) and Kim-Sarnak (Deligne in the
holomorphic case). Each term d|M0,d|D in the numerator apart
from the normalization has modulus at most
   X^epsilon (M0/d)^theta d/sqrt(M0) (|D|/d)^theta
     <= X^epsilon sqrt(M0) |D|^theta,
since 1-2theta>0. There are subpower many terms. The normalization
squared costs X^epsilon (1+U)^O(1)/n0 by the adjoint lower bound.
The standard count of newforms at n1 up to U is at most
n1^(1+epsilon) (1+U)^O(1); equivalently sum the squared first
coefficients at level n1 by the spectral large sieve and use
(3.8) to transport their normalization by O(X^epsilon n1/n0).
In either case M0 n1<=n0. For Eisenstein use (3.7):
the squared bound per character and index is, up to the same
harmless losses, M1 M2/n0<=1/c_chi by (3.4). There are at
most c_chi characters per conductor and only divisor many
choices of conductor and index. This proves (5).

On the other side, the usual spectral large sieve for any
coefficients of modulus <=1 on |n|~N<=n0 gives squared mass
<< X^epsilon (1+U)^O(1) N, also directly by SMQ section 1
with Bessel's inequality on the embedded strip. Apply separately
to each sign. This use is only at one level and does not assume
that coefficients are independent across levels.

## 4. The nonzero-frequency bill

Dyadize n and use the test variable
       x=4 pi sqrt(|D n|)/(R1 l sqrt(s)).
As in the proof of Drappeau (4.33), substitute R1 l using x
and separate n/N by a smooth Fourier expansion. The derivatives
in x d/dx and n/N of the rescaled weight are log powers times
fixed powers of (1+N/N0), or have rapid decay there by smooth
Poisson. The resulting spectral transforms have rapid decay
in regular spectral height and holomorphic weight at a cost
X^epsilon; for exceptional spectral parameter i nu the extra
factor may be taken
        max(1, Q^2 s/(|D| N))^theta,
since nu<=theta, by the standard small-argument Bessel bounds
of SMQ sections 2-3. Indeed (3),(4) give x<<L^O(1) sqrt(N/N0),
so any fixed-order large-argument costs can be absorbed by the
Poisson decay. Fourier coefficients of the separated tests have
summable bounds by fixed-order integration by parts. Equivalently
truncate N/N0 at X^sigma for arbitrarily small fixed sigma before
choosing epsilon. This loses only a fixed multiple of sigma.

By Cauchy on the spectrum, (5), and the short sieve just stated,
the nonzero sum for this tuple, up to X^epsilon, is bounded by
  (J/u) sqrt(s) sqrt(N)
              max(|D|, Q^2 s/N)^theta.
There is NO factor of the length W here. Sum over N up to N0
geometrically using 1/2-theta>0, allowing rapid tails. By (3)
and Q^2 s/N0=Q J d0 the result is
              << X^epsilon sqrt(J Q d0) (Q J d0)^theta.          (6)
In particular the expanded divisor u cancels, including its
effect in the cusp width. The change w=f l costs no extra f:
the geometric modulus remains Rw sqrt(s). This is why neither
primitive test was discarded by a fictitious coprimality claim.

There are at most V^2 Z^2 input tuples before the divisor
expansions. Cauchy in w,j multiplies by W J, and normalization
by (I J)^2 leaves the relative contribution
     X^epsilon (Z^2/W) sqrt(Q d0/J) (Q J d0)^theta.
Use Q d0 << g I V, Q J d0 << A B V/g, and W~A/(g V).
This is bounded by the last term of (1). As usual the outer
cost before the saving is at most X/g, summable over g at
subpower expense, and the bounds are uniform in the exact gcd.

## 5. What the actual obstruction is

At z=m+o(1), (2) equals
               3m-1/2+theta(1+2m)+o(1).
For theta=7/64 it changes sign at m=25/206. Thus for m<25/206
with fixed slack and a true factor just above m the hard
carrier is controlled, including cases where VFC2 had no
factor corridor at all. For example at a=.549,b=.572
even z=.1214 gives exponent -.0005125; one may use the
VFC2 first-witness construction with inner factor band
[.1211,.1213] and a sufficiently small histogram mesh. This
has 2a+b=1.670>5/3. It is a masked bound as in VFC2.
At a=b=4/7 the minimum limiting exponent is instead
  -1/14+(9/7)(7/64)=31/448>0.
The pointwise single-coefficient treatment of the spectrum
would need an effective exponent below 1/18 in this calculation.
This is a precise loss in (1), not a lower bound on the true sum.
At g=1 a possible improvement must use collective correlations
of the real D coefficients before (5), or a different estimate.

For comparison, Pascadi's non-abelian amplification
https://link.springer.com/article/10.1007/s00039-026-00746-0
Theorems 1.1-1.2 is a fixed-modulus bilinear theorem for two
short inputs up to c^(1/2+o(1)), with unit and gcd conditions.
Kowalski-Michel-Sawin https://arxiv.org/abs/1511.01636 is in
the prime-modulus setting. In the balanced primitive model here
with p=f=u=g=1, z near 1/7, the ordinary modulus Rw has size
T^(5/7+o(1)), the dual n length is T^(1/7+o(1)), and D runs
over a sparse set at scale as large as T^(9/7+o(1)) depending
on the v's in the modulus. Even giving the D side a freely
compressed square-root interval would make the product of
lengths only T^(1/2+o(1)), versus modulus T^(5/7+o(1)).
Theorem 1.1's c^(1-1/700) norm factor therefore does not
even beat termwise square-root cancellation for unit inputs
at those lengths. The arithmetic D need not be a unit and
the modulus is not fixed as w ranges. We instead preserve its
variation through the two-cusp formula above; no fixed-modulus
saving has been inserted at varying moduli.
