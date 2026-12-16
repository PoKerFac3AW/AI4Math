
# A first-numerator gain past the conductor cube

Paper extension of MirrorConductorSieve, on the same physical mixed
or large-large contribution with guv>X. Fix 0<rho<1/2 and H0>0.
There is a B1=B1(rho,H0) such that the following boxes contribute
O_{rho,H0}(X/L^H0) in aggregate:
  GU<=X^(1-rho),   L^B1<=Y<=U^(10^(-12)),   GU^3<=X sqrt(Y),       (1)
where a~Y is the first numerator. Here a-dependent selection must
be by intervals, possibly depending on the first denominator, and
the alpha mask must retain the usual derivative bound. This includes
the surviving first-cell mask in MirrorLaterExtension. The range in
Y is deliberately small but includes fixed powers of U and has
no lower fixed power restriction. The estimate is a genuine
polynomial extension in the parameter GU^3/X when Y is a power.
No result beyond the stated region is inferred.

## 1. A twisted large sieve on moduli delta z1

Use notation (2)-(8) of MirrorConductorSieve with s=b s0,
u=h d z1, primitive conductor r=delta z1, delta|s0. For fixed
d~D put Z1=Z/D, z1 comparable to Z1, and let F0=X/(g h d).
Suppose
 Z1^1.99 <= F0/Z1 <= Z1^2.01,
 1<=Y<=Z1^(10^(-10)),       B Y/delta <= Z1^1.55 .
For coefficients |v_a|<=1 on a~Y and coefficients c_n on n~B,
 sum_{z1} sum_{psi primitive mod delta z1}
   |sum_n c_n psi(n) sum_a v_a psi(a) e(F0 a/z1)|^2
       << delta Z1^2 Y sum_n |c_n|^2.                              (2)
The character orientations may be reversed simultaneously. In the
Gauss expansion of (2) in MirrorConductorSieve the factors a and
w y do have the SAME orientation: they enter as their product.

Here are details adapting SharpShiftedHybrid. Partition {F0/z1}
into M=ceil(16Y) equal intervals indexed by i. In interval i
extract e(a i/M), then Fourier-expand e(a({F0/z1}-i/M))
in the scaled remainder M{F0/z1}-i on a fixed smooth extension.
This has bounded summable coefficient majorants, since a/M is
bounded, and coefficients indexed by a but independent of i,z1.
Minkowski leaves a common bounded vector v_a. The additive
polynomial is now
      P_i(theta)=sum_{a,n} v_a c_n e(a i/M+a n theta).
Gauss expansion and ordinary character orthogonality at each r
reduce the sum to sampling at its reduced fractions. Put
  X1=max(Z1^1.01,4 B Y/delta).
We claim that at radius 1/(delta X1) the number of such fractions
in a single bucket i is O(Z1^2/(X1 M)). Multiply the centre and
the samples by delta modulo one: reduced fractions become reduced
fractions with denominator z1. On the indicated original arc
each such reduced sample has at most one preimage since the
lifts are spaced by 1/delta. We are thus counting exactly the
lattice upper bound of SharpShiftedHybrid section 1 with A=Z1,
X=X1<=Z1^1.56 and phase F0/z1. No prime condition is imposed:
omit the elementary sieve, use the progression estimate there
with step m=1, and sum over the other coordinate. The long
direction is at least Z1^.02 and the same derivative conditions
hold for F0/Z1 between Z1^1.99 and Z1^2.01. If there is only
one primitive line the bound follows at once. All arguments
are unchanged on fixed enlarged doubled intervals.

Apply local Sobolev with length parameter delta X1 and this
multiplicity. Summing the integrals over i removes all a!=a'
by exact M-point Fourier orthogonality. The remaining integral
over theta forces n=n'; the derivative divided by 2 pi delta X1
only inserts the bounded multiplier an/(delta X1). This proves
(2). In particular no uniform distribution hypothesis on F0/z1
entered the proof.

## 2. Packing the arithmetic factors

It suffices to assume X/Y<=GU^3<=X sqrt(Y), since otherwise
MirrorConductorSieve applies upon increasing B1. It follows
that U is at least a fixed positive power of X by the GU limit.
Use that note's conductor decomposition, treating R<=L^(2A0)
as there, with A0 sufficiently large for H0. For larger R retain
the a sum with its true phase. At fixed z1,t the extra weight
in a, apart from the gcd conditions, has bounded variation after
normalization by the factors used in that note, up to log powers:
alpha=a/(gu)+t/X is comparable to a/(gu), and the reflected
kernel gives exactly e(F0 a/z1) times a constant. Sharp intervals
are admissible by Abel and the same endpoint-uniform Fourier
majorant as in section 3 of that note. The gcd conditions on a
not already imposed by the primitive character are fixed at
g,h,d. For (2) we can therefore use coefficients independent of
z1 after removing scalar phases and summable logarithmic costs.

The product W0 T1 is at least a constant times
         s0 h^2 Z^3 /(sqrt(Y) L^2).
Use Bmin=Z/Y^.7, with a lower floor at 1. The same grouping
proof works since W0 T1/Bmin^3 grows as a fixed power of Y
up to log losses when Z>=Y^.7, and W0 itself grows as a fixed
power of X otherwise. More explicitly, take a factor above Bmin
if one exists (or simply take the empty product against the
full polynomial if Bmin=1), otherwise accumulate until crossing
Bmin. The only obstruction is one factor of length
     B >> W0 T1/Bmin,     Z>=Y^.7.
This is not y since W0>>Z by (3) of MirrorConductorSieve and
X/(GU)>=U^2/sqrt(Y). It is not a truncated Mobius slot since
W0 T1/Bmin >> X^rho/L^2. Hence it is a free slot. As in section
4 there take trivial absolute values over a, freeze all other
factors and use PV. Since
      B >> s0 h^2 Z^2 Y^.2/L^2,
the relative cost R^2/(s0 B) saves Y^.2 before polynomial log
losses (including averaged divisors).

Otherwise write the two lengths B<=C, with B C comparable to
W0 T1. First dispose of the case
               max(h,D,s0/delta)>=Y.
Take the a sum trivially. In (8) of MirrorConductorSieve the
constant term saves L^A0, the linear terms after the h weight
are bounded by
  (delta/s0) sqrt(Z/(D B))/h <= (delta/s0) Y^.35/(h sqrt(D)),
and the quadratic term including the same h weight is
 << (delta/s0)^1.5 D^(-1.5) h^(-2) Y^.25 L.
For h>=Y we must keep the full harmonic h weight, not spend
it in the displayed linear estimate. In this case instead
choose Bmin=Z L^(2A0) from the start: W0 T1/Z^3 >>
s0 h^2/(sqrt(Y)L^2) now dominates L^(8A0+10) by increasing
B1. All the grouping and PV conclusions of MirrorConductorSieve
then hold since W0 T1/(s0 Z^3)>>L^(8A0+10). This retains the
full harmonic weight 1/h. Thus the preceding displayed linear
and quadratic tests are needed only for D>=Y or s0/delta>=Y,
where they save a power with the full harmonic weight retained.

## 3. Saving the numerator on the critical moduli

Now h,D,s0/delta<Y. In particular
 Z1>=U/Y^2,       F0/Z1 comparable to X/(GU),
 U^2/sqrt(Y) <= X/(GU) <= U^2 Y.
The height hypotheses of (2) follow. Also
 B<=C,    B<=O(sqrt(s0) U^1.5 Y^.5)
from the upper bound for W0 T1. Thus
 B Y/delta << U^1.5 Y^2.5 <= Z1^1.55
for large X, using sqrt(s0)/delta <= Y. Apply (2) to the first
polynomial together with the a sum, and (7) of MirrorConductorSieve
to the second. All coefficients are independent of z1 after the
usual interval removals; the Gauss phases are outside this estimate.
Relative to the trivial a cost this gives (8) times Y^(-1/2):
indeed (2) costs delta Z1^2 Y B up to log factors, no more
than (delta Z1^2+B) Y B. The linear terms now save at least
Y^.15 and the quadratic saves Y^.25 up to log powers, without
using the harmonic h weight. Sum the remaining indices with
the same divisor averages as there. Taking B1 sufficiently large
after fixing the desired saving proves (1).

No conclusion is drawn for larger first numerators by this
argument. In particular the length condition on B Y/delta in
the conditioned density proof is not automatic outside (1).


## 4. Wider first numerator: sliding additive blocks

Put M=min(Y,U^(10^(-12))). The precise extension of (1) is
  GU<=X^(1-rho),   L^B1<=Y<=U^.049,   GU^3<=X sqrt(M).            (3)
When Y>M, divide its doubled interval into O(Y/M) consecutive
integer intervals of length at most ceil(M), bounding the sum of
their contributions. Within any such interval write a=a0+j,
1<=j<=ceil(M). The phase e(F0 a0/z1) has absolute value one
and is external to the character polynomial. Only j enters
the bucket twist. Use ceil(32M) equal buckets and repeat (2):
the additive frequencies remain (a0+j)n, of bandwidth O(B Y),
but bucket orthogonality forces j=j', and then positive a
forces n=n'. The right side of (2) is now
             O(delta Z1^2 M sum_n |c_n|^2)
per interval. The same proof includes arbitrary bounded weights
on the original a's. After adding all intervals the improvement
relative to the trivial a count is M^(-1/2), not Y^(-1/2).

In sections 2-3 replace Y throughout the packing, exception tests
and cube comparison by M. The lower entrance GU^3>=X/M suffices
by MirrorConductorSieve. Thus Z1>=U/M^2, F0/Z1 is still in
[Z1^1.99,Z1^2.01], and the one UNCHANGED Y in the bandwidth gives
 B Y/delta << U^1.5 M^1.5 Y <= U^1.549 M^1.5 <= Z1^1.55
for sufficiently large X. All savings previously expressed in Y
are now obtained in M. Since U grows as a fixed power of X on
this entrance region, M>=L^B1 eventually. This proves (3).

