# Actual signed overlapping fractions: lcm at most X, noninitial cells

This is a paper calculation under ordinary RH in the notation of
FixedRationalClusters.md. No GRH, pair-correlation hypothesis, or
probability assumption. It concerns a piece of the true signed square
in (R). It does NOT solve (R) or Central.

Expand sum |Z(r)|^2/r over the indicated middle r in (R). For q<q'
write q=gu, q'=gv, (u,v)=1; D=guv=lcm(q,q'). Retain the cross
terms with

        D<=X,                 a>=u.                         (1)

Thus the frequency a/q is at least 1/g. Then their SIGNED total
(including the conjugate orientation) is O(X L^2). The product
qq' is larger than X L throughout. In fact a dyadic box of g,u,v
of comparable prescribed sizes usually costs O(X*D/X), rather than
O(X*L*D/X) from termwise absolute values. The first cell 0<a<u
is excluded; its 1/a weight makes this exclusion essential in this
argument. We do not use cancellation between different j.

## 1. Initial reductions, with all amplitudes retained

Use eta(n)=n/phi(n). We have |b_q| << eta(q)/q as in the companion
note. All fixed positive integral moments of eta have bounded means,
by precisely the same squarefree expansion. Also eta(ab)<=eta(a)eta(b).
Averages over boxes below always mean division by G U V, not by the
number of admissible triples. Here G<=g<2G, U<=u<2U, V<=v<2V are
dyadic, U<=V, B=GUV<=X, tau=B/X<=1. Dropping any of the arithmetic
or size restrictions after taking absolute values is allowed.

Write z=a/q, z'=a'/q', k=av-a'u. Since both fractions are reduced
and unequal, k is nonzero and (k,uv)=1. In the exact band contributing
to Z, both z,z' are within 2^20 L/X of r/M without wrapping for all
large X, since L^2/M exceeds this width. Thus |k|<=2^21 L. With
a0 the least nonnegative solution of a0 v=k mod u, every candidate
in (1) has
   a=a0+iu,   a'=b0+iv,   b0=(a0 v-k)/u,   c=a0/u,   i>=1.  (2)
For u=1 use a0=0. The primitive test is exactly (aa',g)=1, as
(a,u)=(a',v)=1 already. The bound
 |K(t)| << X/(1+X||t||)^2
follows from the two long boxes defining chi. Thus
 sum_r |K(r/M-z) K(r/M-z')| << X^2/(1+X|k|/D)^2
on our band: at least one distance is >=|k|/(2D) and the other
kernel has l1 norm O(X) on the grid. As r asymp M z here, the
absolute cost of each pair, including its coefficients, is at most
  C eta(g)^2 eta(u)eta(v) tau / (k^2 (i+c)).                 (3)
In particular each box costs O(B tau L) before cancellation.
Boxes with V<exp(sqrt L) thus cost O(X L^2) in total: there are
O(L) choices of U,V together and sum_G B tau << X.

Suppose henceforth V>=exp(sqrt L). Then g<=X/V, so z>=1/g
keeps the entire band well above L^2/M. Also v>|k|, so (2) has
a'>0 for i>=1. Replace r^{-1} by (M z)^{-1}; the relative error
is O(L g/X)=O(L/V) on the truncated kernels, negligible even in
(3). The upper limit r<M/L^2 can be replaced by z<1/L^2:
only the ratio-two boundary strip around z=1/L^2 need be charged,
and there sum_{i>=1} 1/(i+c)=O(1) on that strip, uniformly in g,c.
This costs O(B tau) per box. Now extend r over all residues in the
unweighted kernel product for z<1/L^2, |k|<=2^21 L. Restoring any
missing tails costs O(X^(-9)) per kernel outside its narrow band,
while the other kernel has l1 norm O(X); even O(X^4) pairs cost
negligibly. In these extended pairs a'<q' since z' differs from z by
at most |k|/D and D>=v. Discrete orthogonality gives exactly
 sum_{r mod M} K(r/M-z) conjugate(K(r/M-z')) = M H(k/D),
 H(y)=sum_n chi(n)^2 e(n y).

It remains to bound the sum over admissible g,u,v,k of
 g b_{gu} b_{gv} H(k/D) S(g,u,v,k),
 S=sum_{1<=i, i+c<g/L^2} 1_{(aa',g)=1}/(i+c).              (4)
For these k, |k|/D=o(1). We use both |H(k/D)| << X tau^2/k^2
and the crude |H'(y)| << X^2. The first follows by two finite
differences: ||Delta chi||_1<=2, ||Delta chi||_infty<<1/X,
||Delta^2 chi||_1<<1/X by differencing each long box once, hence
||Delta^2(chi^2)||_1<<1/X. These imply (3) also for (4).

## 2. The harmonic primitive test with bounded mean error

For each p|g let r_p be the number of forbidden residues of i mod p.
Since (u,v)=(k,uv)=1, r_p=1 if p|kuv and 2 otherwise. Indeed, if
p divides u or v one linear factor is a nonzero constant; otherwise
the two roots coincide precisely when p|k. Set
   delta=prod_{p|g}(1-r_p/p),   P_g=log(max(1,g/L^2)).
We can replace S by delta P_g at a total cost O(X L^2).
Replacing 1/(i+c) by 1/i and changing the endpoint to i<=g/L^2
costs O(1). For a squarefree divisor d of g the simultaneous forbidden
conditions on primes dividing d select at most 2^omega(d) residues.
For a single residue with first positive representative w<=d,
the difference of the harmonic sum over it up to Y>=1 and log(Y)/d
is O(1/w+log(2d)/d), by comparing the progression after its first
term to an integral. If restricted to i>R>=1, the error against
the corresponding logarithmic integral is O(1/R) by partial summation,
independently of d,w. Empty ranges have zero main term.

First treat U<exp(sqrt L) or V/U<exp(sqrt L).
Use R=exp(L^(1/4)), paying O(L^(1/4)) for i<=R and its main term.
The remaining error from inclusion-exclusion is O(3^omega(g)/R).
Its weighted mean over g is negligible: eta(g)^2<=4^omega(g),
and 12^omega(g) is bounded by the 12-fold divisor function whose
mean is O((1+log X)^11) by the elementary harmonic sum. These
exceptional U,V occupy O(L^(3/2)) pairs of bins, so (3) pays for
them after summing over G,k.

On the other boxes let W=L^8, R=exp(L^(1/4)). Ignore primes p>W
in the test and in delta. For fixed u,v,k,i up to 2G, a and a'
in (2) are positive and at most O(X); the mean of eta(g)^2 1_{p|g}
over g in its box is O(1/p), by writing g=p g'. Therefore the
weighted mean error from the raw test is O(L^2/W): for each i
at most O(L) such primes divide aa', and sum 1/i=O(L).
For delta use sum_{p>W} 2/p^2 << 1/W after the same averaging.
These bounds allow all g-dependent cutoffs by majorizing positive
errors before summing.

Next discard inclusion-exclusion moduli d>R supported on p<=W.
Both the raw and main terms have weighted mean error bounded by
  C L sum_{d>R squarefree, p|d=>p<=W} 8^omega(d)/d = o(1).
Indeed average eta(g)^2 1_{d|g} << eta(d)^2/d, then apply Rankin
with exponent 1/log W: the cost is at most
  C L R^(-1/log W) prod_{p<=W}(1+8e/p)=o(1)
even using sum_{p<=W}1/p<=1+log W.

For d<=R we require an averaged estimate on small residues w.
Fix u and i=w. As v ranges over (v,u)=1 and (k,uv)=1, the possible
a=i u+a0 lie in [iu,(i+1)u). For every hit assign e=gcd(a,d), f=d/e. Then e|a, f|a'
and (a,f)=1 even if a,a' have a common factor of k. For each
e|d there are <=u/e+1 choices for a, and (a,u)=1. Now
a v=k mod u f, so there are <=V/(u f)+1 choices for v.
Since U>=exp(sqrt L) and V/U>=exp(sqrt L), this gives at most
C 2^omega(d) V/d hits per u. By Cauchy with bounded second
moments of eta(u)eta(v), their weighted proportion is
O((2^omega(d)/d)^(1/2)). Average also over d|g. The total weighted
mean error from the small moduli is bounded by
 sum_{d squarefree} C eta(d)^2/d *
    [log(2d) (2^omega(d)/d)^(1/2) + 2^omega(d) log(2d)/d],
which converges by the Euler products at exponents greater than 1.
This proves the claimed replacement in (4).

## 3. Signed cancellation in the exact coefficient

For fixed g,u,k on a box, admissible v form an interval subject to
(v,uk)=1, after fixing the other coprimality conditions. If g is not squarefree its
b_{gv} is zero. Otherwise expand it without approximation:
 b_{gv} = mu(g)mu(v)/(gv) 1_{(v,g)=1}
     sum_{l<=3X/(gv),(l,g)=1} mu(l)/l 1_{(v,l)=1} log(3X/(gvl)).
The condition (v,g)=1 here makes delta independent of v. The extra coprimality is crucial
and follows directly from mu(gv).

For any positive integer P<=X^6, ordinary RH gives uniformly
  |sum_{n<=Y,(n,P)=1} mu(n)| << Y^(3/4) exp(C L^(1/4)).
Indeed use the classical RH consequence M(y)<<y^(3/4) with the
same excluded-prime convolution as in FixedWindowMobius.md.
The cost is prod_{p|P}(1-p^(-3/4))^(-1), with logarithm O(L^(1/4))
by ordering the O(L) distinct primes and comparing to n^(-3/4).
This is NOT an estimate in arithmetic progressions.

To see explicitly that the H multiplier is affordable, boxes
tau<L^(-5) cost O(X) altogether by (3). In the others use partial
summation on V<=v<2V for each l, including the upper cutoff
v<=3X/(gl). The smooth factor H(k/(guv)) log(3X/(gvl))/v has
supremum plus total variation O((X/V) L (1+|k|/tau)).
The condition (v,ukgl)=1 is covered by the estimate with P<=X^6.
Summing 1/l, then multiplying by 1/g, gives
 |sum_v b_{gv} H(k/D) delta| << X/g * V^(-1/4)
       exp(C L^(1/4)) L^2 (1+|k|/tau).
Multiplication by g|b_{gu}| P_g and summation over g,u costs
at most O(G L) more, by bounded means of eta. Since V>=exp(sqrt L),
this is negligible after summing all boxes and k. Combining with
section 2 proves (1).

## Limitation

The term i=0 would introduce u/a0, not 1/(i+c) with i>=1.
Its harmonic bias is not covered by the O(1) replacement above.
Neither D>X nor that first cell has been paid for. The calculation
is a genuine fixed-j signed estimate for the stated region alone.
