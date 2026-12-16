# Far signed cross without any factor-shape condition

Use the original setting of BlueMirrorAssembly, and the common
residue transformation of VaughanMirrorSignedFull (VSF). This is
a signed estimate, not an upper bound for the positive energies.
All constants below may depend on an arbitrary fixed eps>0.
For upper exponents a,b with

        0<a<=b<=1-eps,       3a+b<=2-eps,                         (1)

the ENTIRE integral on any one middle shell X alpha~T from
  2<=q<=T^a,   sqrt(XL)<q'<=T^b
costs O_eps(X^(1-c)) for some fixed c>0. Allow arbitrary
independent bounded arithmetic masks on both q and q', any
bounded function of their exact gcd (in particular g=1), and
any one sharp lcm interval, or no lcm condition. Since a<1/2,
the first denominator is always small. Thus this is a result
for ALL charges of the mixed term, including the unit projection.
Examples: .39 x .80, .35 x .94, .33 x .99. More generally
one may take q<=T^(1/3) against q'<=T^(1-eps). The estimates
are valid on ALL nonempty shells. No regularity of either
arithmetic sequence, beyond the stated coefficient bounds and
squarefree support from the original b_q, is used.

For a disjoint inclusion alongside SharpMirrorCubicSquare
and VaughanHarperTrueCross, intersect (1) with q'>B(T) where
B(T) is the current whole-square upper limit. Split the
remaining denominator plane into doubled cells (intersected
with the exact small/large boundary). Use TrueCross on its
admissible cells with fixed slack first; use this note on cells
not taken there. In the latter case the two sides still carry
their independent masks. If using a finite staircase of upper
rectangles rather than full doubled cells, first split at all
its exact endpoints. The rule needs no subtraction of two
estimates for different gcd projections. The unbalanced
extensions beyond .67 on the long side are outside the earlier
VSF domain even after its enlargement in TrueCross.

## 1. No Heath-Brown splitting; remove the long-side coefficients

Fix doubled bins A=T^u and B=T^v for q,q' with u<=a,v<=b.
Write g=(q,q'), q=g i, q'=g j, I=A/g, J=B/g. On nonempty
bins the theta support and distinct reduced fractions imply
 X << A B L^3/g,    K=C L^3 A B/(g X) >=1,
where |k|<=K for the nonzero numerator determinant k.
Consequently T is at least a fixed power of X, and
K/min(I,J)<<L^3 T^(1-eps)/X=o(1). Both I,J grow by a
fixed power. Put m=u+v-1, gamma=log_T g, so
 -o(1)<=m,   0<=gamma<=m+o(1).
Take s>0 sufficiently small in terms of the fixed slack.
The exact Fourier-and-lift step of VSF section 1 gives
 |h|<=H X^s,  H=X/T,   # pairs (k,h) <= Z=C X^(2s) T^m/g.
With d,e|g, r=(d,e), d0=d/r, e0=e/r, c0=g/[d,e],
r|k, c0|X+h, the phase for one lifted term is
   e_(e0 i)(M inv(d0 j)),    M=((X+h)/c0)(k/r),
with prefactor c0<=g, and M a nonzero integer. The exclusions
are exactly those in VSF. In particular (g,ij)=1 and (i,j)=1.
All other factors cost X^o(1) after normalization: at fixed
i,k,h the non-arithmetic factors have log-power variation in j
as before. Absorb the independent long-side coefficient by
Cauchy on j. The remaining j test after expanding the square
intersects ordinary intervals (including any lcm cut) and unit
conditions. The short-side coefficients are then bounded
pointwise, not factorized.

## 2. Keep the common part inside the Ramanujan average

Use i,i'~I, p=(i,i'), i=p v1, i'=p v2, (v1,v2)=1. The
notation p here is a positive integer and need not be prime.
For two pairs k,h and k',h' the completed j sum has
  Q0=e0 p v1 v2,     D=M v2 - M' v1,
and the inverse phase e_(Q0)(D inv(d0 j)) on units.
If D=0 then k i'=k' i and h=h', since
  H X^s K I << X^(2s) T^(m+u) = o(X)
by 3u+v<=2-eps. There are O(X^o(1) I Z) such ordered
tuples: for each k,i the number of i' with k i'=k' i is
O((i,k)), and these gcds sum over i at divisor cost.

For D nonzero open the extra j exclusions by divisors as
in VSF. Complete periods cost at most X^o(1) J (D,Q0)/Q0;
the incomplete part costs X^o(1) sqrt(Q0 (D,Q0)) by Weil.
Any multiplier introduced on j is a unit modulo Q0 or the
term is empty. For the complete periods, the crucial estimate
for EACH fixed pair of k,h and k',h' is
  sum_{i,i'~I,D nonzero} (D,Q0)/Q0 << X^o(1).                  (2)
Indeed use
 (D,Q0)/Q0 <= [(D,p)/p] [(M,v1)/v1] [(M',v2)/v2].
The factor e0 was discarded by the trivial bound; the last
two factors use (v1,v2)=1. At fixed v1,v2 the integer D
is INDEPENDENT of p. Sum FIRST over p, using
   sum_{n<=2I} (n,d)/n << (1+log(2I)) tau(|d|)
for any nonzero d, here d=D. The bound is uniform since
|D| is polynomially bounded. Now the v1,v2 sums separate
and the same estimate applies to nonzero M,M'. This proves
(2). Dropping (D,p)/p before this step would lose a full
factor I in the worst bound.

For the incomplete contribution use
  sqrt(Q0 (D,Q0)) <= e0 p sqrt(v1 v2) sqrt((M,v1)(M',v2))
       << e0 I sqrt((M,i)(M',i')).
Summing in i and i' costs O(X^o(1) e0 I^3) by the additive
gcd mean sum_{n<=2I}(n,d)<<I tau(|d|) for d nonzero.

## 3. Assembly

With the factor J from Cauchy and division by (I J)^2 the
three costs in the square are
   X^o(1) [ Z/I + Z^2/I^2 + Z^2 e0 I/J ].
Here Z/I << X^(2s) T^(v-1) and, since e0<=g,
 Z^2 e0 I/J << X^(4s) T^(3u+v-2)/g.
Both save a fixed power by (1). Restore the factor
X/(A B) times c0 I J <= X/g, the lift divisor and harmonic
sums, the t-integral and the doubled bins as in VSF.
Their total cost beyond X is only subpower before the saving.
This finishes the proof uniformly in g and permits absolute
summation after taking each exact-g integral separately.

The remaining obstruction in this version is the incomplete
term Z^2 e0 I/J, not the complete Ramanujan periods and not
the count of zero frequencies. No improvement on the balanced
four-sevenths core is inferred.
