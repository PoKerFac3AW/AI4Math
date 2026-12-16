# Full sharp low-pass, all nonzero small-denominator arcs: pointwise O(X log^2 X)

This uses (3) and the character expansion of GridMajorArcs.md; it is
a signed estimate, not an absolute majorant for arbitrary multipliers.
For every integer n in [X/2,5X/2] and R>=4,
  |integral_{A, |t|<=1/R} E_X(t)^2 e(-nt)/(1-e(t)) dt|
      <<_epsilon X lambda^2.                                         (5)
The arcs A have 2<=q<=P=X^(1/4-epsilon), |beta|<=P/(qX).
No zero arc or minor arc is in (5). The saving over using (1) for all
O(lambda) shells is removal of both log-log factors. It holds also for
differences of sharp cutoffs such as the alias band.

## 1. Exact reduction of the signed rational contribution
The arcs are disjoint since 2P^2<X. In (4) split off everything but the
pole and the zeros with u>4/5. The squared weighted L^2 cost of what
was removed, using the proof of (1) summed over all O(lambda) shells,
is << X^(1-.01), by the C_d power margin and tau(q)=q^o(1).
All mixed terms with this error are o(X) by Cauchy and (1).

For each primitive chi of conductor d let A_chi denote its summand in
A_d, including the pole for d=1. Its retained signed Mellin terms form
a function Z_chi(beta) of L^2(R) norm << sqrt(X) A_chi, independent
of q since the height cap B_d was fixed by d. Its Gauss coefficient
for q divisible by d is a complex number of modulus <=sqrt(d)/phi(q)
times a character of a (up to conjugation) for (a,q)=1. For a pair of
primitive conductors d,e write l=[d,e], q=l m. The numerator character
is a fixed function z(a), |z(a)|<=1, vanishing if (a,l)>1, independent
of m. It remains to enforce (a,m)=1. The two signs of a can be treated
separately.

Replace 1/(1-e(a/q+beta)) by -q/(2 pi i a). The absolute error summed
over positive a<=q/2 is O(q), since each costs O(1+qP/(X a^2)).
The restriction |a/q+beta|<=1/R may now be replaced by 1<=a<=q/R
on the positive side, and analogously for negative a: at most one
boundary a per side is affected, at cost O(q). By Cauchy on the two
Z functions, the bound required for this pair, after taking absolute
values separately for each m but **after** summing the numerators, is
  sum_{m<=P/l} (sqrt(de)/q) (q/phi(q))^2 (1+|S(m)|)
       << lambda^2,                                                  (6)
  S(m)=sum_{1<=a<=lm/R, (a,m)=1} z(a) e(+- n a/(lm))/a.
Indeed multiplying (6) by X A_chi A_chi' and summing costs O(X lambda^2)
by (3). The m weight from sqrt(de)/q is at most 1/m.

## 2. Small m and a uniform reciprocal cancellation lemma
Write L=log(2lambda), M0=exp(100 lambda/L). For m<=M0 use
  |S(m)|<=sum_{a<=q,(a,q)=1}1/a
     <= prod_{p<=q,p not dividing q}(1-1/p)^(-1)
     << lambda phi(q)/q
by Mertens. Since q/phi(q)<<L and the harmonic length is O(lambda/L),
this part of (6) costs O(lambda^2). The constant 1 alone over all m
costs O(lambda L^2).

For M>=M0, M<=P/l and 1<=r<=lambda^8, let V=M/r.
Uniformly over all subintervals I of [V,2V] and nonzero h with
|h|<=2lM, we have for every fixed B>0
  |sum_{v integer in I} e(n h/(l r v))| <<_B V lambda^(-B).          (7)
Here F=|n h|/(l M) lies between X^.7 and 5X. Set
  k=ceil(2 log F/log V),  H=floor(V (V/F)^(1/k)).
For X large, k>=1, k<=.04 L, 2^k<=lambda^.04, and
V^.49<=H<=V^.9: indeed log F/log V>=.7/.25, so the exponent
1-(log F/log V-1)/k lies in [1/2,.9]. In particular kH=o(V).

Apply k ordinary van der Corput differences with positive shifts
1<=h_i<=H. If A is the left side of (7) divided by V, then
  A^(2^k) <= C^(2^k) (1/H + average_{h_1,...,h_k} |S_k|/V)
by iterating the normalized inequality A^2<=C(1/H+average |S_1|/V)
and Jensen; S_k is the differenced exponential sum on the intersection
interval. This inequality follows by averaging translates of the sum
extended by zero, then Cauchy on an interval of length <=3V. The fraction
of tuples with any h_i < H V^(-1/(4k)) is <=k V^(-1/(4k)).
For all other tuples the absolute second derivative of the differenced
phase is between
  (k+2)! F prod h_i /(3^(k+3) V^(k+2))
and
  (k+2)! F prod h_i /V^(k+2),
by integrating its original derivative of order k+2 over the shifts.
It has constant sign and is monotone in magnitude. Since
F H^k/V^(k+2)=(1+o(1))/V and k=O(L), it lies in
[V^(-1.3),V^(-.9)] for large X. Splitting into O(log V) intervals of
dyadically comparable second derivative, the usual second derivative
test bounds |S_k|/V by O((log V) V^(-.35)). Therefore
  A << exp(-c log V/(k 2^k)) <<_B lambda^(-B)
since log V>>lambda/L. This proves (7) without needing a fixed-order
derivative estimate with unspecified dependence on its order.

## 3. Numerator mean square on large multiples
For M>=M0, M<=m<2M with m<=P/l, retain a<=lambda^12 trivially at
O(L). On larger a insert 1_{(a,m)=1}=sum_{r|a,r|m} mu(r).
The mean absolute contribution from r>lambda^8 is
  << sum_{lambda^8<r<=2M} (1/r) (lambda/r) << lambda^(-7),
using the number of multiples in the block. For r<=lambda^8 write m=rv
and use Cauchy in v. The mean square with normalization 1/V is
  (1/V) sum_v |sum_{lambda^12<a<=lrv/R, r|a}
                      z(a) e(+- n a/(lrv))/a|^2
   << lambda^(-12)+lambda^2 lambda^(-30).
Indeed the diagonal is bounded by sum_{a>lambda^12} a^(-2); for each
off-diagonal pair the v range is an interval cut by the two lower
bounds, so (7) applies with h=a-a'. Summing the square roots with
weights V/M=1/r costs O(L lambda^(-6)). Consequently the mean of |S(m)|
with normalization 1/M is O(L) in each large block. Their total cost
in (6) is O(lambda L^3)=o(lambda^2). This proves (5).

## 4. Scope
With the notation of AdaptiveSpectralPeak.md the sharp low-pass still
contains its constant half term and the principal-value integral on
|t|<=1/R off A. On this complement one must in particular keep the
zero arc |t|<=P/X whenever present and all minor arcs. Removing an
already proved extreme-low band |t|<=U_0/X with U_0=X^o(1) does not
affect (5): this band misses A. The remaining zero arc above U_0/X
is not estimated by (5), nor does (2) give a pointwise minor bound.
