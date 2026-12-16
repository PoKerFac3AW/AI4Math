# A strict power improvement over 19/24 on specified high-complexity arcs

Paper argument for the genuine von Mangoldt sum. Write e(t)=exp(2 pi i t).
Suppose that a/q is reduced, E=alpha-a/q and
            X^.472 <= B=max(q,q X |E|) <= 2 sqrt X.
There is an absolute c>0 such that
          |sum_{n<=X} Lambda(n)e(alpha n)| << X^(19/24-c)               (1)
provided at least one of the following holds:
    (a) B<=X^(.5-.001);
    (b) q<=X^.495;
    (c) q has a divisor d with X^.005<=d<=X^.025.
The decimal constants are merely convenient fixed numbers. We do
not claim (1) on the remaining moduli near sqrt X or assign a
numerical size to the saving c. For clarity, one can replace the
constants .001 and .005 in (a),(b) by any fixed positive savings
from exponent .5, and in (c) take a fixed closed interval strictly
inside (0,1/30) of logarithmic divisor sizes. The proof only
requires strict inequalities in the limiting exponents.

Use MPR = Maynard-Pandey-Radziwill, Exponential sums over primes,
https://arxiv.org/pdf/2608.14777, and CGL = Chen-Gupta-Li,
https://arxiv.org/pdf/2507.08296 Theorem 1.1. We work with limits
of logarithms divided by log X. Thus a strict power saving follows
by contradiction: if no such saving holds there are X tending to
infinity with a left side at least X^(19/24-o(1)). Pass freely to
subsequences of bounded exponent parameters, and keep one of the
three alternatives throughout.

## 1. Reduction and the closed combinatorial boundary

Some doubled interval x<n<=2x must give this lower bound up to
log factors. Necessarily x=X^(1+o(1)). Indeed for a prefix length
Y comparable to x choose its own Dirichlet approximant a'/q' with
q'<=sqrt Y and error at most 1/(q' sqrt Y), and use MPR Theorem 1.1.
If it agrees, B_Y>=min(1,Y/X) B. Otherwise
    1<= q' B/X + q q' |alpha-a'/q'|
gives q'>=X/(2B) or q' Y |alpha-a'/q'|>=Y/(2q). Thus the first
term Y/sqrt(B'_Y) is always O(X^.764+X^.75). The second term
Y^(19/24) forces the asserted scale. This reasoning works for
a doubled interval by subtracting its two prefixes.

Set s=lim log B/log X, .472<=s<=.5. Use the Mellin and character
reduction of MPR Proposition 3.11, with parameter max(q,q x |E|)
and T=(1+x|E|) x^o(1) as there. In particular log(qT)/log X tends
to s. Although the parameter may exceed sqrt x by a subpower
factor, the reduction itself still applies: the smooth saddle
estimate requires no such upper cutoff, MPR Lemma 3.3 allows
x^(4/9)<=max(q,q x |E|)<=x, and qT<=x^(.5+o(1)) in all exponent
comparisons, including Lemmas 3.8 and 3.10. We use the reduction,
not an extrapolation of Proposition 3.11's conclusion.

As in that proof the resulting polynomial product must have
character-time first moment at least X^(19/24+s/2-o(1)).
Terms with at most four factors cannot do this by MPR Lemma 3.8
and their Perron removal of cutoff, since max(1,s+.5)<19/24+s/2.
For k>=5 remove the product cutoff as in their Lemma 3.10 and
absorb the common shift into the coefficients. Write l_i for the
limiting length exponents, sorted decreasingly. They are nonnegative,
sum to 1, and every two distinct lengths have l_i+l_j>=s/2>2/9
by MPR Lemma 3.3. No subsum b may lie STRICTLY between 5/12 and
7/12: MPR Lemma 3.5's displayed Cauchy calculation then gives
exponent at most
 max(1,s+1/2,s/2+1-min(b,1-b)/2)<19/24+s/2.

It follows that k=5 and l_1+l_2<=5/12, including equality.
Here is the boundary check following MPR Lemma 3.2. Let j be
maximal with l_1+...+l_j<=5/12. Then l_(j+1)>=1/6, so j<=2;
j=0 contradicts the sum of two remaining disjoint pairs. If
j=1, l_1+l_2>=7/12 forces k=5 by the same two-pair argument.
Then l_5<=5/36, l_1+l_3>5/12 hence >=7/12, and l_1+l_5<7/12
hence <=5/12. Thus l_2>=7/36, and l_4+l_5<=2/9, impossible.
Consequently j=2. Among lengths starting at l_3 take the maximal
initial segment with sum <=5/12. Its size is at least two, and
again at most two since the next entry is >=1/6. Thus l_5>=1/6
and l_3+l_4+l_5>=7/12, so l_3+l_4>=7/18. Hence all lengths from
l_5 onward sum to <=2/9, forcing k=5. Every pair sum b now lies
in [3/8,5/12], since the largest three sum to <=(3/2)(5/12).

## 2. Average the ten pairs, not just one grouping

As in MPR Lemma 3.7 choose a common dyadic level set of all five
polynomials, separated by at least one in time for a fixed character.
Let w be the limiting exponent of its cardinality, and let the
five values be X^(l_i/2+v_i+o(1)). We must have
                    w+sum_i v_i >= 7/24+s/2.                    (2)
There is no assumed sign on v_i. This level selection follows by
discarding absolute values below X^-10, subdividing the rest, and
taking a separated subset of size at least a constant times the
sum of the time measures over the characters. To make the
primitive-character convention explicit first fix a common inducing
conductor r|q, losing at most tau(q)=X^o(1). Absorb 1_{(n,q)=1}
into every coefficient. The induced characters now correspond to
distinct primitive characters at r. Write t=lim log(rT)/log X<=s
and p=lim log r/log X<=t.

For a pair put b=l_i+l_j and v=v_i+v_j. Use its product polynomial
of length X^(b+o(1)), with divisor-bounded coefficients as in MPR.
Splitting its fixed-multiple support into boundedly many dyadic
pieces does not change the exponents (for each pair separately
at least one piece is large on a positive fraction of the set).
The classical second-moment estimate at separated points gives
                            2v<=s-w.
For instance integrate the polynomial and its derivative on unit
neighborhoods, applying MPR Lemma 3.4, and use b<s. CGL Theorem
1.1 applies because b>=3/8>2t/3; if rT is bounded use the trivial
w=0 and the same second moment bound on the polynomial at length b
to get 2v<=b-w. In the CGL estimate choose the full divisor r.
The four terms give
      v <= max( (b-w)/2, (D-w)/4 ),
      D=max( t/2+b, t+p/3, t+2b/5 ) <= s/2+5/12 =: D0.
The last bound uses s<=1/2 and b<=5/12. The same conclusion
holds if the level exceeds the nominal length by X^o(1), by
absorbing coefficient losses as usual.

Every v_i is counted four times. Summing over all ten pairs gives
  sum_i v_i <= min( (5/4)(s-w),
                max( (5/4)(5/12-w), (5/8)(D0-w) ) ).
If the first entry of the inner maximum suffices, then
w+sum_i v_i<=25/48-w/4<7/24+s/2. Otherwise maximize the minimum
of the decreasing and increasing affine bounds in w, giving
       w+sum_i v_i <= 3s/4+D0/4 = 7s/8+5/48.
This is strictly smaller than (2) unless s=1/2. Equality then
requires w=1/3 and every pair v=1/12. Thus (a) is excluded.

## 3. A single shortest pair suffices for a strict improvement

Choose a shortest pair, with b<=2/5 by averaging. At w=1/3
the first bound (b-w)/2 is strictly below 1/12, so D must be
at least 2/3. Its terms t/2+b and t+2b/5 are at most .65 and
.66. Hence t=p=.5, excluding (b). In particular q/r=X^o(1).

In case (c), let d'=gcd(r,d). Since d/d' divides q/r, its exponent
g=lim log d'/log X lies in [.005,.025]. Use CGL Theorem 1.1
again on this same pair, but choose its free divisor q1=r/d'.
Then D is replaced by
    max(t/2+g/2+b, t+(p-g)/3, t+2b/5).
The three terms are strictly below 2/3 by g<1/30, g>0, and
b<=2/5. This contradicts (2) and proves (1).

Consequently on the middle support of MirrorRationalPeak, plates
above X^(19/24-c') for some fixed c'>0 are already within the
O(X log^2 X) budget except possibly at rational approximants
with B>X^.499 and q>X^.495 and no divisor in [X^.005,X^.025].
Indeed the lower rational range is covered by MirrorRationalPeak,
and for the original taper partial summation applies (1) uniformly
at prefix lengths between X/(2L^2) and 2X: if the dyadic scale
changes, the same limiting exponents and strict alternatives above
hold, with a fixed constant or log-power slack in B. The background
there costs O(q) for noncentral fractions. This last statement uses
ordinary RH through MirrorRationalPeak, not in the proof of (1).

