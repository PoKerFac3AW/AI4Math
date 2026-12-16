# Short-arc sampling of the d phase removes a small-numerator restriction

Use the direct denominator set-up of MirrorDirectFirst, with all the
same independent lcm and second denominator interval cuts. In a first
cell 1<=a<u define F=XY/(GU), H=X/(GU²). Suppose
        F>=U² X^delta,          G Y²>=F X^delta.                 (1)
Then the continuous reflected integral over these boxes saves a power
of X for every fixed delta>0. Unlike MirrorDirectFirst this does not
assume Y²>=U X^delta. For example G=.36, U=.23, Y=.09, F=.50 in
exponent notation works with delta=.02, while 2*.09<.23 and
.36+3*.23>1. In other notation the second test reads q²Y>=X U X^delta
up to dyadic constants; (1) indeed forces the first denominator above
sqrt X. The argument is elementary after Ramanujan opening.

Follow MirrorDirectFirst and MirrorFirstMean except for the d square.
In particular H>=U X^delta/Y>>X^delta, so the long-repeat case
J=Y l/T>=X^epsilon, epsilon=delta/10, is unchanged. In (4) of
MirrorFirstMean retain (a,t)=1 in E. With T comparable to RU, D to G/R,
(4) still holds for
  E² = l/(YT D²) sum_{t~T,l|t} sum_{a~Y,(a,t)=1}
    max_I |sum_{d~D,d in I,h|d,(d,tpa)=1}
          mu²(d) d^(i tau) e(X (a/t)/d)|²,
where p denotes the product of all the fixed exclusion indices.

We prove the alternative bound
 E² << X^o(1) (1+F l/(YT))/(D h) * (1+D/(h F)).                  (2)
Expand (d,tpa)=1 by b|d,tpa; Cauchy costs tau(tpa)=X^o(1).
For fixed b drop the test b|tpa after squaring and set w=lcm(b,h).
Remove the interval maximum by the dyadic tree in d. On a tree node
write S(x)=sum c_d e(X x/d), where |c_d|<=1 and w|d. The sample
points x=a/t are in an interval of length O(Y/T) and are separated
on the REAL LINE by >> l/T² (since l|t,t' and the fractions are
reduced). Frequencies X/d are separated by >>X w/D². The elementary
sampling inequality gives on the enlarged interval I* of length O(Y/T)
  sum_x |S(x)|² << (T²/l) int_{I*} |S|²
                         + (int_{I*} |S|² int_{I*}|S'|²)^(.5).
Indeed average |S|² on disjoint intervals about each point of length
a small multiple of l/T², then use the fundamental theorem of calculus
and Cauchy. The enlargement fits since l<=2T and Y>=1 up to constants.
Integration of distinct exponential pairs and the harmonic bound for
reciprocal spacings yield
  int_{I*}|S|² << L (Y/T+D²/(X w)) sum_d |c_d|²,
and the derivative satisfies the same bound times O((X/D)²).
At each tree level the sum of coefficient squares is O(D/w).
Consequently the total for b is at most
  X^o(1) (T²/l+X/D) (Y/T+D²/(X w)) D/w.
Now sum over b using sum_{b<=2D} 1/lcm(b,h) << X^o(1)/h and
w>=h, and multiply by l/(YT D²). Since F is comparable to XY/(DT),
this proves (2). In particular the denominator reduction t/l in the
polynomial must NOT be performed in the d phase a/t itself.

Finally take J<X^epsilon. In (4) of MirrorFirstMean, after factoring
out X^(1+o(1))/(hl), the square of the residual factor is at most
  C X^epsilon (1+R/(Hl))
    [ U/(G Y l) + F/(R G Y²) + U/(R Y F l) + 1/(R² Y²) ].       (3)
Here the last term 1/(R²Y²) by itself is NOT a power saving when Y
is small. If Y>=X^(delta/10), (3) suffices: GY>=U X^delta from
(1) and Y<=O(U), F>=U² X^delta, H>=X^delta, R<<G. Every term,
including the product with R/(Hl), is then O(X^(-delta/10))
after the displayed loss. For smaller Y use the following stronger
d estimate, essential even if the dyadic ranges are tiny.

By (3) we may also assume R<X^(delta/10), since a larger R saves
in its last term and the extra R/(Hl) leaves at least 1/H there.
For each fixed t,a expand mu²(d)=sum_{v²|d} mu(v) and (d,tpa)=1
by b|d,tpa. Now h is squarefree (it divides the squarefree b of the
second Ramanujan opening, distinct from the present b). For the
reciprocal derivative step we must not differentiate an unbounded
Mellin twist d^(i tau). We explain first how to remove it in this
short case. Instead of the Fourier step for joint monomial cuts,
use the following ordered dyadic separation of the second divisor
b2 (the b of MirrorDirectLater) from d. For fixed r,t,k each
monomial test gives an upper or lower bound on b2 monotone in d,
or a cut on d alone. Represent allowed b2 as a prefix difference;
a prefix [1,B(d)] is the disjoint union of aligned dyadic tree
blocks with at most one block per scale. At each scale the set
of d selecting a given block is an interval, and these intervals
are disjoint. A bounded number of monotone restrictions may instead
be intersected by taking the upper minimum and lower maximum;
split d at their real monomial crossings and at equality of upper
and lower bounds first (integer rounding is then harmless).
A zero exponent of b2 imposes only a d interval. The logarithm
is still separated by the s integral. Thus when ranging over
the blocks, the d sums become DISJOINT interval sums; no twist
in d remains. First-side masks here are the basic size bins and
alpha weight with bounded d variation as in MirrorFirstMean.
The matching n1 polynomials over all blocks have sum of squared
coefficient norms at most X^o(1) X/(D l h) by divisor counting.
Accordingly (4) holds with E the norm of the disjoint d sums
over blocks rather than a single interval maximum: use Cauchy on
(t,a,block) followed by the large sieve separately on each block.
For each t there can be X^o(1) choices of r|t; take their estimates
by Cauchy. This construction, however, costs variation for each
distinct d interval, so we specify how to bound their squared sum.

For each v and exclusion b set w=lcm(h,b), v=v0 v1 with v0|w,
(v1,w)=1. Both w and v are squarefree on contributing terms.
Thus d is a multiple of w v1². For P=D/(w v1²) with P>=1/2,
the ordinary second derivative test on such a progression bounds
every subinterval sum by O(sqrt F+P/sqrt F), since the phase at
scale P is comparable to F. Partial summation permits the scalar
of bounded d variation already separated in (4). The sum of the
absolute trivial bounds over the disjoint intervals is O(P), so
the l2 norm across those intervals is at most
   O(F^.25 sqrt(P)+P/F^.25).
Sum this by the triangle inequality over v1 (harmonic and inverse
square sums), v0|w, and b|tpa. Since w>=h this gives
   E² << X^o(1) (sqrt F/(D h) + 1/(sqrt F h²)).
Inserting in (4), with R<X^(delta/10), leaves in place of (3)
   O(X^epsilon (U sqrt F/(G Y) + U/(Y sqrt F))).
The second term saves since sqrt F>=U X^(delta/2);
the first is at most U Y/(sqrt F X^delta) by (1), also sufficient
for Y<X^(delta/10). This proves the full statement, without
assuming a power lower bound on Y or differentiating rapid Mellin
twists.

