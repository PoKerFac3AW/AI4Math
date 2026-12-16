# Signed common-residue cancellation for the balanced 211 mirror

Paper estimate, original b_q and nonconjugated BlueMirrorAssembly
integral. No ratio replacement, no extra hypothesis. K below is a
cardinality, not the Fourier kernel (denoted by K0 instead).

Take a smooth positive-frequency shell alpha~T/X, H=X/T,
T>=X^.91. Let the two large denominators i~I and j~J be coprime,
with I J>X, each of I,J between X^.51 and X^.61, and arbitrary
separate bounded masks on the two denominator sets. Mark the
first set by requiring that each i have ANY divisor v~V. No
condition is needed on the other set. Restrict the numerator
determinant
                     k=a j-a' i
to ANY common set of K nonzero signed integers, each of size
<=C L³ I J/X (larger values do not overlap). Suppose, with a
fixed power margin δ>0,
      H K <= X^(-δ) min( V, (J²/(I V))^(1/4) ).                   (1)
Then the contribution has modulus O_δ(X^(1-ρ)) for some ρ>0.
The modulus here is OUTSIDE the signed sum; even independent
unit coefficients indexed by k are allowed. This holds in either
orientation, and allows adding over logarithmically many boxes.

Example: R=T^(1/7), I,J in [R^4,R^4.005], T>=X^.95,
V in [R^.995,R^1.005]. Then H K<=R^.74 suffices, even for
the exactly balanced 211 on one side and an arbitrary 22, 211
or other mask on the other side. Concretely at T=X^.98 the
full allowed determinant range has order R^(.857...+O(.01))
up to logs; one may take ANY R^.59 of its indices at once.
There is no claim for the union of all such sets. In particular
the full target H K~R^1 is still above the threshold.

## 1. Getting the actual signs on a common residue

Put e_i(x)=exp(2 pi i x/i). For any fixed k in the support,
a is determined by a=k inv(j) modulo i. The first primitive
condition is (k,i)=1 and the second is (k,j)=1. For a in
1,...,i-1 the representative a'=(a j-k)/i is in 1,...,j-1:
indeed |k|<min(i,j) on these boxes. This also proves there
is no missing endpoint. In the integral put t=X(alpha-a/i).
The two transform arguments are t/X and (t+z)/X with
z=X k/(i j). The oscillation is exactly e(t)e_i(Xa).
Write the smooth shell multiplier as H W0(H alpha), where
all fixed derivatives of W0 are uniformly bounded and its
support is in a fixed compact subset of (0,infinity).
We may assume H>>L² since otherwise the middle shell vanishes
or H is still at least a fixed multiple of L².

For |t|<<L³ periodize H W0(H(a/i+t/X)) as a function of a/i.
There is no change on [0,1) since H|t|/X=o(1) and the support
is away from the endpoints after scaling. Its Fourier series is
        sum_h What0(h/H) e(h t/X) e_i(h a).
Thus the combined phase is
                 e_i((X+h) k inv(j)),                             (2)
not the phase for a Hermitian energy. The Fourier coefficients
are bounded and negligible beyond |h|<=H X^s, where s>0 can
be chosen arbitrarily small; sufficiently many derivatives
give any required power of decay.

Including d alpha=dt/X and the two b weights, the prefactor
is X/(I J). All remaining coefficients can be separated into
individual i,j,k,h weights bounded by X^o(1), with total
X^o(1) separation cost. Indeed Ib_i,Jb_j are subpower. At
fixed t use the two factors K0(t/X)/X and K0((t+z)/X)/X with
their theta cutoffs; the variation in z is supported on
|z|<<L³, all fixed z derivatives bounded since n<=2X in K0.
Fourier-expand in log(i/I), log(j/J) after smooth compact
extensions; all scaled derivatives cost only log powers,
uniformly over k. Each resulting k coefficient has the same
summable envelope in the harmonic indices. Integration over
t costs another log power. The tests (k,i)=(k,j)=1 stay
inside the sum below. Actual weights need no more separation
than this.

## 2. Common j completion and collisions

For each i in the first mask choose just one v~V dividing it
and put w=i/v~W=I/V. Keep the indicator of this choice inside
the arbitrary coefficient a_(v,w); no factorability is assumed.
Write B=ceil(H X^s), M=K(2B+1). Discard the trivial empty case.
After removing the prefactor, the sum is
 sum_{w,j} b_j sum_{v,k,h} a_(v,w) c_k d_h
      1_{(v w,j)=1,(k,v w j)=1} e_(v w)((X+h) k inv(j)).
Cauchy in (w,j) gives the factor W J up to subpower costs in the
square. In the expansion, for two triples v,k,h and v',k',h',
put
 d=(v,v'), r=v/d, r'=v'/d, Q0=w d r r',
 A=(X+h) k r'-(X+h') k' r.
The j sum is
       sum_{j~J,(j,Q0)=1,(j,k k')=1} e_(Q0)(A inv(j)).             (3)
It is essential to keep the genuine X in A, even where the
residue classes of X at the two denominators are very different.

For A=0, since B max|k| V=o(X) by the stated lengths
(B<=X^(.09+s), max|k|<=X^(.22+o(1)), V<=2X^.61),
the integer identity forces k v'=k' v and then h=h'.
For each k,v the possible v' are multiples of v/(k,v), at
most O((k,v)) choices, with k' then forced. The sum over v~V
of (k,v) is O(V tau(|k|)) by the divisor expansion. Hence there
are O(X^o(1) V M) exceptional pairs, even for a sparse set of
k far from zero. Their contribution to the expanded second
factor is O(X^o(1) W J V M).

For A!=0, expand (j,k k')=1 over divisors l of |k k'|. Terms
with (l,Q0)>1 vanish. For j=l j0, interval completion and
the classical Weil bound give
     |(3)| << X^o(1) [ J (A,Q0)/Q0 + sqrt(Q0 (A,Q0)) ].          (4)
Here the complete periods give Ramanujan sums, and for the
remaining interval the complete Kloosterman sum at additive
frequency n is bounded by tau(Q0) sqrt(Q0 (n,A,Q0)). These
are the same standard bounds used in VaughanMirrorFourSevenths
section 3. There is no need to treat Q0 as prime or squarefree.

The first term in (4) may be troublesome when J>Q0; include
it directly. Put a1=(X+h)k and a2=(X+h')k'. Then
 (A,Q0) <= (A,w) d (a1,r) (a2,r')
         <= (A,w) d (a1,v) (a2,v').
Indeed r,r' are coprime. Therefore
 sqrt(Q0 (A,Q0)) <= C sqrt(W) V sqrt((A,w)(a1,v)(a2,v')),
 (A,Q0)/Q0 <= C d² (A,w) (a1,v)(a2,v') / (W V²).
For the second inequality a simpler bound avoids d entirely:
                   (A,Q0)/Q0 <= (A,w)/w,
since w divides Q0. For fixed v,v',k,k',h,h' with A!=0,
the average over w of (A,w) costs X^o(1). For fixed k,k',h,h'
the separate averages over v,v' of (a1,v),(a2,v') likewise
cost X^o(1). Applying first the w bound and then the latter
bounds gives an average for (4) of
                 X^o(1) ( J/W + sqrt(W) V ).
Since W=I/V, the second expression is exactly sqrt(I V).
After the outer Cauchy step the squared sum divided by (I J)²
is consequently at most
             X^o(1) [ M/V + M²/W + M² sqrt(I V)/J ].             (5)

## 3. Range and the complete-period issue

For (5) we require M²/W to save a power too. This follows from
(1) whenever J sqrt(V)<=I^(3/2), which holds in the balanced
example but is not automatic for arbitrary boxes. In general
one can improve the first term of (4): for fixed v,v',k,k',h,h'
the average over w gives at most
     X^o(1) J d² (a1,r)(a2,r') / (W V²).
At fixed d restrict r,r' to size V/d and use the same divisor
average, now over r,r', dropping (r,r')=1 after applying the
inequality. Relative to all V² pairs this costs
     X^o(1) J/(W V²)
per d. Summation d<=2V therefore costs X^o(1) J/(W V)
in the mean. So M²/W in (5) is replaced by M²/I.
By (1), M<<X^(s-δ) (J²/(I V))^(1/4), and
       J/(I^(3/2) sqrt(V)) << X^(-.15)
from the displayed length bounds. Thus this additional term is
harmless for all boxes. With s<δ/4 all terms now save a fixed
power. Restoring the prefactor gives the assertion.

The common-residue argument gains over taking absolute values
of real overlaps (which costs about X K on a generic dense box).
It uses the actual signed phase and does not rely on positivity
of the full Ramanujan square. Narrowing the determinant set is
a genuine restriction, not a reformulation of its full union.
