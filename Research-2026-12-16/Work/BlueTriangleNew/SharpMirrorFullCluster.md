# A single sharp asymmetric cluster straddling four sevenths

Paper argument under ordinary RH. Use BlueMirrorAssembly's
unchanged b_q,K,W,X and middle shell at X^.91<=T<=X. Put
 L=log(2X), J=log L, h=4/7, rho=1/sqrt(L J).
For any fixed K1,K2>0 let
          T^(h-K1/J) <= q <= T^(h+K2 rho).                       (1)
For ANY two intervals inside (1), independently and with sharp
endpoints, including two copies of the entire cluster, the
signed coprime integral on this shell satisfies
 |int W(alpha) e(X alpha) shell(X alpha/T)
              sum_{(q,q')=1} Z_q(alpha) Z_q'(alpha) d alpha|
        <<_{K1,K2} X L.                                         (2)
There is no ordering or comparison between the denominators.
This handles all interactions between the two halves, not the
sum of same-scale estimates. The left part has order L/J doubled
intervals and the right part order sqrt(L/J); both are growing.
Both exponents approach h; these are NOT fixed-power extensions.
The lcm exceeds X L automatically for large X by T>=X^.91.

Notation: SMQ=SharpMirrorQuantitative, SMS=SharpMirrorSmallMass,
SDD=SharpMirrorDyadicDivisor, BPC=BlueHarperPrimeCharge,
BHJ=BlueHarperJoin. In contrast to SMQ we need no worst-case
divisor loss even on exceptional spectra. We give the quantitative
details since exp(O(L/J)) would not suffice here.

## 1. One signed deletion and the budget in the COMMON projection

First delete the BPC long and nonsmooth charges, ON THE ENTIRE
ORIGINAL INTERVAL on each side. Its hypotheses hold: the full
intervals are between sqrt(X L) and T^.6, their cuts are intervals
in x for each fixed rough b, and the alphabet is p<=X^.1.
Keep exactly D in the set S of BHJ (1): D=d E, squarefree,
d<=H_BPC built out of p<=L^C and E built out of p>X^.1.
Here H_BPC is the BPC charge cutoff, not X/T. All uses of
positive norms below are AFTER that signed deletion, in this
same Hilbert space of D and m=X alpha with measure phi(m/T)dm/T,
phi a fixed Gevrey-2 nonnegative majorant supported away from 0.
Write P_D=sum_{D|q} Z_q with each indicated mask.

Split each interval only at T^(h-rho) into I_- below and I_+
above. The latter is further split into Y(q)>=T^delta and
Y(q)<T^delta as in SMS, with
 delta=20(1+K2)rho,    Y(q)=the full part on p<=T^.13.
Only these three vectors are used. The last, small-Y, vector
is bounded in squared norm by O(X L) directly by BHJ section 2:
for fixed x=Y(q), all possible rough q/x lie in an interval
of logarithmic length <=(1+K2)rho log T, so its reciprocal-phi
mass is O_{K2}((1+rho L)/L) by the Chebyshev argument there.
Thus the short charge cost J0 is
 << J(1+delta L)(1+rho L)/L <<_{K2} 1.                           (3)
The windows in the original BPC x coordinate are still intervals
for each fixed b by BHJ section 1. In particular (3) already
pays the full width ONCE, not once per pair.

We prove the squared norm O(X L) for each of the two remaining
vectors. On their physical and common-frequency axes the relevant
arithmetic budget on the WHOLE cluster is
 sum_q #{D in S:D|q} sigma_1(q)/phi_E(q)^2 <<_{K1,K2} L,          (4)
where phi_E denotes Euler's totient. Indeed the count is at most
2^10 tau0(q), with tau0 counting squarefree divisors supported
on p<=L^C. For squarefree q write the weight as
 q^(-1) product_{p|q} c_p, c_p=(1+1/p)/(1-1/p)^2.
Open tau0 by d|q. The sum of product_{p|d} c_p/d over those d
is O(J) by Mertens. For q=d u the remaining harmonic sum with
product c_p on u is O(1+L/J), uniformly in d: expand by
squarefree s|u with factors c_p-1=O(1/p), then sum multiples
harmonically on an interval of logarithmic length O(L/J).
This proves (4).

The common-frequency axis follows by SDD (3) with the actual
D count. On the physical axis use SDD section 2 on each FULL
interval I_-,I_+ with all D: only the off-zero Fourier terms
of this axis need its RH Mertens bound, valid on arbitrary sharp
intervals with upper limit <=T^.58, and still saving a fixed
power after summing via D|g m m'. Its zero-frequency intersection
is bounded by (4). For the small-Y portion of I_+ use SDD's
rough physical large sieve: P=q/Y(q)>=T^.50, at most five
large primes, and (T^.58/P)^2 << X/P. Sum D last by (4).
Subtract INSIDE the physical norm to obtain the large-Y part.
The freezing and interpolation errors summed even over all D
still have fixed power slack. Thus the axes of both required
vectors cost O(X L).

## 2. A logarithmic-loss version of SMQ (6)

In the range of SMQ (6), replace E in that inequality by L^O(1).
Use the established Kim-Sarnak bound 2nu<=7/32=:beta for the
congruence levels with trivial character (see e.g. Drappeau,
https://arxiv.org/pdf/1504.05549 section 4). No improvement
on it is needed. Repeat SMQ (4)-(5) with A0=L^B and use the
improved exponent beta on both decreases of the exceptional
weight. Normalize as there. For Q>C1 A0 M,
 F(Q) <= C L^C [ A0^beta + A0^(2beta-1) max_{Q'~Q/A0} F(Q') ].
Choose B a sufficiently large fixed absolute number, so the
second coefficient is <=A0^(-1/2), using 1-2beta=9/16>1/2.
The actual product of coefficients until Q*<=C1 A0 M is
<= (Q*/Q)^(.48), absorbing fixed comparability constants per
step for large L. At the terminal level Q*>=M use (2) of SMQ
or (1) with the unweighted exceptional estimate to obtain
 F(Q*) << L^O(1) (Q*^2/M)^beta << L^O(1) M^beta.
In SMQ section 3 we have Q=R>=T^.54 and M<=T^.34. Thus
 (M/R)^(.48) M^beta <= T^(-.20*.48+.34*7/32) < 1.
The additive costs in the recurrence sum geometrically. This
proves (3) there with L^O(1) in place of E, without its divisor
base case. In the m=0 term of SMQ (6) the previous worst-case
divisor bound is harmless since
 D sqrt(R N)/sqrt(C D R max(C,R)) <= T^((.31+.45-1.12)/2).
Alternatively use Cauchy over n and the mean square of tau.
The rest of (6) used only fixed log powers. This proves the
stated logarithmic-loss form.

## 3. Selection with an upper bound, not a single dyadic q

Use the off-axis expansion of SMS section 2, denoting the
determinant by D_det and the projection by D. On I_- set
 theta=h-rho, eta=rho/10, no Y test, M=1 in SMS (3).
On the large-Y part of I_+ set
 theta=h+K2 rho, eta=rho/10, M as in SMS (3).
In both cases take
 b=2theta-1+eta, c=min(h/2,2-3theta-eta), epsilon=c0 eta
for a sufficiently small fixed positive c0. At i~A put
 f=theta-log_T A (up to O(1/log T)); this is an EFFECTIVE
deficit, not necessarily log_T(g m). Because g m i<=T^theta,
 f>=log_T(g m)-O(1/log T). Similarly use f' for j~B.
There is no dyadic localization of the original q interval.
The product of the HB slots with M now has exponent theta-f
by definition. Nonempty U<<X^(2epsilon) A B/T gives
 f<=2theta-1+O(epsilon+1/log T), hence b0=b-f>0.

For e=log_T(size of M), the key inequalities in SMS section 3 are
 theta-2c < f+e,        2b-c < 2(f+e),       b+.13<c.             (5)
For I_- the left sides of the first two are -rho and
-4rho+2eta, and f+e>=-O(1/log T). On I_+ these sides are
7K2 rho+2eta and 7K2 rho+3eta, while f+e>=delta-O(1/log T)
by the true product g m M in SMS (4). Thus all margins in
(5) dominate fixed doubling errors. The same selection proves
that either i=v w with lengths V,D0 satisfying
 T^(b-f)/O(1)<=V<<T^c,     V D0~A,
or one genuine free slot remains with complement <=O(T^(b-f)).
Use the same rule independently on the second side. The HB
identity still spans the possible lengths since theta<.58.

The case of two remaining free variables uses SMS section 5
unchanged: A,B have exponents between .42 and .574 for large
X, both complements have exponents below .15 even after small
fixed progression steps. The Weil endpoint error now uses
3theta/2+b-1=(7/2)(theta-h)+eta=o(1), absorbed by the fixed
smoothing margin kappa. The same sharp BV bounds on the long
slots apply to the WHOLE interval; the Y test was transferred
before that step. This branch has fixed power savings.

## 4. Averaged multiplicities in the selected case

In the notation of SMQ section 4 put C=B,D0=W0,R=V^2.
The same diagonal and off-diagonal proof applies with the
following changes. Let t(n)=tau(n)^a with a a sufficiently
large FIXED integer. For each fixed j>=1 use
 sum_{n<=Z} t(n)^j << Z L^O(1),   sum_{n<=Z} t(n)^j/n << L^O(1)
for Z<=X^O(1), by Euler product in the latter and multiplication
by Z in the former. Also t(nm)<=t(n)t(m). Fixed tuple counts
are dominated by such t, because the local k-fold factorization
count at p^v is at most (v+1)^k.

After the SMS prefix/Perron separations and fixed first-slot
assignments, the absolute weights in the four-variable sum are
bounded, apart from the stated smooth losses and scalar outer
costs, by
            t(c') t(d') t(u) t(v)
for summation variables c'~C,d'~D0, 1<=|u|<=U,v~V. This includes
the possible repeated prime in H_z, the HB multiplicity and the
factorizations of |u|=|l D_det|; t(u) means t(|u|). Indeed
treat each fixed set of comparisons by integral separation with
logarithmic total cost as in SMS, and sum tuple multiplicities
at each product separately. The number of factorizations of
a forced divisor into first assignments and the number of D
choices together are bounded by t(g m m') since D|g m m'
BEFORE dropping the inner tests. This factor is paid in the
outer harmonic sums over g,m,m', never by a worst-case bound.
The n,n' of b_q also have harmonic sums. Signs or reciprocity
only introduce the same smooth corrections as before.

Cauchy in c',d' therefore costs O(C D0 L^O(1)) in the squared
first factor. The weighted diagonal uv'=u'v costs O(U V L^O(1))
before summing the smooth majorants. To see this write
 (u,v)=d (a,b'), (u',v')=d' (a,b') with primitive pair.
For dyadic max(d,d')~Z, there are weighted O(Z^2 L^O(1)) choices
of d,d', and weighted O(U V L^O(1)/Z^2) choices of the pair,
by submultiplicativity (discard impossible Z). For the other
terms group by n=uv'-u'v,r=vv'. For each r the first Cauchy
costs tau(r)<=tau(v)tau(v'); then at fixed v,v',n its cost
is O(1+U gcd(v,v')/V). Summing squared weights over u,u'
costs O(U^2 L^O(1)) apart from t(v)^O(1)t(v')^O(1).
The sum over v,v' of these latter weights times gcd(v,v')
is O(V^2 L^O(1)), by opening the gcd with divisors a|v,v',
bounding its coefficient by a and summing
 V^2 L^O(1) sum_{a<=2V} t(a)^O(1)/a.
Thus the grouped norm is O(U V L^O(1)) since U<<V.
This proves that the logarithmic version of (6) really applies
to the arithmetic coefficients, not just bounded inputs.

For clarity the squared diagonal scale has C D0 << T^(1-eta).
In the off-diagonal K^2 of SMQ section 4 the two critical terms
satisfy
 C D0 R^2 << T^(2theta+3c),  C^2 D0 R << T^(3theta+c).
The latter exponent equals 2-eta on I_+. On I_- we used c=h/2, so both critical exponents are <=2-eta. On I_+ the former
exponent is 6-7theta-3eta<=2-3eta. The other two terms have
fixed margins by continuity. Outside the SMQ (6) range use only
fixed-power slack as in SMQ section 4.

Finally J0=ceil(300/epsilon)=O(sqrt(L J)) is still below L.
The spline and Gevrey truncation costs exp(O(J0 log L)) are
exp(o(L)) in the discarded tails of X^-300 size, not factors
in the retained estimates. Retained smooth separation takes
a fixed number of derivatives. Altogether the off-axis bound
relative to X is at most
 L^O(1) X^O(epsilon) T^(-eta/4)
plus fixed power errors. Choosing c0 small first gives arbitrary
logarithmic savings since eta log T >> sqrt(L/J).
This proves both squared norm bounds.

## 5. Assembly and scope

Add the three square-root norms for each side IN THE SAME
D,m space and apply Cauchy once to the retained signed integral,
using |W(m/X)| dm/X << dm/T on the shell. Add the one signed
tail estimate from section 1. This proves (2) and O(X L^2)
on summing the shell moduli, with all cross terms inside (1).
One may restrict both positive vectors further to the same
subset of S after an independently justified signed deletion.
No positive estimate on the deleted charges is inferred. No
interaction against denominators outside (1) is asserted.

