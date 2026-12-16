# Moving sharp windows on the actual denominators from the Harper gcd form

Paper corollary of VaughanHarperGram under ordinary RH.
Use BlueMirrorAssembly at its original X and its original b_q.
Let 0<ε,δ<1 be fixed. In a doubled middle shell X^ε<=T<=X
write α=m/X, m~T. Consider any bounded joint arithmetic weight
ω(q) supported on 2<=q<=T^(1-δ), with no condition on its
factorization, variation, or sign. Define
       H_j(ω)=sum_q tau(q)^j |ω(q)|²/φ(q),    j=0,1.
We may restrict these sums to squarefree q. For the actual
nonconjugate pairing of two masks in the original integral:

 * without pair restrictions the cost is
     O(X L sqrt(H_0(ω) H_0(ω')))+O(X^(1-δ/4));
 * with the EXACT restriction (q,q')=1 the same holds using
   H_1 in place of H_0.

All estimates here are per shell. A sharper version uses
sum_q tau(q)^j φ(q)|b_q ω(q)|² in place of H_j.
There is no slack loss from hard cuts within a denominator.
The weights may change from shell to shell, but not with the
integration variable inside one shell.

## 1. Direct transfer, with every forced component

For each d set
 P_d(α)=sum_{d|q} ω(q) Zq(α),
 C_d(s)=sum_{d|q} b_q ω(q) prod_{p|q} (p^(1-s)-1),
where here d|q denotes a sum over multiples q and the product
is over the distinct prime factors. We use the ORIGINAL b_q,
so no Mellin inversion of a logarithm and no extra ζ shift occur.
In particular C_d(1)=0. The Dirichlet coefficient at n in C_d
is n sum_{d|q,n|q} b_q ω(q) μ(q/n). Hence by exact inversion
     F_v(C_d)=b_v ω(v) 1_{d|v},
     sum_d ||C_d||_G²=sum_q tau(q) φ(q)|b_q ω(q)|².              (1)
For d=1 alone the factor tau(q) disappears. The norm identity
does not require independence between a cofactor and a prime.

As in VaughanMirrorRough section 1, drop the negligible theta
tails at middle frequencies. The periodic polynomial now has
coefficients a(n) sum_{d|q} b_q ω(q)c_q(n), where a is the
physical tapered exponential and c_q the Ramanujan sum. The
last sum is X^o(1) on 1<=n<=3X, uniformly in d: open c_q by
its divisor formula and use |b_q|<<1/φ(q). Smoothly interpolate
a with error O(L²/X) per point, hence X^o(1) per d in amplitude.
Moving its Mellin inversion to s=1/2+it costs no pole, and the
nonstationary region outside T/L^4<=|t|<=100T costs an arbitrary
negative power by sufficiently many integrations by parts
depending on ε. All bounds are uniform in d. Plancherel first in
m and then log(n/X) therefore gives
   int_{m~T}|P_d(m/X)|² dm/T
       << X/T int_{T/L^4<=|t|<=100T}|ζ(s)C_d(s)|² dt + X^o(1).
In each doubled height interval of size T1 here, the polynomial
length is <=T1^(1-δ/2) for large X. Apply VaughanHarperGram
(1) on that interval and sum T1 geometrically, not by counting
the number of intervals. This proves the bound
                       << X L ||C_d||_G²+X^o(1).                 (2)
The total additive error summed over d is <=X^(1-δ+o(1)).
For the applications below δ=.30 suffices.

For the unrestricted pairing use d=1 in (2) and Cauchy; the
multiplier W(m/X)e(m) is O(X/T). For the coprime pairing insert
1_{(q,q')=1}=sum_{d|q,d|q'} μ(d) exactly. Keep μ(d) in the
bilinear pairing and apply Cauchy in d,m jointly using (1),(2).
This proves both assertions, with the stated small errors by
the elementary bounds H_j<=L^O(1). It would be wrong to use
the d=1 bound alone to select a submatrix of a signed product.

## 2. The moving-window gap from the earlier sixth moment

Take T>=X^.91 and R=T^(1/7). Let x<=T^.009 be arbitrary
squarefree. Given x take two squarefree registers u and v with
all primes >=T^.05 and sizes at most T^.31. Retain any set of
triples with q=x u v squarefree in [T^.56,T^.63], with arbitrary
bounded weights depending on the entire triple, provided
        sum_{u,v allowed at x} 1/(u v) << L^(-2)                 (3)
uniformly in x. No smoothness is needed. There are boundedly
many decompositions per q since the primes of x are distinguished
and each register has boundedly many primes. Thus
 H_1 << sum_{x<=T^.009} tau(x)/φ(x)
                          sum_{u,v allowed at x} 1/(u v) << 1.
The last estimate uses sum_{x<=Z} tau(x)/φ(x)<<log²(2Z) over
squarefree x by the Euler product. Hence on each side one can
use (3) independently in the exact coprime pairing and obtain
O(X L). The lcm equals q q'>X and each q>sqrt(X L).

In particular take ALL x above. Pick p1 anywhere in a fixed
exponent interval such as [.140,.142]. Pick p2 in the doubled
interval starting at R²/(x p1), and a third prime p3 in the
doubled interval starting at R². Put u=p1 p2 and v=p3.
Every prime meets the register-size requirements. The harmonic
mass of p1 is O(1), the other two are O(1/L) each by Chebyshev
in doubled intervals. Thus BOTH q,q' are in [R^4,4 R^4] with
the full first exponent free on each side, INCLUDING x tied
to p1 p2 by the sharp product cut. One may add any individual
sharp cuts, even where membership depends on all four entries.
This is the additional factor L that the independent G treatment
of the shorter register x p1 p2 in VaughanMirrorCoprimePrice
could not recover. It is now recovered by using the G norm on
the WHOLE denominator, including p3.

Equally one may take p3,p4 instead of p3 alone, with p3 in the
same fixed exponent interval and p4 in [R²/p3,2R²/p3].
More generally choose the first register window arbitrarily
depending on x, and the second depending on x and the first
register, even switching between one and two prime slots, as
long as (3) and the size constraints hold. There is no Mellin
separation or multiplication by the number of possible windows.

## 3. Full unsieved denominators with the small gcds kept together

On T>=X^.91 take all q in any ordinary interval contained
in [c T^(4/7), C T^(4/7)] for fixed 0<c<C; use independent
intervals on the two sides. Then H_0<<1 by the bounded mean of
q/φ(q). This covers ALL shapes simultaneously, not just 211.
The uncut signed pairing costs O(X L) per shell. Its equal-q
diagonal fits O(X L²) over the shells by BlueMirrorAssembly.
For the off-diagonal shallow correction lcm<=X or X L^.05,
use VaughanMirrorRough section 4 with only the two interval
cuts and no prime profile. Indeed on a nonempty overlap g
is at least X^.03 for large X since T>=X^.91 and
g=q q'/lcm, and q/g,q'/g >> X^.4/L³. The interval conditions
in g therefore admit the high-derivative reciprocal estimate
there, with power saving even after summing the shells. Thus
the genuine lcm-restricted square in the assembly, summed over
these shells, costs O(X L²) for the two ordinary intervals.

This last result keeps the different gcds together. It does
not isolate gcd one for the unrestricted intervals, nor count
all independently indexed doubled intervals as one band. In
particular H_0 can grow as L on a fixed positive exponent-width
band, and H_1 as L². These are actual costs of this estimate,
not lower bounds for the signed integrals.
