# Delta-first on the true coprime top square (paper proof, not Lean)
Notation and claim limits. The formulas below apply to the ordered coprime
denominator square N/2 < q,r <= U=N-Dtop, 1/2<theta=U/N<=1. The
denominator guards P,Q,T are imposed outside: assume P,Q <= N/2 and
T < N^2/4 so they are automatic. In this square q=r is impossible for
coprime q,r>1. The result removes the entire local-density main term,
not the original square or the frozen theorem. All constants below are
uniform in theta.

## 1. Actual masks and how to keep the signs
Take the actual shifts M=N,N-h,N-2h and average the common endpoint
Y=X+j_1+...+j_l, 0<=j_a<J, with X>=2h, 2(X+lJ)+1<=M.
Before taking a real part let i range from Y+1 to M-Y-1, and d,d'
from 0 to 2h-1 with signs + for indices below h and - afterwards.
Write A=M-d-d', B=i-d, C=A-B=M-i-d'. Thus B,C>=1 and A<=N.
For each such triple multiply by the two Haar signs. The exponential
in BlueBCActual.BCsmoothed (namespace BlueMobius) for signed determinant
Delta is
  e(-A Delta qbar/r + B Delta/(qr)),   e(t)=exp(2 pi i t), q qbar=1 mod r.
It is periodic modulo qr. The top coefficients are exactly
  b_q = mu(q) log(N/q)/q,   b_r = mu(r) log(N/r)/r.
Each reduced pair corresponds bijectively to a unit Delta mod qr:
reduce ar-bq modulo q and modulo r and use coprimality; there is no
half-period tie since qr>2. The **actual** cut on centered Delta is
  1_{J |1-e(Delta/(qr))|<4} * 1_{not localEdge},
where localEdge in this comparable square means both
  |Delta| q/r <= 1+(q/N)log N and |Delta| r/q <= 1+(r/N)log N.
There is no need to assume these sharp masks have rapidly decaying
Fourier transforms.

Two distinct uses follow:
* The fixed test shell in section 2 retains the actual i,Y and Haar
  signs. Choose smooth W supported on 1<=|x|<=2, for instance. For
  sufficiently large N this entire support in x=N Delta/(qr) lies
  outside localEdge (|Delta|>=N/4) and inside the chord cut if
  4 pi J/N<4, as for the chosen asymptotic parameters. Both signs
  enter a single transform. This is a weighted subproblem, not a
  partition omitting the sharp edges for free.
* For section 3 restore **all** unit Delta modulo qr, before doing
  inclusion-exclusion. This is legitimate for this subbox as a whole:
  localEdge is paid by the absolute cell bound N times the two
  amplitudes and the endpoint-independent local graph degree / energy
  estimate (BlueNearGraph, BlueNearCell, BlueNearNarrow). For the
  remaining distant terms average over Y first and use the cellwise
  BlueDistant.distant_decay followed by the absolute amplitude sum
  in BlueSmoothSum.distant_sum. Both estimates survive the additional
  denominator restrictions by positivity and jointly cost O(N h log N)
  at each M,h in the parameters of triangle_smooth_RH. Thus this
  comparison is not a claim about any single divisor component after
  expansion, nor about an individual i,d,d'. In particular we never
  approximate the hard mask by a bandlimited smooth function.

## 2. Poisson on a fixed smooth shell and an absolute nonzero-mode bound
Use W in C_c^infinity(R) as above and What(xi)=integral W(x)e(-xi*x)dx.
There is no geometric-series denominator after unfolding the physical i
sum first. The finite endpoint averages have norm one. Insert the unit
condition for q by Delta=s j, s|q, with weight mu(s). Periodize j mod r;
Poisson on each progression gives, before multiplication by b_q b_r,
  sum_{s|q} mu(s) q/(sN) sum_{k in Z}
       What((k q/s-B)/N) c_r(A s qbar-k).
Here c_r is the Ramanujan sum, even in its integer argument. The k=0
term equals phi(q)/N What(-B/N)c_r(A), **independent of q in the
Ramanujan factor**, since s qbar is a unit. Alternatively expand both
unit conditions. Write s|q,t|r, u=q/s, v=r/t, Delta=st j.
The exponent becomes -A j ubar/v + B j/(uv), where ubar is inverse
of u modulo v (use 0 modulo 1). Poisson on j gives
  sum_{s|q,t|r} mu(s)mu(t) uv/N
     sum_{m u+n v=A} What((m u-B)/N),                     (1)
m,n integers of either sign. Indeed m=A ubar+v l. The term m=0 is
exactly the preceding zero mode after summing t. Neither m=0 nor n=0
is silently discarded. The same identity follows by expanding c_r
with v|r and v | A-k u in the first formula.

For positive u,v<=N put y=N/u,z=N/v,w=uv and define
  H(y,z;w)=sum_{y/2<s<=theta y,z/2<t<=theta z,(st,w)=1,(s,t)=1}
    mu(s)^2 mu(t)^2 log(y/s)log(z/t)/(s t).
For (u,v)=1, mu(su)mu(s)=mu(u) on the permitted squarefree s coprime
to u, and zero on excluded s. The full condition (su,tv)=1 supplies
the other cross-coprimalities, not an independence assumption.
Consequently the weighted sum of (1) over the square is exactly
  N^{-1} sum_{K in Z} What((K-B)/N)
     sum_{u,v<=N, u|K, v|A-K, (u,v)=1}
       mu(u)mu(v) H(N/u,N/v;uv).                          (2)
All positive divisors of zero up to N are allowed. H is between 0 and
4 log^2 2 by counting s,t. On |K-B|>R N, R>=2, K=0,A are absent.
At dyadic distance ZN<|K-B|<=2ZN the two divisor counts have product
sum O(ZN (1+log(ZN))^3): Cauchy and
  sum_{n<=L} tau(n)^2 <= sum_{n<=L} tau_4(n) <= L(1+log L)^3,
using (a+1)^2 <= binom(a+3,3) at each prime, then three harmonic sums.
Negative integers cost at most a factor two. By j integrations by parts
(j>=2), (2) restricted to this outer tail, summed over i,d,d' at a
single M and averaged over Y, is absolutely
  O_{W,j}( N h^2 R^{1-j} (1+log(RN))^3 ).
For example R=(h(1+log N)^2)^epsilon and j>=1+1/epsilon suffice for
O_{W,epsilon}(N h log N). This is a genuine weighted tail estimate,
not a bound on the remaining small signed modes. On s=t=1, 0<K<A
is impossible since m,n>=1 would imply A>=q+r>N. On the test shell
the exterior K and both endpoints are still present.

## 3. Exact complete projection and the local-density main term
After the whole-box comparison in section 1 the sum in j now spans
Z/(uv). Its character sums to uv precisely for B=A u ubar mod uv,
i.e. u|B and v|C by CRT, and otherwise vanishes. Hence the weighted
complete projection is exactly the real number
  S(B,C)=sum_{u|B,v|C,(u,v)=1} mu(u)mu(v) H(N/u,N/v;uv).    (3)
In this formula and only after completing, the s=t=1 part is identically
zero. This is a finite orthogonality identity, not a support claim for W.

Let I=integral_{1/2}^theta log(1/x) dx/x, and
  rho(w)=zeta(2)^(-1) prod_{p|w} p/(p+1).
For Y>=1, squarefree integers coprime to w counted up to Y have count
  rho(w) Y + O(tau(w) sqrt(Y)).
Indeed expand the squarefree indicator as sum_{d^2|n} mu(d), omit
(d,w)>1, count coprime multiples by inclusion-exclusion on w with
error <=tau(w) for each d, and extend the d^{-2} sum with tail
O(1/sqrt(Y)). This also gives by partial summation, uniformly in theta,
  sum_{Y/2<n<=theta Y,(n,w)=1} mu(n)^2 log(Y/n)/n
     = I rho(w)+O(tau(w)/sqrt(Y)).
For Y between 1 and 2 a bounded error suffices. Expand (s,t)=1 by
sum_{a|s,t} mu(a); for squarefree a coprime to w the separated factors
are 1/a times the last weighted sums at Y=y/a,z/a with modulus aw.
For a<=min(y,z), each weighted sum and its proposed main term are
absolutely bounded independently of aw. Subtract products one factor
at a time: the errors sum to
  O(tau(w)(y^{-1/2}+z^{-1/2}) sum_{a>=1} tau(a)/a^{3/2}).
Extending the main term costs O(1/min(y,z)), absorbed. The a-sum
therefore gives
  H(y,z;w)=C_theta prod_{p|w} p/(p+2)
                + O(tau(w)(y^{-1/2}+z^{-1/2})),             (4)
  C_theta=I^2 zeta(2)^{-2} prod_p (1-1/(p+1)^2).
Indeed rho(w)^2 prod_{p not dividing w}(1-1/(p+1)^2)
produces the factors p/(p+2). This approximation is not small when
u or v is of order N.

Insert just the main term of (4) into (3). The signed divisor sums
factor exactly, giving C_theta F(B,C) with
  F=prod_{p dividing exactly one of B,C} 2/(p+2)
    prod_{p dividing both B,C} (2-p)/(p+2).
A common prime cannot be chosen on both sides. In particular a shared
factor 2 gives exact cancellation. There is a uniform absolute bound
  sum_{B,C<=N; B,C>=1}|F(B,C)| <= N prod_p(1+6/((p+2)(sqrt(p)-1))).
To see this write B=g a,C=g b,(a,b)=1. Ignore factors at p|g at cost
at most one. For fixed a,b let G=N/max(a,b); the sum over g<=G is
bounded by
  sum_{g<=G} prod_{p|ab} [2/(p+2)+(1-2/(p+2))1_{p|g}]
       <= G prod_{p|ab} 3/(p+2)
by expanding nonnegative terms and counting multiples. Now use
1/max(a,b)<=1/sqrt(ab) and sum over coprime a,b; the stated Euler
product converges by comparison with sum n^{-3/2}. For fixed B,C,M
at most 2h choices of d determine d'=M-B-C-d and i=B+d; clipping
can only lower this count. Thus this main term costs O(Nh) for every
M,h, including the endpoint average and arbitrary Haar signs. This
is O(N log N) after the three shifts and dyadic 1/h normalizations.

The exact unresolved piece of this top square is (3) with H replaced
by H-C_theta prod_{p|uv}p/(p+2), with the same signs, shifts and
endpoint average. The bound in (4) alone does not give the required
cancellation when u or v is large. No proof for the rest of the
denominator range is asserted here.

## 4. Both mixed terms are small under RH (paper proof, not Lean)
This removes **more** than just the Euler main term. Keep a sum over
the common divisor a all the way through. For Y>0 put
  L(Y;w)=sum_{Y/2<n<=theta Y,(n,w)=1} mu(n)^2 log(Y/n)/n,
  D(w)=I rho(w),   E(Y;w)=L(Y;w)-D(w).
L is zero below Y=1. In particular E is bounded even there. Exactly
  H(y,z;w)=sum_{a>=1,(a,w)=1} mu(a)/a^2 L(y/a;aw)L(z/a;aw).
Use LL = DL + LD - DD + EE with the corresponding arguments.
All four expansions converge absolutely; DD is exactly the main term
of section 3, including the infinite a tail.
We show that either DL or LD inserted in (3), then clipped and summed
with the actual Haar signs, costs O(Nh) under RH.

For DL undo the a expansion on the t side. The density multiplying
mu(t)^2 log(z/t)/t for (t,w)=1 is
  sum_{a|t} mu(a) D(aw)/a
    = I rho(w) prod_{p|t}(1-1/(p+1)) = I rho(wt).
Now sum over u|B coprime to r=tv, keeping (v,t)=1. The DL expression
at B,C becomes exactly
  I sum_{v|C} mu(v)
    sum_{N/2<tv<=U,(t,v)=1} mu(t)^2 log(N/(tv))/t rho(tv) G(B,tv),
  G(B,r)=prod_{p|B,p not dividing r} 1/(p+1).              (5)
LD is obtained by the symmetry B<->C, i<->M-i, d<->d'. The common
endpoint Y makes this symmetry exact.


Set 0<eta<1/8 and R(k)=prod_{p|k}(1-p^{-eta})^{-1}. We use
  sum_{b<=Z} G(b,k) <<_eta Z^eta R(k),                     (6)
  sum_{k<=Z} R(k)^2 <<_eta Z.                             (7)
For (6) insert (Z/b)^eta and multiply Euler factors, bounded at
p not dividing k by 1+1/((p+1)(p^eta-1)); their product converges.
For (7) expand R(k)^2 on squarefree divisors with nonnegative local
coefficient (1-p^{-eta})^{-2}-1=O_eta(p^{-eta}) and count multiples.
Finally, RH implies the classical Mertens bound
sum_{n<=x} mu(n) <<_eta x^{1/2+eta} (Littlewood's criterion). Thus
  sum_{n<=x,(n,k)=1} mu(n) prod_{p|n} p/(p+1)
    <<_eta x^{1/2+eta} R(k).                              (8)
Indeed the coefficients are mu convolved with a function whose local
values at all positive prime powers are 1 for p|k and 1/(p+1)
otherwise. Its absolutely convergent majorant at 1/2+eta is O_eta(R(k)).
The classical RH criterion in this paragraph is an external
mathematical input for this paper argument, not a Lean declaration.

Fix the endpoint Y, one Haar offset d, and put i=B+d. Then d' varies,
C=M-B-d-d'. Expand exactly
  G(B,tv)=sum_{a|rad(B),a|v,(a,t)=1}
                 [prod_{p|a} p/(p+1)] G(B,ta).            (9)
This follows locally from 1/(p+1)+(p/(p+1))1_{p|v} for p not dividing t.
Put v=a n, B=a b; nonzero terms have (a,t)=1, (n,at)=1 and a squarefree.
Group a in [D,2D), n in [L,2L) for dyadic D,L>=1 and T=N/(DL)>=1.
Necessarily T/8<t<=T, b<=TL, and G(B,ta)=G(b,ta).
The factors in (9) apart from G are at most 1. The restriction on a
dividing rad(B) is just squarefreeness for B=a b.

First estimate at fixed d. For each fixed a,n,t,b the signed d' sum of
1_{a n | M-B-d-d'} has absolute value at most 1 by comparing the two
consecutive intervals of length h modulo an. There is no other d'
dependence, and clipping i=B+d guarantees positivity of C through
the entire range. The absolute contribution of this block is at most
  O_eta( L (TL)^eta sum_{a<2D,T/8<t<=T} R(at)/t )
       <<_eta D L (TL)^eta                               (10)
by (6), (7), R(at)<=R(a)R(t).

Second estimate, still at fixed d. Instead set C=j a n with 1<=j<=T.
For fixed a,b,t,j the value d'=M-B-d-j a n is uniquely determined.
Each sign of its Haar weight restricts n to an interval, intersected
with the dyadic n interval and N/2<t*a*n<=U.
On this intersection log(N/(t*a*n)) is monotone with bounded variation
and lies in [0,log 2]. Also rho(t*a*n)=rho(ta) prod_{p|n} p/(p+1)
because (n,at)=1. After separating the displayed multiplicative and logarithmic
weights, the only remaining n-dependent coefficient is mu(n). Partial summation with (8), then (6), (7), bounds the block by
  O_eta( T L^{1/2+eta} (TL)^eta sum_{a<2D,T/8<t<=T} R(at)^2/t )
       <<_eta D T L^{1/2+eta}(TL)^eta.                    (11)
Taking the geometric mean of (10) and (11), and using DLT=N, gives
  O_eta( N T^{-1/2+eta} L^{-1/4+3eta/2} ).
Both exponents are negative. For each dyadic L, summing over dyadic
D<=N/L gives a bounded geometric sum in T>=1, then likewise over L.
There are 2h choices of d, and averaging the bound over Y costs
nothing. Hence either mixed term is O(Nh) as claimed.

In conclusion the only part of the completed coprime top square
still required at the target order is the double discrepancy
  sum_{u|B,v|C,(u,v)=1} mu(u)mu(v)
    sum_{a>=1,(a,uv)=1} mu(a)/a^2 E(N/(ua);auv) E(N/(va);auv),
with the actual three shifts, Haar signs and endpoint average.
This double discrepancy is not removed by (8), because two moving
signed divisor factors remain. In particular no assertion about a
general pointwise shifted Moebius correlation follows.

## 5. A uniform absolute cut in the true double discrepancy (paper proof)
Fix 0<alpha<1/2. In the EE expression of section 4, expand
  1_{(u,v)=1} = sum_{k|u,k|v} mu(k).
This is done on the already isolated EE term. For noncoprime u,v
use the same expression E(N/(ua);auv) E(N/(va);auv) as its extension.
The extended values cancel exactly when all k are included, not on
the cut separately. Write H0=h/(1+log N).
**All terms with**
  k (N^2/(uv))^alpha >= H0                                 (12)
**cost O_alpha(N h (1+log N)) absolutely** at a single M,h with
the true indicator and Haar signs, uniformly in all common endpoints.
Consequently the sum over these terms costs O_alpha(N(1+log N)^2)
after division by h and dyadic summation. In particular this accounts
for the entire EE contribution for h<=1+log N. The proof does not
assume cancellation in mu or in interval sums.

Here are details including the squarefree remainders. Write
  R0(w)=prod_{p|w}(1+p^{-1/2}).
The count of squarefree n<=Z coprime to w differs from rho(w) Z by
O(sqrt(Z) R0(w)) for every Z>0. Expand mu(n)^2 by d^2|n first,
keeping (d,w)=1. Then expand the coprime condition on n/d^2 using
b|w with coefficient mu(b). For fixed b the inner summation over d
has error at most
  sum_{d>=1} min(1, Z/(b d^2)) << sqrt(Z/b)
when replacing the floor by its argument, including d beyond the
cutoff. Summing over squarefree b|w proves the claim. The main series
is the same rho(w) as before. Partial summation on the interval
(Y/2, theta Y] and the independent boundedness of L and D show
  |E(Y;w)| << R0(w) min(1,Y^{-1/2})    for all Y>0.
Choose alpha<beta<1/2, then choose 1<gamma<beta/alpha and set
delta=beta-alpha gamma>0. Because R0 is submultiplicative and
  sum_{a>=1} R0(a)^2/a^{2-2beta} < infinity
by the Euler product, the sum of absolute values over a, at fixed
u,v, is at most
  O_beta( R0(uv)^2 (uv/N^2)^beta ).
On (12) extract the factor min(1,(k/H0)^gamma), leaving
(uv/N^2)^delta. Put B=k B0,C=k C0,u=k u0,v=k v0. Then u0|B0,v0|C0
and (u/N)^delta <= (u0/B0)^delta. Hence the absolute contribution
of the selected divisor terms at a fixed k,B0,C0 is at most
  O_beta( R0(k)^2 min(1,(k/H0)^gamma) F0(B0)F0(C0) ),
  F0(n)=R0(n)^2 prod_{p|n}(1-p^{-delta})^{-1}.
Here the product bounds the entire sum of negative delta powers of
divisors, including prime powers. We have both
  sum_{n<=Z} F0(n)^2 <<_delta Z   and   sum_{k<=Z} R0(k)^2 << Z
by the same nonnegative expansion as (7).

For each B0 the possible C0 lie in a single interval determined by
M-4h < k(B0+C0) <= M, of cardinality <=1+4h/k; the same holds
with the roles reversed. Each pair has multiplicity at most 2h since
choosing d fixes d' and i. Using 2 F0(B0)F0(C0)<=F0(B0)^2+F0(C0)^2
gives a total bound
  O_alpha( N h sum_{k<=N} R0(k)^2 min(1,(k/H0)^gamma)
                                      (1/k+h/k^2) ).
The 1/k part costs O(1+log N). If H0>=1, split at H0: above it the
second part costs O(h/H0); below it use gamma>1 and dyadic summation
to obtain O(h/H0) as well. For H0<1 the second part is O(h), again
sufficient. This proves (12).

The same proof can instead cut by the **actual physical gcd**
g=gcd(B,C) without expanding 1_{(u,v)=1}: partition pairs by g,
bound the divisor sum over u|B by the negative-power divisor product
at B (not B0), and use its submultiplicativity at g B0. The extra
factor at g still has bounded mean by (7). More explicitly, the
resulting bound at g is the above bound with R0(k)^2 replaced by
F0(g)^2, k replaced by g. This gives the identical threshold for g.
The two versions should not be added as if disjoint.

### A useful non-overlapping formulation
One can take the physical gcd cut first, **then** expand coprimality
inside the remaining terms only. The exact residual at fixed B,C is
  sum_{u|B,v|C, g (N^2/(uv))^alpha < H0}
      mu(u) mu(v) [sum_{k|u,k|v} mu(k)]
      sum_{a>=1,(a,uv)=1} mu(a)/a^2 E(N/(ua);auv) E(N/(va);auv).
Here k|g. The surviving region forces g<H0 and
uv > N^2 (g/H0)^{1/alpha}. This removes a definite logarithmic
range even before a signed dispersion estimate. It does not prove
the new residual small: for g=1, h large and both u and v of order N,
the two factors E need not decay at all. For example take a=1,u=B,v=C
with 0.53N<=B<=0.55N, 0.43N<=C<=0.47N and theta>=0.95.
The defining sum for B has only s=1, giving log(N/B); the sum for C
has only t=2, giving log(N/(2C))/2 when BC is odd (and 0 otherwise).
This is compatible with B+C very close to N. The subtractions
I rho(BC) can be of constant size as well. The remaining moving
reflection mu(B)mu(M-d-d'-B) therefore cannot simply be estimated by
the one-variable RH partial-sum input. This example illustrates the
discrepancy weights, not a claim that isolating one term disproves
cancellation in the full weighted sum.

## 6. Why merging all small cofactors does not make the last weight vanish
Here is an obstruction to a purely absolute completion of this method.
It does not rule out a future signed estimate. Take N sufficiently large,
theta>=0.99 (as holds asymptotically for Dtop^4<=N^3), h=o(N),
h/(1+log N) tending to infinity and X+lJ=o(N). For example a growing
dyadic scale near sqrt(N) fits these relations when available. For
each of the three M take A=M-d-d'. Then A>=0.999N eventually.
Consider the interval
  0.510N<=B<=0.513N,   C=A-B,    so 0.486N<=C<=0.490N.
All these indices survive clipping at every allowed Y. Require BC
squarefree and
  Z(BC)=sum_{p|BC} p^{-1/4} <= epsilon0,
where epsilon0>0 is a sufficiently small absolute constant. This
implies (B,C)=1 and BC odd. We show that not just a fixed small
cofactor term but the **whole** EE coefficient at this pair has sign
opposite to mu(B)mu(C) and magnitude bounded below.

For b=B/u=1 and c=C/v=1 (i.e. u=B and v=C), put w=BC,
x=log(N/B) and y=log(N/(2C))/2. The short s,t sums consist of
s=1, t=2 only. Summing over **every** a, the coefficient multiplying
mu(B)mu(C) is exactly
  x y - I rho(w) x - I rho(2w) y + C_theta prod_{p|w} p/(p+2).
This follows by LL-DL-LD+DD and the exact density formula at fixed t
in section 4, also with the roles reversed. Here 0.65<x<0.68,
0<y<0.015, 0.23<I<0.241, C_theta<=0.241^2/zeta(2)^2<0.022,
and rho(w)>=zeta(2)^{-1} exp(-Z(w))>0.55 if epsilon0<=0.05.
The displayed coefficient is therefore less than -0.04.

For every other b|B,c|C, the absolute a-sum from section 5 with
beta=1/4 is bounded by an absolute constant times
R0(BC)^2 (b c)^{-1/4}. Summing over these b,c costs at most
  const * exp(2 epsilon0) [exp(epsilon0)-1],
because BC is squarefree. Choose epsilon0 small enough to make this
less than 0.01. In particular the signed EE sum at B,C, even with
all b,c included, equals -mu(B)mu(C) times a real number >=0.03.
The same lower bound holds for the residual of section 5 since
b=c=1 is retained for large N and the rest was bounded absolutely.
This is a direct check after combining both squarefree errors;
there is no assumption about the distribution of Moebius signs.

For completeness these pairs have positive density among the actual
triples, with a possibly very small fixed constant. Restrict to
0<=d,d'<h and even A, giving asymptotically h^2/2 choices. For any
fixed large cutoff P the average over these choices of
  sum_{p>P,p|A} 1/p
is O(1/P+(1+log N)/h): at fixed d, before imposing parity at most
h/p+1 values of d' meet p|A. For P large and then N large, at least
half the even-A choices therefore have this sum <=1/100.
For each such A choose B in the interval above avoiding B=0 or B=A
mod p for p<=P. By CRT this is a nonempty union of residue classes
modulo the fixed product W0 of primes <=P; at p=2 it works because
A is even. In any one such class the number of B is asymptotic to
0.003N/W0. At any p>P the proportion satisfying p|B or p|C is at
most 2/p+O_{W0}(1/N). Hence the mean of Z(BC) is at most
  2 sum_{n>P} n^{-5/4}+O_{W0}(N^{-1/4}),
less than epsilon0/4 if P and then N are large enough. The proportion
with a square divisor p^2 of B or C is O(1/P)+O_{W0}(N^{-1/2}).
The proportion with a common p>P dividing B and C is at most
  sum_{p>P,p|A} 1/p + O_{W0}((1+log N)/N).
The union bound and Markov's inequality leave a fixed positive
proportion, uniformly over the selected A. This proves the count.

Thus summing the absolute value of the exact residual at each
(d,d',i) costs at least a constant times N h^2 in this regime, larger
than N h log N. This obstruction is specifically to termwise absolute
values **after** combining all divisor and density pieces at each
physical pair. It does not apply to a signed sum over i, Haar offsets
or the three shifts, and it proves no lower bound on the frozen sum.

## 7. Stronger obstruction: first combine all shifts, scales and endpoints
This strengthens section 6. It concerns the residual in the **coprime
top square alone**, not the other denominator regions. Use its physical
gcd cut from section 5 with the same fixed alpha at each scale. Let
H=2^{L-1} be the largest scale, H/(1+log N) tending to infinity,
H=o(N), X+lJ=o(N). At each scale h the same top square is taken;
P,Q,T are automatic there, and the comparison already paid in section 1
restores all unit determinants. Neither the complete EE coefficient
nor its b=c=1 part depends on the shift or scale at fixed B,C, except
that the section 5 cut may remove some terms.

Put s=N-B-C and restrict to H/4<=s<=H/2. For B in the interior
interval of section 6, all allowed offsets survive every clipping.
Let f_h be the discrete convolution of the sequence +1 on [0,h),
-1 on [h,2h), zero elsewhere, with itself. At a fixed B,C the
normalized coefficient contributed by the three shifts at scale h is
  K_h(s)=[11 f_h(s)+8 f_h(s-h)+2 f_h(s-2h)]/(12h).
Indeed each allowed offset pair determines i=B+d. Exactly, for
3<=s<H one has
  sum_{h dyadic,1<=h<=H} K_h(s) = 1 - 11(s+1)/(12H).        (13)
To prove this, the generating polynomial for 12K_h is
  P(z^h)/(h(1-z)^2),
  P(x)=(1-x)^4(11+8x+2x^2)=11-36x+36x^2-4x^3-9x^4+2x^6.
In sum_h P(z^h)/h, below degree H, the constant is 22-11/H.
The powers of 2 at 1,2 have coefficients -36,18, all higher ones
cancel by -36+2*36-4*9=0. The coefficient at 3 is -4; higher
3 times powers of 2 cancel by -4+2*2=0. Dividing by (1-z)^2
gives (13). Thus the sum in (13) is >= 1/2 in our interval for
sufficiently large H. A nonzero contribution requires s<=6h-2,
so h>H/24 except possibly at the lower endpoint where the same
strict inequality follows from the -2. There are at most five
dyadic scales and |K_h(s)|<=21*2/12, so sum_h |K_h(s)|<=18.

For the good B,C of section 6, the b=c=1 term of the EE residual
is retained at all contributing scales: g=1, N^2/(BC) is bounded,
h/(1+log N) tends uniformly to infinity. Its coefficient, after
removing mu(B)mu(C), is <-0.04. Shrink epsilon0 in section 6 so
that all other b,c together have absolute coefficient <0.0001
at each scale. Equation (13) then gives magnitude at least
0.04/2-18*0.0001>0.018 at each good B,C even **after merging the
entire triangle kernel**, including scale-dependent cuts.
There are >>NH such ordered pairs: use even A=N-s in the designated
interval; it has order H choices, and the mean reciprocal-prime tail
over them is O(1/P+(1+log N)/H) by the same count as in section 6.
The fixed-residue-class argument for B is unchanged.

Consequently for this residual the sum over B,C of the absolute
values of those already fully merged coefficients is >>NH. For
H growing faster than (1+log N)^2 this is too large for the frozen
target. Cancellation between distinct physical pairs or a different
joint decomposition across denominator regions is genuinely needed
for this method. This is not a lower bound for any signed sum.
