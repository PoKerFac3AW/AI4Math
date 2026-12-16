# A signed BV strip also covering the first cell, including D>X

Paper continuation of FixedRationalClusters and SignedLcmCells.
L=ceil(log(2X)); use the exact narrow-band kernels of (R), not an
asymptotic replacement. Write q=gu<q'=gv, (u,v)=1, D=guv. In this
note all a, including 1<=a<u, are included. For any fixed A>=0
and N>0 there is a B=B(A,N) such that the part of the signed
off-diagonal sum satisfying

     D<=X L^A,   V>=exp(sqrt L),   U<=sqrt(V)/L^B               (1)

has modulus O_{A,N}(X L^(-N)); here U,V denote the lower ends of
the dyadic bins of u,v. One can restrict to the first cell alone,
or to D>X within (1). The theorem uses ordinary RH and the classical
Bombieri--Vinogradov theorem for Mobius, not GRH. It does not
control comparable U,V or polynomially larger D. In particular
it is not a proof of (R).

## 1. Input and a uniform-interval version

For every H there is b=b(H) such that
 sum_{m<=sqrt(Y)/(log Y)^b} max_{(c,m)=1}
    |sum_{n<=Y, n=c mod m} mu(n)| <<_H Y/(log Y)^H.             (2)
For the discrepancy form see Granville--Shao, Theorem 1.1(b)
https://doi.org/10.1017/fms.2018.14, applied to mu (Euler logarithmic
derivative coefficients -Lambda, prime restriction minus the primes,
and the classical Siegel--Walfisz theorem for Mobius). For the omitted
principal average one can use RH: M(t)<<t^(3/4), remove the primes
dividing m by convolution with 1_{p|n=>p|m}, and sum 1/phi(m).
This costs O(Y^(3/4) exp(O(log(Y)^(1/4))) log Y), as in SignedLcmCells.
Here and below the ambient log is L, while log V>=sqrt L.

We need a maximum over subintervals of [Y,2Y] in (2). For any
target saving (log Y)^(-H), take a mesh at spacing Y/(log Y)^(H+3),
use (2) with exponent 2H+6 on its endpoints, and enlarge b as
necessary. For each endpoint remainder the count is bounded by
Y/(m(log Y)^(H+3))+1, whose sum over m is sufficient. Thus for
each P>0, r0<=L^P, Y=V/r0, the same estimate on any such subinterval
costs O_{P,H}(Y/L^H) for m<=sqrt(Y)/L^{b'(P,H)}.

## 2. Exact determinant parametrization

Work in one dyadic G,U,V box. Write k=av-a'u. The strip in (R)
forces 0<|k|<=C L^(A+1), and both fractions are inside (0,1/2)
without wrapping, for all sufficiently large X. For each fixed
g,u,a,k and middle index r in (R), keep v as the summation variable.
Only O(L) indices r occur for this choice of g,u,a,k, with
r asymp X a/(gu). In particular there is no singular loss from a
small a beyond the harmonic 1/a retained below. We require
 (a,gu)=1, (k,u)=1, (v,uk)=1, a'=(av-k)/u, (a',g)=1.
Indeed the determinant and (u,v)=1 imply (a',v)=1 iff (k,v)=1.
If g is not squarefree the term vanishes. Otherwise expand exactly
 b_{gv}=mu(g)mu(v)/(gv) 1_{(v,g)=1}
      sum_{l<=3X/(gv),(l,g)=1} mu(l)/l 1_{(v,l)=1} log(3X/(gvl)).
The condition (a',g)=1 is inclusion-exclusion over d|g:
for each d require av=k mod u d. It is a single reduced class
v=k/a mod u d; if (k,d)>1 discard this inclusion term since
(v,g)=1. All remaining coprimality conditions on v are captured
by (v,gl|k|)=1. All remaining size conditions are intervals (or a
bounded number of intervals), since z'=a/(gu)-k/(guv) is monotone
in v and r/M lies away from wrapping. This includes the constraints
on D, q', l and the band itself.

Let E(u,d,P) denote the maximum, over reduced classes mod ud and
intervals I in [V,2V], of |sum_{v in I, in class, (v,P)=1} mu(v)|.
The smooth factor
  Kbar(r/M-z') log(3X/(gvl))/v
has supremum plus total variation O(X L^2/V): use |K|<<X,
|K'|<<X^2 and the fact that z' traverses at most O(L/X) within
the retained strip. The other kernel is O(X), and
 |b_{gu}|/r << L/(X a)
by eta(gu)<<L. By partial summation, summing a with weight 1/a
up to 3X, then the O(L) possible r, the box cost for fixed k is
bounded by
 C X L^5 sum_{g~G} 1/g sum_{l<=3X} 1/l
      sum_{d|g} V^(-1) sum_{u~U} E(u,d,gl|k|).                 (3)
All maxima here are after the v sum. There is no estimate in an
individual large progression.

## 3. Large d and average removal of extra primes

We prove that the sum following X L^5 in (3) saves any prescribed
power L^(-H) if B is large enough. Put Z=L^P with P=4H+40.
For d>Z the trivial E<=V/(ud)+1 gives the bound
 O(L sum_{g~G} 1/g sum_{d|g,d>Z} (1/d+U/V))
   << L/Z + L^2 U/V,
since sum_{g~G,d|g}1/g << 1/d. The second term is negligible.

For d<=Z use
 mu(v)1_{(v,P0)=1}=sum_{s|v, p|s=>p|P0} mu(v/s),
 with P0=gl|k|.
Only (s,ud)=1 can occur. For each s<=Z apply section 1 to mu(v/s)
on the induced reduced progression modulo ud. For fixed d, u->ud
is injective, and 2UZ<=sqrt(V/Z)/L^{b'} for sufficiently large B.
The cost summed over u is then << (V/s)L^(-H-10).
Summing 1/s up to Z, 1/l up to 3X, and the mean divisor count
of g loses at most O_P(L^3).

For larger s use the trivial count V/(sud)+1 for each progression.
Put R(P0)=prod_{p|P0}(1-p^(-1/4))^(-1). The total for s>Z after
summing u and dividing by V is at most
 C R(P0) (Z^(-3/4)/d + U V^(-3/4)).
Indeed the sum of s^(-1/4) over these smooth numbers is at most
R(P0), and s<=2V. It is important not to take a worst-case bound
on R(gl|k|) before averaging. We have R(gl|k|)<=R(g)R(l)R(|k|);
the last is O_A(L) since |k|<=C L^(A+1) and its log-product
is O_A((log L)^(3/4)). Also R has bounded mean: its local excess
is O(p^(-1/4)), so the positive divisor expansion gives a convergent
Euler product at the mean. Thus sum_{l<=3X} R(l)/l << L and
 sum_{g~G} R(g)/g sum_{d|g} 1 << L,
by majorizing R(de) by R(d)R(e) and summing the outer divisor d.
Consequently the large-s cost is <<_A L^3 (Z^(-3/4)+U V^(-3/4)),
which suffices.

Take H>N+A+12 in (3), sum over O(L^3) boxes and O_A(L^(A+1))
nonzero k, and include the conjugate orientation. This proves (1).

The important distinction is that this argument treats the asymmetric
strip V much larger than U^2, retaining the true phases even for i=0.
It gives no power saving for D>X^(1+epsilon) and does not assert
that every pair of unequal denominators belongs to this strip.
