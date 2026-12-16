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
