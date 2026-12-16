# All noncoprime cofactor discrepancies, including fixed small gcd

Paper argument, not Lean. Use T_mn,I_mn,S_mn,B,w,V of LongPairLocal.md.
Require the smooth F of Shifted28.md (not just BV), L=log N.
The earlier SignedGcd.md bounds T and IS separately in a large-gcd
region. Here it is their DIFFERENCE that is small for every gcd>1
in aggregate; we do not claim separate smallness in the new region.

## Statement

Fix 0<eps<1/6, N sufficiently large, N^eps<=H<=N^(1/6).
Take any real cut satisfying
  N^(3/10) <= P <= sqrt(N)/H^(7/13).
This includes P6 and P28 of FullBand6.md in their stated ranges.
For any complex function f with f(1)=0, |f(g)|<=1, put
  D_f = sum_{|h|<=B} w(h) sum_{m,n>=2} f(gcd(m,n))
                      ( T_mn(N+h;P) - I_mn(N+h;P) S_mn(N+h) ).
For any fixed A>0 we have
  D_f <<_{eps,A} N/(log N)^A.                                        (1)
Under ordinary RH alone, with eta=eps/100,
  D_f <<_eps N^(1-eta/2).                                             (2)
No uniformity in extra cuts on m,n or prime boxes is claimed here.
The identity below uses the WHOLE prime tail on each side. In particular
the old smooth-band O(N log N) discrepancy in LongPairLocal.md (10)
is equivalent, up to a negligible error, to its gcd(m,n)=1 part.
It is not proved for that part.

## 1. Exact filter and uniform tail

Set b(s)=sum_{g|s} mu(s/g) f(g). Then b(1)=0, |b(s)|<=tau(s),
f(gcd(m,n))=sum_{s|m,s|n} b(s). At r=N+h each nonzero contribution
requires s|r. For that s put t=r/s, X=N/s, m=sa, n=sb. For s>=2
the ranges become exactly a,b>=1. Define
  A_P(u)=sum_{p>P prime,p|u} log p.
Then the aggregated true and model sums at fixed s|r are exactly
  T_s(t)=sum_{u+v=t; u,v>=1} F(u/X)F(v/X) A_P(u) A_P(v),
  M_s(t)=sum_{a,b>=1} S_ab(t)/(ab)
              integral_{x>aP,t-x>bP} F(x/X)F((t-x)/X) dx.              (3)
For the second formula use S_{sa,sb}(st)=s S_ab(t) and rescale the
integration variable by s; the two s factors cancel the denominator
s^2. The absolute-value sums before aggregation are bounded by
X N^o(1), by A_P(u)<=log u and (B) in SignedGcd.md. Thus with
  S0=H N^eta
all s>S0 contribute in absolute value at most
  sum_{|h|<=B}|w(h)| sum_{s|r,s>S0} tau(s) (N/s) N^o(1)
    <= N^(1-eta+o(1)).                                                (4)
This uses sum |w|<<H and r~N. It bounds the full Mobius tail, not
an unweighted tail of exact gcd. Henceforth 2<=s<=S0 and s|r.

## 2. Smooth CRT evaluation of the actual prime pairs

Let Q=max(P,N^(3/8)), Y=N^(1/4), and G_t(x)=F(x/X)F((t-x)/X).
One has X>=N^(5/6-eta), Q<P^2, and
  Q^2/X <= max(N^eta H^(-1/13), N^(-1/12+eta)) <= N^(-eps/20).
By unique factorization,
  A_P(u)=log u - sum_{p^i<=Q,p<=P,i>=1} log p 1_{p^i|u}
                  - sum_{p^i>Q,i>=2} log p 1_{p^i|u}
        =A_0(u)-R(u).
Indeed no prime >P has square <=Q. Both A_P and A_0 are between zero
and log u. Counting multiples and using
  sum_{p^i>Q,i>=2} (log p)/p^i << log(2Q)/sqrt(Q)
gives a total error O(X L^2/sqrt(Q)) in replacing both factors by A_0.
The displayed tail follows by summing over p>sqrt(Q) from i=2 and
over p<=sqrt(Q) from the first power >Q, bounding that geometric
tail by 2/Q per prime.

Write c_k for the Ramanujan sum and
  C=sum_{p<=P,p^i<=Q,i>=1} (log p)/p^i,
  B_{p^j}=log p sum_{i>=j,p^i<=Q} p^(-i)    (p<=P, p^j<=Q);
set all other B_k for k>=2 to zero. Since sum_{k|q} c_k(u)=q 1_{q|u},
  A_0(u)=log u-C - sum_{k>=2} B_k c_k(u).
In the resulting expansion of the convolution, each pair of reduced
fractions has difference either zero or at distance >=1/Q^2 from
the nearest integer. Extend all weights by zero off their support.
Poisson summation gives an arbitrary O_A(N^(-A)) total for nonzero
differences and nonzero aliases: for any fixed derivative order l>=2,
the L1 norm of the l-th derivative of G_t(x), with either or both
factors log x-C and log(t-x)-C included, is <<_l X^(1-l)L^O_l(1).
This follows by support away from zero at X/L^2 and the smooth cutoff
bounds (sup norms of derivatives follow by one more L1 derivative).
Integration by parts thus gives <<_l X L^O_l(1)(Q^2/X)^l per pair
after summing aliases. There are only polynomially many frequencies
and coefficients of polynomial size; choose l large depending on eps,A.
The matching fractions have identical reduced denominator and numerator
and leave c_k(t), not phi(k) or its absolute value. Hence
  T_s(t)=integral G_t(x)(log x-C)(log(t-x)-C) dx
           + integral G_t(x) dx sum_{k>=2} B_k^2 c_k(t)
           + O(X N^(-3/16+o(1))).                                    (5)

For k<=Y prime power, its prime is <=P, and
  B_k=Lambda(k)/phi(k)+O(L/Q)
by the geometric tail; for all k>=2, 0<=B_k<=Lambda(k)/phi(k).
The sum over k>Y in (5) is O(N^o(1)/Y) before integration by (7) of
LongPairLocal.md. For k<=Y the error in the squared coefficients after
multiplication by |c_k(t)| sums to O(N^o(1)/Q), since
sum_{k<=Y} |c_k(t)|/phi(k) <= N^o(1) by the divisor formula. Therefore
the sum in (5) can be replaced by
  U(t)=sum_{k>=2} c_k(t) Lambda(k)^2 /phi(k)^2
with the same overall error as in (5).

## 3. The arithmetic model at the same scale

Inside (3), sum the a,b variables using
  D_k(x)=sum_{1<=a<x/P} c_k(a)/(a phi(k)).
Here the strict cutoff is M=ceil(x/P)-1, and on support
M>=X/(2P L^2)>=N^(1/3-eta-o(1)). Then D_1(x)=log(x/P)+gamma+O(1/M).
For k>=2 the exact identity is
  phi(k)D_k(x)=sum_{l|k} mu(k/l) H_{floor(M/l)}.
There is NO -mu(k) because a=1 occurs. Thus for k<=Y and k>=2
  phi(k)D_k(x)=-Lambda(k)+O(k tau(k)/M).
For all k, |phi(k)D_k(x)|<<L tau(k). As in LongPairLocal.md (7), the
k>Y cost is O(X N^o(1)/Y). For k<=Y use the divisor formula bound
sum_{k<=Y} k |c_k(t)| tau(k)/phi(k)^2 <=N^o(1); hence product errors
cost O(X N^o(1)/min M). We obtain, writing C0=log P-gamma,
  M_s(t)=integral G_t(x)(log x-C0)(log(t-x)-C0) dx
         + integral G_t(x) dx U(t) + O(X N^(-1/4+o(1))).               (6)
This proves cancellation of the common nonconstant local series to
the stated precision. The constant terms are NOT exactly equal.
Errors from (5),(6) sum over s,h after |b(s)| at cost at most
  N H N^(-3/16+o(1)) <= N^(1-1/48+o(1)),                              (7)
using s|r separately for each h.

## 4. The constant mismatch and the zero mean

Let E_s(t) denote the difference of the first integrals in (5) and (6).
On the support, sup and variation of F(x/X)(log x-C) or its C0 version
are O(L^2) by elementary harmonic bounds. Translation in L1 gives
  E_s((N+h)/s)=E_s(X)+O(L^4 |h|/s).
The total translation error is O(H^2 N^o(1)), again using s|r.
For s<=2H the coefficient of E_s(X) vanishes up to a negligible error:
  sum_{t integer} w(st-N)=4H/s sum_{j integer}V(4Hj/s)e(-Nj/s)=0
by compact support in (1,2); |h|>B costs arbitrary inverse powers.

For 2H<s<=S0 use |E_s(X)| << X L^2 |C-C0|. The usual PNT with
arbitrarily many log savings gives C-C0 <<_A L^(-A) for every A;
ordinary RH gives C-C0 << N^(-3/20+o(1)). In detail, C differs from
sum_{n<=P} Lambda(n)/n only by prime powers >P of total O(L/sqrt(P)).
If psi(x)=x+E(x), partial summation gives
  sum_{n<=P} Lambda(n)/n = log P+1+integral_1^infty E(y)/y^2 dy
                              + E(P)/P - integral_P^infty E(y)/y^2 dy.
The constant is -gamma by expanding -zeta'/zeta at 1: for z>0,
-zeta'/zeta(1+z)=(1+z)/z+(1+z) integral_1^infty E(y)/y^(2+z)dy.
Use the ordinary PNT error E(y)<<_A y/log^A(2y) or the ordinary
RH bound E(y)<<sqrt(y) log^2(2y); no estimates for progression
characters enter. For sources see Johnston and Yang,
https://arxiv.org/abs/2204.01980, and Schoenfeld, Sharper bounds for
the Chebyshev functions theta(x) and psi(x). II, Math. Comp. 30 (1976),
Theorem 10.

For s>2H the sum over t of |w(st-N)| is O(1) uniformly, by spacing
and Schwartz decay. Thus the remaining constant cost is
  << N L^2 |C-C0| sum_{s<=S0} tau(s)/s << N L^4 |C-C0|,
which suffices for both conclusions. This with (4),(7) proves (1),(2).

## 5. Exact scope

For every fixed g>=2 one may use f=1_{.=g}; in fact the sum of absolute
values of the individual signed discrepancies over g>=2 satisfies the
same bounds by choosing phases. The signs in h are still necessary in
this argument. Terms p=q may be discarded at O(N H L^2/P), using
p|N+h and counting m+n=(N+h)/p, negligible in either result.

At s=1, the coefficient in (3) would instead be
  A_P(u)-1_{u>P prime} log u
because m,n>=2. This removes a prime, not just a prime power; its
L1 mass is of order X rather than X/sqrt(Q). The harmonic side acquires
the -mu(k) correction and a changed constant as in LongPairLocal.md.
Thus (5) cannot be used for that case. In particular this is a
localization to the coprime discrepancy, not a solution to it.

