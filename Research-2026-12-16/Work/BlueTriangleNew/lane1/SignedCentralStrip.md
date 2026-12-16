# A sharp signed central strip for the actual coprime prime residual

Paper theorem under ordinary RH, at each integer K, without averaging
in K. It concerns the physical sum itself, not just its local model.
Use precisely the common threshold of AllPowerCoprime:
  K^delta<=M<=K^(1-delta), H=K/M, P=H/(C K^nu),
  0<nu<delta/4, C>=64 fixed.
Let b be smooth compact inside (0,1), omega smooth zero through 1
and one from 2, and W a fixed smooth odd function on [-1,1], e.g.
W(u)=integral phi(t)e(tu)dt for an odd smooth shell profile phi.
Here e(t)=exp(2 pi i t). For 1<=J<=H use the SHARP mask
 V(r)=1_{|r-K|<=J} W((r-K)/H).
For each r define, with ordered pairs, p and p' allowed equal,
 T(r)=sum_{d,e>=2,(d,e)=1} sum_{p,p' prime: dp+ep'=r}
  log p log p' omega(p/P) omega(p'/P) b(dp/K)b(ep'/K).
Write F_d(u)=b(u)omega(Ku/(dP)) and
 I(r)=sum_{d,e>=2,(d,e)=1} S_de(r) K/(de) (F_d*F_e)(r/K),
where * is continuous convolution and
 S_de(r)=sum_q c_q(r)c_q(d)c_q(e)/phiEuler(q)^2
with Ramanujan sums. Both cofactor indices are <K/P.
Then for every eps>0
 |sum_r V(r) T(r)|         << K^eps (J/H) (K+J^2),                     (1)
 |sum_r V(r) [T(r)-I(r)]| << K^eps (J/H) (K+J^2/sqrt(P)).             (2)

Thus (1) saves a power of K for J<=K^-a min(H,(KH)^(1/3)),
and (2) for J<=K^-a min(H,(KH sqrt(P))^(1/3)), a>0 fixed.
For M>=sqrt K in particular both reach J=H K^-a. No claim is made
at J comparable to H or for the full signed discrepancy. These bounds
do not assert that I(r) approximates T(r) at an individual r.

## 1. Exact one-sided centering at every g

Expand (d,e)=1 by mu(g) and write d=ga, e=ga'. For 1<=g<=K/P put
 X=K/g, A_g={a>=1: ga>=2},
 U_g(n)=b(n/X) sum_{ap=n,a in A_g} log p omega(p/P),
 B_g(v)=b(v) sum_{a in A_g} omega(Xv/(aP))/a .
These are respectively the actual integer sequence and the continuous
prime density. Their smooth envelope supports are fixed in (0,1);
U_g is bounded by O(log K) since the distinct prime divisors have
product at most n. All fixed derivatives of B_g are O_j(log K),
since differentiated cutoff terms have X/(aP) bounded on support.
In particular
 sum_r V(r) T(r) = sum_g mu(g) sum_{n,n'} U_g(n) U_g(n') V(g(n+n')).

Put xi smooth one up to 1 and zero from 2 and take the entire function
 A(s)=sum_p log p omega(p/P) xi(p/K) p^(-s)
       - integral_0^infty omega(y/P) xi(y/K) y^(-s) dy.
Its value c=A(1) satisfies |c|<<_eta K^eta P^(-1/2). On sigma=.5+eta
one has |A(sigma+it)| <<_eta K^eta (2+|t|)^eta for any fixed small
eta>0. To see both statements, on smooth dyadic blocks of size Z
between P/2 and 4K use the RH explicit formula with Lambda. The pole
term is precisely the subtracted integral. Nontrivial zeros contribute
 O(Z^(.5-sigma) sum_gamma (1+|gamma-t|)^(-2))
 << Z^(.5-sigma) log(2+|t|),
by integrating the smooth scaled profile in log coordinates and the
unit zero count. Trivial terms are smaller; removing powers costs
O(Z^(.5-sigma) log^2(2K)) by counting. Summing proves the bounds.

Define D_g=B_g+c b and R_g(n)=U_g(n)-D_g(n/X). The extra constant
is needed even for g=1: the series of A_g is zeta(s)-1_{g=1}.
For |alpha|<=1/2 and m=X alpha,
 Rhat_g(alpha):=sum_n R_g(n)e(n alpha)
 = (1/(2 pi)) integral_R X^(sigma+it)
    [zeta(sigma+it)-1_{g=1}] A(sigma+it)
    B_m(sigma+it) dt + O_L(K^-L),                                      (3)
 B_m(s)=integral b(v)e(mv)v^(s-1)dv.
Indeed Mellin inversion at Re s=2 with A(s) subtracts exactly the
continuous integral X integral B_g(v)e(mv)dv; xi is one in all
nonvanishing terms. Move the line to sigma=.5+eta. The residue is
c X integral b(v)e(mv)dv. The two continuous smooth terms differ
from the corresponding sampled terms by arbitrary savings from
Poisson, since nonzero translates have distance >=X/2 and X>=P
is a fixed power of K. The shifts are justified by rapid test decay
for each fixed K and polynomial strip bounds. There is no Perron
endpoint approximation to V here: V has not yet been used.

Two consequences, uniform for all g in range, are
 integral_{|alpha|<=u} |Rhat_g(alpha)|^2 dalpha
    <<_eps K^eps (1+X u)             (0<=u<=1/2),                       (4)
 |sum_n R_g(n) f(n/X)| <<_eps K^eps sqrt(X)                            (5)
for smooth f of bounded fixed seminorms on the support of b.
For (5) insert f into the test in (3) at alpha=0. For (4) truncate
at |t|<=C_b(1+Xu) for the full alpha interval. Outside this range
B_m decays to arbitrary order in |t| by nonstationary log phase.
With the RH subpower bound on zeta and the bound for A, the squared
tail integrated in alpha is O(K^eps X u (1+Xu)^(-2)), choosing eta
small. For the retained integral write the t factor apart from X^sigma
and B_m as Q(t), extended by zero. Plancherel in m, then in log v,
gives
 integral_R |integral Q(t) B_m(sigma+it) dt|^2 dm
   <<_b integral |Q(t)|^2 dt << K^eps (1+Xu).
The conversion dalpha=dm/X and X^(2 sigma) leave only X^(2 eta).
As usual shrink eta to absorb the losses. Only the retained expression
is extended in m. This proves (4), without averaging in X or K.

## 2. The sharp signed convolution

For g>J, at most three multiples of g are in the strip. At each,
the convolution is trivially O(X log^2 K); the same holds with
B_g sampled on the lattice. These g cost O(K^eps K J/H) in total.
For g<=J let V_g(k)=V(gk). Its transform satisfies
 |Vhat_g(alpha)| << (J/H) min(1+J/g,1/||alpha||)
by bounded variation and the trivial count. Here || || is distance
to the nearest integer. This bound includes the two endpoint jumps.
For the R_g by R_g term, discrete Fourier inversion, (4), and dyadic
summation from u=g/(2J) to 1/2 give
 |sum_{n,n'} R_g(n) R_g(n') V_g(n+n')|
 << K^eps (J/H)(X+1+J/g).
Indeed the initial interval costs O(1+J/g+X), each subsequent shell
O(1/u+X), before the common factors and harmless logarithms.

For a uniformly smooth envelope D with derivatives O_j(log K)
supported as above, the function
 f(y)=sum_k V_g(k) D(k/X-y)
has each required derivative bounded by
 O_j(log K (J/H)(1+J^2/(gK))).
To see this first replace D(k/X-y) by D(1-y). The sum of V_g is
O(J/H) by integral comparison with its vanishing odd integral even
when K/g is not integral. The replacement costs O(log K (J/H)
(J/g)(J/K)) by the derivative bound, also after differentiating in y.
Thus (5) bounds each mixed term with D_g by
 K^eps sqrt X (J/H)(1+J^2/(gK)).
The same smooth estimate without (5) bounds D_g by D_g terms using
X in place of sqrt X. Summing g<=J using sum_g X<<K log K,
sum_{g<=J} sqrt X << sqrt(KJ), sum_g sqrt X/g << sqrt K proves (1).

For (2), the two D_g factors can be replaced by B_g with aggregate
cost O(K^eps (J/H)(K+J^2/sqrt P)) by the bound on c and the same
smooth estimate. Mixed terms fit this budget since P<=K. It remains
to identify the sampled B_g by B_g term with the weighted local model.

## 3. Matching the entire local prediction on the same strip

For each g<=J and each k in support the smooth lattice convolution is
 sum_n B_g(n/X) B_g((k-n)/X) = X (B_g*B_g)(k/X)+O_L(K^-L)
by Poisson. For g>J the previous trivial bound applies also to the
continuous expression sampled at k. In the k sum replace sampling
at multiples of g by (1/g) times integration in r. The total variation
of V(r) (B_g*B_g)(r/K) is O(log^2 K J/H), so the error after X and
summation in g costs O(K^eps K J/H). Expanding B_g and summing mu(g)
now gives exactly
 sum_{d,e>=2,(d,e)=1} K/(de) integral V(r) (F_d*F_e)(r/K) dr.
Here X/g=K/g^2 and a=d/g, a'=e/g supply the normalization.

Finally for each coprime d,e in range, on every subinterval I of
[K-J,K+J] one has sum_{r in I} S_de(r)=length(I)+O_eps(K^eps).
Indeed use the primitive formula of SmoothLocalFifth §1. Put A=de,
b0=1 if even A and 2 otherwise. In the divisor expansion l<=2K,
the conditions are l|r, b0|r and (r,A)=1, with (l,2A)=1. Expand
the last by sum_{j|A} mu(j)1_{j|r}. Each count of multiples of b0 j l
costs O(1) beyond its length main term, with weights
 C_A mu(j) f(l)/l in that note. Absolute summation costs K^eps by
the divisor bound and f(l)<<_eps l^eps. Extending the length term
to infinity costs O_eps(K^eps) by the l^-2 tail, and its coefficient
is exactly one by the Euler product there. This works for every
endpoint convention. Partial summation with V(r)(F_d*F_e)(r/K),
of variation and supremum O(J/H), and the harmonic cofactor sums
turn the last continuous expression into sum_r V(r) I(r) at cost
O(K^eps K J/H). This finishes (2).
