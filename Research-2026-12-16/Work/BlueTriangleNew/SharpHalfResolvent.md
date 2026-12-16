# Removing the repeated-sieve iteration: exact resolvent and a local Mobius split

This note supplies arithmetic identities and coefficient estimates
for the unresolved five-half-slot region. It does not by itself
settle all energy estimates for the resulting buckets.

Write l(n)=log n/log A, Df(n)=l(n)f(n), c=1/2,
lambda=Lambda/log A, and 1 for the constant arithmetic function;
stars denote Dirichlet convolution. Let M be a fixed smooth shallow
Mobius cutoff, equal to mu on l(n)<=gamma. Put Z=M*1. We may work
directly with such slots, via
 Lambda = M*log + (epsilon-Z)*Lambda,
iterated at most 1+floor(log_A(N)/gamma) times on n<=N. Here
epsilon is the convolution unit. Indeed epsilon-Z vanishes through
A^gamma. This identity is an alternative arithmetic expansion,
not a second sieve applied to VaughanJointSieve.

## 1. Exact inversion at the half-slot

Set f(n)=Z(n) 1_{l(n)>c}, r=(D-c)f+lambda*f. Since D1=lambda*1,
 (D-c)(1*f)=1*r.
Both sides vanish through A^c; inversion gives exactly
 f(n)=sum_{mv=n, x=l(v)-c>0} r(v) C_x(m),
 C_x(m)=sum_{b|m} mu(b)/(x+l(m/b))
       =integral_0^infty exp(-xt)
           prod_{p^j || m} [p^(-jt/log A)-p^(-(j-1)t/log A)] dt.    (1)
The signs in (1) matter. Thus x |C_x(m)| is bounded after t=u/x
by the exponential average of
 prod_{p|m} min(1,u l(p)/x).
In particular m has an ordinary single weak sieve bound at scale x,
not an iterated divisor weight. For m<=A^w, x<=w<=1,
 sum_m |x C_x(m)|^2/m << w/x
by Jensen, Chebyshev and Mertens: split primes through x/(1+u)
in log_A coordinates, where the first-order log Euler cost is
bounded, and then up to w, giving log((1+u)w/x)+O(1).
This estimate has a smooth version in x~X. Keep t=u/X in (1),
so the only x dependence is exp(-ux/X); each bounded number of
logarithmic derivatives costs only a polynomial in u. This version
also works at x>=1/log A with uniform constants.

## 2. Decomposing the forcing term

Suppose 0<x=l(v)-c<gamma. Put
 M_x(d)=mu(d)(1-l(d)/x)_+,   W_x=M_x*1,    B_x=M_x*M^(-1).
The inverse denotes a formal Dirichlet inverse. At l(m)<x,
 B_x(m)=W_x(m)=epsilon(m)+lambda(m)/x
since D mu = -lambda*mu. Consequently
 r(v)= x W_x(v) - x sum_{m|v,l(m)>=x} B_x(m) Z(v/m).             (2)
The last variable in every subtracted term lies at or below A^c.
There is no long inverse expansion: B_x=W_x*sum_{j>=0}(epsilon-Z)^j
truncates at O(1/gamma) on the domain. In particular B_x(m)=W_x(m)
for l(m)<=gamma. If x<=l(m)<=x+Y<=gamma then
 x W_x(m) = lambda(m)
          + sum_{d|m,l(d)>x} mu(d)(l(d)-x)    (m>1).
This separates prime powers from the small complementary divisor,
which has logarithmic size at most Y. At exact endpoints the
coefficient l(d)-x is zero.
An alternative exact identity, useful for avoiding sharp x cuts,
is to put r_full=(D-c)Z+lambda*Z. For x>0,
 r(v)=r_full(v)-sum_{q|v,l(q)>=x} lambda(q) Z(v/q).
On writing r_full(v) as a sum over d|v its coefficient is
 x M(d)+(lambda*M)(d), equal to (x-l(d))mu(d) on l(d)<=gamma.
Thus the free variable v/d has an exact linearly vanishing
weight at l(d)=x. The crossed prime powers are explicit.

## 3. Local split at distance Y below the edge

Consider l(d)=x-y with Y<=y<=2Y, 0<Y<=x<=gamma. We need to expose
a Mobius cutoff of width much smaller than Y, even when x/Y is
arbitrarily large. The following split has NO cost exponential in
x/Y. In this section take 1/log A<=Y. Let beta=Y/40, phi smooth,
one on [0,1], zero above 2. Set t_0=0, t_i=2^(i-1)/beta (i>=1)
and write mu_t(n)=mu(n)exp(-t l(n)), 1_t(n)=exp(-t l(n)). Then
 mu_{t_(i-1)} = mu_{t_i} * P_i,    P_i=mu_{t_(i-1)}*1_{t_i}.
Start with n_0=d, expand n_{i-1}=q_i n_i by this identity and
stop on the phi(l(n_i)/beta) term; on its complement continue.
At depth j this gives the precise coefficient
 sum_{q_1 ... q_j b=d} P_1(q_1)...P_j(q_j) mu_{t_j}(b)
    phi(l(b)/beta) prod_{i<j} [1-phi(l(q_{i+1}...q_j b)/beta)].    (3)
The series over j equals mu(d). The unexpanded tail at j has
l(b)>=beta, hence is bounded by exp(-2^(j-1)) times the number
of divisors of d, using the positive majorant below.

For Q=q_1...q_j, the sum over factorizations of prod |P_i(q_i)|
is multiplicative; its local coefficient at p is exactly
 sum_{i<=j} (exp(-t_(i-1)l(p))-exp(-t_i l(p)))
    =1-exp(-t_j l(p)).
More strongly at p^k its coefficient is at most that same bound.
Indeed the coefficient of z^k in the local generating function
of |P_i| for k>=1 is (a_{i-1}-a_i)a_i^(k-1), a_i=exp(-t_i l(p)).
Inductively if the prior coefficients beyond degree zero are
bounded by 1-a_{i-1}, the new coefficient is bounded by
 (1-a_{i-1}) [1+(a_{i-1}-a_i) sum_{s=0}^{k-2} a_i^s]
       +(a_{i-1}-a_i) a_i^(k-1) <= 1-a_i.
Thus Q has a single weak majorant. In particular before the
tail gain or Fourier costs,
 sum_{Q<=A^x} (sum_{q_1...q_j=Q} prod |P_i(q_i)|)^2/Q
     << 1+t_j x.
All constants are independent of the ratio x/Y.

To separate b in (3), Fourier-expand the compact cutoffs in
l(n_i)/beta, using a constant minus an integral for complements.
This gives unit twists of Q's constituents and of b. Retain
phi(l(b)/beta) as a compact mask. For j>=2 retain also the
redundant independent condition l(q_j)>=beta or l(b)>=beta/2
with the first threshold replaced by beta/2: at least one holds
since l(q_j b)>=beta on support. More precisely use a smooth
partition selecting b when l(b)>=beta/3 and selecting q_j
otherwise (then l(q_j)>=beta/2). On the b branch incorporate
exp(-t_j l(b)) into the smooth compact mask, gaining
exp(-2^(j-1)/3) up to polynomial factors in 2^j in fixed
derivatives. On the q_j branch multiply by the redundant hard
cut l(q_j)>=beta/2. The identity
 |P_j(q)| <= exp(-t_(j-1) l(q)/2) |P'_j(q)|
holds with P'_j formed by subtracting t_(j-1)/2 from both
parameters. On prime powers this follows directly; in fact
it is an equality. The modified local coefficient at any prime
power is <=min(1,t_j l(p)), so combining with the previous
majorant gives at primes <=2 min(1,t_j l(p)), and at p^k a bound
k+1. For primes with l(p)>=beta one must NOT pay 2 per prime
over an unbounded range. Here the added first-degree coefficient
is <=exp(-t_(j-1)l(p)/2), whose reciprocal-prime weighted sum
over that range is O(1) by partial summation. The resulting
single Q squared mass is still O((1+t_j x)^C); more precisely
it is O((1+2^j)^C x/Y), since only l(p)<=beta costs the
polynomial in 2^j. The gained exponential is at least
exp(-2^(j-2)/4). It absorbs all fixed polynomial costs and the
C^j or C^j j^C costs of Fourier separation, even after including
a fixed number of derivatives or powers of the sum of Fourier
frequencies. On this branch the b mask derivatives have at most
polynomial cost in 2^j. This proves convergence with the same
single-scale losses, not a growing number of divisor weights.

In a free slot v=d u, strip off Q and transform u by Poisson.
Since l(u)=c+y, the normalized dual frequency length is c-y
in log_A coordinates up to logarithmic tails, and b contributes
at most 2 beta. Thus the hot bucket can retain a fixed fraction
of the saving y; the Q polynomial goes into a different bucket.
This final length statement presumes one has allowed a margin
large compared with log log A/log A for the Fourier tails. The
complete holder assignment and the sum over all interacting
x,y scales are separate issues.

