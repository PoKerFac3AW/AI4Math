# A growing, jointly deleted signed region, crossed against the FULL sequence
Paper theorem, under RH. This is not a bound on the remaining square.
Unlike the fixed-cofactor self-pair estimate, the reduction here deletes
**all interactions** of one explicit growing subfamily, at every scale
and with the actual common cutoff. It uses a different partition of the
denominators before any mask is imposed. In particular do not add it
as a disjoint bound on top of a coprime-only or determinant-cut estimate.

## 1. Exact partition and statement
Let lambda=1+log N; suppose N/(8 lambda^2)<=H<=N/(4 lambda^2),
1<=h<=H, Y>=4H and M<=N. Write
  H_h f(i)=sum_{0<=l<h} (f(i-l)-f(i-h-l)),
  C_Y(f,g;M)=sum_{Y<i<M-Y} H_h f(i) H_h g(M-i).
Use the actual full sequence f(B)=Lambda(B)-1 for B>=1.
On the queried indices B>2H it has the same Haar transforms as
the complete true Ramanujan polynomial:
  sum_{q<=N} b_q c_q(B)
    =sum_{m|B} mu(m) log(N/m) = Lambda(B)      (1<B<=N),
  b_q=sum_{m<=N,q|m} mu(m) log(N/m)/m .
The identity uses sum_{q|m}c_q(B)=m 1_{m|B}; the extra constant is
killed by H_h. The RH input for f is the known prime variance
  sum_{1<=i<=Z} |sum_{i-t<n<=i,n>=1}(Lambda(n)-1)|^2
        << Z t (1+log(2Z))^2, 1<=t<=Z,
as used in the earlier SelbergInput argument. We also use the ordinary
RH prime number theorem and the RH Mertens bound.

Fix 0<delta<5/11 and V=N^{1-delta}. Use the explicit weight
  chi(x)=0 for x<=1/3, 6x-2 for 1/3<x<1/2, 1 for x>=1/2,
  w(x)=chi(x) max(0,log(1/x))     for x>0.
Take the exact summand mu(q) w(q/N)/q of b_q and leave the rest on
the complementary side. Thus all q>N/2 occur with their full true
weight and the m=q term for N/3<q<=N/2 is split continuously; terms
m=2q are not inadvertently included. Both ends of w are zero.
Let P_w be the resulting Ramanujan sum. No claim is made that the
corresponding discontinuous lower cut can replace w without loss.

Put
  L_w(y;k)=sum_{a>=1,(a,k)=1} mu(a)^2 w(a/y)/a,
  I_w=integral_0^infty w(x) dx/x,   rho(k)=zeta(2)^{-1} prod_{p|k}p/(p+1),
  E_w(y;k)=L_w(y;k)-I_w rho(k).
By the exact gcd grouping of ReducedCofactor.md, or directly writing
q=an with n=gcd(q,B), c_q(B)=mu(a)phi(n) for squarefree q,
  P_w(B)=sum_{jn=B} mu(n)phi(n)/n L_w(N/n;B).
The density alone is D_w(B)=I_w rho(B) prod_{p|B}1/p.
We work on the exact summand with n>V after this density subtraction:
  T_w(B)=sum_{jn=B,n>V} mu(n)phi(n)/n E_w(N/n;B).

For a>=1 define g_a completely multiplicatively by
g_a(p)=(1-1/p)1_{p not dividing a}; define g'_j completely
multiplicatively by g'_j(p)=(1-1/p) times 1 if p|j and p/(p+1)
otherwise. Define the growing branch R(B) by the following finite sum:
  sum_{j d v=B, dv>V, d<=j^{1/10}} mu(d)/log(dv) times
   { -sum_{a>=1,(a,j)=1} mu(a)^2 g_a(d) w(adv/N)/a [Lambda(v)g_a(v)-1]
     + I_w rho(j) g'_j(d) [Lambda(v)g'_j(v)-1] } .           (1)
All actual a are present. Both j and d can grow; j<N^delta follows
from B<=N. The central estimates of this note are
  sum_{Y<i<=N} |H_h R(i)|^2 <<_delta N h,                    (2)
  |C_Y(f,f;M)-C_Y(f-R,f-R;M)| <<_delta N h lambda.            (3)
These are uniform in the designated range, so summing with weights
11,8,2 divided by 12h at M=N,N-h,N-2h and over O(lambda) dyadic h
costs O_delta(N lambda^2). In (3) the full complementary sequence,
not just a second copy of a fixed Type I branch, is retained.

## 2. Exact cancellation of the deterministic drift
For either g the identity
  mu(n)g(n) log n = -[(mu g)*(Lambda g - 1)](n) - [(mu g)*1](n),
  [(mu g)*1](n)=prod_{p|n}(1-g(p))
follows from mu log = -mu * Lambda and complete multiplicativity.
Here * means Dirichlet convolution and 1 the constant sequence.
As mu restricts n to squarefree values, the L_w part of T_w carries
mu(n)g_a(n) when (a,j)=1, and the density carries
-I_w rho(j) mu(n)g'_j(n). Thus (1) is precisely the part d<=j^{1/10}
of the centered convolution in the exact identity for T_w.

For clarity the deterministic second convolution can also be removed
in its entirety. For any eta>0 its nonnegative mass through N is
O_eta(N^eta) uniformly in a,j<=N, by inserting (N/n)^r and using the
Euler product. The factors 1-g'_j(p) are at most 2/(p+1); for g_a
they are 1/p except at p|a, which incurs the extra factor
prod_{p|a}(1-p^{-r})^{-1} <<_{r,s} a^s for every s>0.
Choose r,s sufficiently small. There are j<N^delta and the a harmonic
sum costs O(lambda). Hence the combined signed drift W of T_w,
including its divisor weights and 1/log n, has l1 norm
O_eta(N^{delta+eta}), as in ReducedSignedDrift.md. It follows by
the norm sqrt(2h) per atom that W also satisfies (2) for small
enough eta because delta<5/11. D_w has l1 norm O_eta(N^eta)
by the same Euler argument. Thus (3) is valid as well with
R+D_w+W in place of R, taking W with its actual sign.

## 3. Why the joint a sum saves more than a half power
Uniformly in k and Z>=1, for every eta>0, under RH
  sum_{a<=Z,(a,k)=1} mu(a)^2
    = rho(k)Z + O_eta(k^eta Z^{2/5+eta}).                   (4)
Indeed the RH bound for the prefix of mu also holds with (d,k)=1
and loss k^eta: convolve mu with the indicator of integers supported
on primes dividing k, paying prod_{p|k}(1-p^{-1/2})^{-1} <<_eta k^eta.
In mu(a)^2=sum_{r^2|a} mu(r), split at R0=Z^{2/5}. The small r
give the main term by counting integers coprime to k, with error
O(R0 tau(k)). Extending the r^{-2} main series costs
O_eta(k^eta Z R0^{-3/2+eta}) by the preceding RH bound and partial
summation. For larger r first fix m<=Z/R0^2 and sum mu(r) on
R0<r<=sqrt(Z/m) with (r,k)=1. The sum of the bounds is at most
  O_eta(k^eta sum_{m<=Z/R0^2}(Z/m)^{1/4+eta/2})
     <<_eta k^eta Z R0^{-3/2+eta}.
The Euler main factor is rho(k), proving (4) for small eta and thus
for every eta.

The two functions w(x) and -x w'(x) have bounded variation and
support in [1/3,1]. The second has integral zero against dx/x
because w is continuous with both endpoint values zero. Partial
summation in (4) therefore gives, uniformly for y>=1,
  |E_w(y;k)|+|y (d/dy)E_w(y;k)| <<_eta k^eta y^{-3/5+eta}. (5)
The derivative statement is a.e.; E_w is locally absolutely continuous
as a finite sum on compact y intervals. This avoids every artificial
lower pulse at B=jN/(2a), a step not available for the discontinuous
top-half weight in isolation.

## 4. Prime powers and the actual centering
In (1) replace both square brackets by Lambda(v)-1. If v=p^l then
  |g_a(v)-1|<=l/p+1_{p|a},    |g'_j(v)-1|<=2l/p .
The sum of 1/a over N/(3dv)<a<=N/(dv) is O(1), and over its multiples
of p it is O(1/p), even if the interval is short (write a=p b).
Since Lambda vanishes otherwise, the l1 cost for a fixed j,d is
O_delta(lambda^3), using
  sum_{p^l<=N} (l+1) log(p)/p << lambda^3
by the harmonic sum and summing l<=log N/log p.
There are O(N^{1.1 delta}) pairs j,d, and 1.1 delta<1/2. The
total error thus has l1 norm O_delta(sqrt(N)), adequate for (2)
by the atom bound. In particular no uniformity in a conjectural
prime-power distribution is required.

For mu(d) nonzero, g_a(d)=phi(d)/d times 1_{(a,d)=1}, and
rho(j)g'_j(d)=phi(d)/d rho(jd). Thus after this replacement the
whole inner sum and the density in (1) recombine, **before taking
absolute values**, into the following sequence for each j,d:
  -mu(d)phi(d)/d  1_{j d | B} [Lambda(B/(jd))-1] 1_{B>j V} W_{jd}(B),
  W_{jd}(B)=E_w(jN/B;jd)/log(B/j).                          (6)
This is an equality including the original coprimalities, not an
independence heuristic. One must not estimate the terms with a
separately in (6).

## 5. Haar estimate uniformly in the dilation and in h
On the whole interval 2H<=B<=N and j<=N^delta the denominator
log(B/j) is bounded below by a positive constant times lambda
for sufficiently large N. Taking eta small (for example 1/500)
in (5), since d<=j^{1/10}, gives
  |W_{jd}(B)| <<_delta j^{-0.59}/lambda,
  |W_{jd}'(B)| <<_delta j^{-0.59}/(H lambda)               (7)
a.e. and in the corresponding Lipschitz sense for differences.
Write k=jd and f_k(B)=1_{k|B}(Lambda(B/k)-1), zero for B<=0.
For all 1<=s<=h, the prime variance gives
  ||sum_{0<=l<s} f_k(i-l)||_{l2(1<=i<=N)}
                  << sqrt(N s/k) lambda.                  (8)
For s>=k use endpoint floor(i/k) of multiplicity at most k and
the two possible lengths floor(s/k), ceil(s/k) in the quotient.
They are <=floor(N/k) for large N since s<=H and k<=N^{1.1delta}.
For s<k each window contains at most one multiple and each multiple
occurs at most s times. The crude bound sum_{m<=N/k}|Lambda(m)-1|^2
<< (N/k) lambda^2 suffices in that case.

Ignoring the single lower cutoff B>j V for the moment, apply discrete
summation by parts to each length-h box in H_h(f_k W_{jd})(i).
A terminal value of W times a length-h box uses the first bound in
(7). The remaining h-1 terms each use a successive difference of W
times the shorter right-ended box. Here i>Y>=4H, so the two boxes
only use B>2H, and (8) also covers the translated indices. By the
triangle inequality in l2 the total norm is at most
  const * j^{-0.59} [sqrt(N h/k)+H^{-1} sum_{s<h} sqrt(N s/k)]
       << j^{-0.59} sqrt(Nh/k).                            (9)

The cutoff at j V can only require an additional estimate on at most
2h indices spanning that boundary (the rest either vanish or agree).
When j V<=2H it is entirely absent from the queried range. Otherwise
j>2H/V >= N^delta/(4 lambda^2). On the boundary the ordinary RH
prime number theorem bounds each interval sum of f_k by
O(sqrt(N/k) lambda^2), since the quotient endpoints lie in [0,N/k].
Partial summation and (7) on the truncated window therefore cost
O(j^{-0.59} sqrt(N/k) lambda) pointwise. Its l2 cost is at most
O_delta(j^{-0.58} sqrt(Nh/k)), using lambda<<_delta j^{0.01}
when j V>2H. This loss is essential unless the cutoff is absent.

Combining (9) and the boundary bound and summing over j,d gives
  ||H_h R||_{l2(i>Y,i<=N)} <<_delta sqrt(Nh)
     [1+sum_{j>=1} j^{-0.58-1/2} sum_{d<=j^{1/10}} d^{-1/2}]
    <<_delta sqrt(Nh),
since the outer terms are O(j^{-1.03}). This proves (2).
The same proof allows independent bounded scalar multipliers at each
j,d, provided the full a sum and its matching density stay together.

## 6. Both true mixed terms
The Selberg bound for f gives ||H_h f||_{l2(i>Y,i<=N)}<<sqrt(Nh) lambda.
Therefore
  C_Y(f,f;M)-C_Y(f-R,f-R;M)
    =C_Y(R,f;M)+C_Y(f,R;M)-C_Y(R,R;M)
has absolute value O_delta(N h lambda) by Cauchy-Schwarz, as stated.
This estimate does not require the complement to satisfy a separate
prime conjecture. It also applies to R+D_w+W by section 2.
The exact remaining physical sequence then consists of the complementary
Ramanujan part, the n<=V discrepancy from P_w, and the centered
T_w terms with d>j^{1/10}, up to the constant killed by Haar.
The present note does not remove that remaining square or permit
the smooth region and the sharp region to be counted twice.
