# Switching the remaining prime variable: an all-v estimate except one explicit collision
Paper proof under RH. This replaces the bookkeeping of CombinedGrowingRegion.md;
it is not a disjoint extra cut on its old random-free density expansion.
Use its notation, delta=1/4, alpha=1/3, lambda=1+log N,
V=N^{3/4}, Y>=4H, N/(8 lambda^2)<=H<=N/(4 lambda^2), h<=H.
The argument works separately for ell=1 and 2, with the actual outside
coefficients 1 and -1/2 of MellinJointMixed.md. For either choose
w=w_ell, I=I_ell, E=E_ell as there.

## 1. The precise new removal
For both ell retain the same density D_ell and small-gcd A_ell formulas.
Use the new equivalent density representation below on n>V. As before,
delete the entire first drift and the centered d<=j^{1/3} terms.
Set
  J=lambda^{300}.
On J<=j<N^{1/4}, d>j^{6/5}, apply the second identity of
SecondConvolution.md. Its entire second drift can again be removed.
In the second centered terms B=j e t v (d=e t), the new result concerns
**all**
  e<=j^{1/10},     t>j^{6/5},     e t v>V.                   (1)
There is no cutoff on v. On (1), in place of the old two-fold
convolution it suffices to retain the following single sequence:
  sum_{B=j e t p} -mu(e) phi(e)/e * (Lambda(t)-1)
      * (1-1/p) log(p)/p
      * E(jN/(B p); ell j e p) / [log(e t) log(B/j)],        (2)
where (1) holds with v=p, p is prime, j^{7/10}<p<=j^{6/5},
p does not divide ell j e, and (e,ell)=1. All the other terms
of (1), **including the whole v<=j^{7/10} range**, can be deleted
jointly, with Haar norm at most O(sqrt(Nh)). Here and below this
norm means l2 on the actual Y<i<=N. In particular the old region
with both long variables is covered. Only the indicated collision,
not the entire term at a prime in that range, is needed.
This conclusion is a comparison of the branch of (1) with (2);
it does not say that an arbitrary submask of an already estimated
signed sum has smaller norm.

## 2. The exact finite density functional
For fixed j let S be a random squarefree product of primes <=N not
dividing ell j. Include each independently with probability 1/(p+1).
For a positive integer a let g_a be completely multiplicative with
  g_a(p)=(1-1/p) 1_{p not dividing ell a}.
Write g0 for the completely multiplicative function with prime values
1-1/p. For each positive B define y=jN/B and let
  T_y[F]=sum_{(a,ell j)=1} mu(a)^2 w(a/y) F(g_a)/a
                             - I rho(ell j) Expectation[F(g_S)].
If all prime factors of m are <=N then, exactly,
  T_y[g(m)] = 1_{(m,ell)=1} g0(m) E(y;ell j m).             (3)
Indeed the probability that S avoids m is the product of p/(p+1)
over primes of m outside ell j, independent of their multiplicity.
In particular the n>V discrepancy of P_ell(B) is exactly
sum_{jn=B,n>V} mu(n) T_y[g(n)]. This agrees with the original
sequence, since mu restricts n to squarefree values. It is important
to replace the density **before** either convolution, since for
nonsquarefree arguments the earlier g'_j(n) is not this expectation.

Write Z_g(v)=Lambda(v)g(v)-1, D_g(d)=prod_{p|d}(1-g(p)).
Apply mu g log = -(mu g)*Z_g - D_g first in n=d v and then in d=e t
on the indicated subdomain, for every g inside T_y. The second
centered terms are therefore
  mu(e) T_y[g(e) Z_g(t) Z_g(v)] / [log(e t) log(B/j)].       (4)
The second drift is T_y[D_g(d) Z_g(v)]/[log d log(B/j)].
Both signs are positive as two negative signs have been taken.

## 3. Checking the already deleted terms under this representation
Put A(S)=sum_{p|S}log p. For every fixed positive integer m,
  Expectation[(1+A(S))^m] <<_m lambda^{2m}.
Expand the power, group equal primes and use independence; for
multiplicity r>=1, sum_{p<=N} (log p)^r/(p+1) << lambda^{r+1}.
Also every fixed positive moment of
  R_c(S)=prod_{p|S}(1-p^{-c})^{-1}
is uniformly bounded for fixed c>0, by the convergent Euler majorant
with increments O_c(p^{-1-c}). Equivalently, for the first drift,
Expectation[D_{g_S}(n)] has local factors O(1/p) for p not dividing
ell, so the l1 proof of MellinJointMixed.md is unchanged.
For the first centered deletion, replacing Z_{g_S}(v) by Lambda(v)-1
costs O(lambda^3) in expected l1 through N at each fixed j,d:
the extra excluded primes contribute at most
lambda times the expected number of primes of S, which is O(lambda^2)
even by the harmonic bound. With the same counting as in
MellinJointMixed (A), this is affordable. After that replacement only
squarefree d remains, and (3) recovers exactly its formula (H).
Hence the first centered terms still have norm O(sqrt(Nh)).

We recall from SecondConvolution (C),(E) that for sigma=1/2+1/lambda
the normalized fourth-root mean of sum_{v<=A}(Lambda(v)-1)v^{-z}
on z=sigma+i tau, |tau|<=T, is O(lambda^4), uniformly for
A<=N and 1<=T<=N^8. A polynomial in m<=N^2 of normalized L2 bound
B0 on the same intervals has physical Haar norm after dilation k
and multiplication by a weight of size plus variation L0 bounded by
  O(sqrt(Nh/k) lambda L0 (B0+N^{-2})).                      (5)
Its absolute coefficient norm at sigma must be O(N lambda^6), which
holds for all polynomials below by the crude pointwise bounds on
Z_g, D_g, and the two variables <=N. We use the cut x>jV inside
the weight, and can ignore x<=2H since the queried rows never use it.

The absolute weighted error of Z_{g_S}-Z_1 (here Z_1=Lambda-1)
through N on this line is at most
  C[lambda^3+lambda(1+A(S))].
Indeed the extra primes forbidden by S or ell cost at most lambda
per distinct prime, and sum_{p^l<=N} l log p/p << lambda^3.
On the tail v>j^{6/5} this bound has the extra factor j^{-3/5}.
The same statements hold for a<=N with A(S) replaced by log a.
For the second drift the absolute weighted norm of D_{g_S}(d)/log d
over d>j^{6/5} is O(j^{-0.57}R_{1/40}(S)), by the calculation of
SecondConvolution with only the fixed exceptional prime 2 added.
Combine by Cauchy in S with the preceding moment bounds. Consequently
the original W2 estimate there still holds, since the density side
costs O(j^{-0.57} lambda^4) in expected B0 and the real a side incurs
at most the same j^{-0.56} and harmonic loss as before. The constants
in (5) are uniform; one sums the norms before taking the finite
expectation. This completes the older drift checks for both ell.

## 4. Exact reduction of (4)
First replace Z_g(t) by Z_1(t), retaining Z_g(v) for all v.
In (5) use k=j e, with 1/log(e t) inside the t polynomial. This
monotone factor is harmless by partial summation. By the preceding
tail bound and Cauchy in S the product error has expected B0
O(j^{-3/5} lambda^8), and likewise on each a. The weight
w(a x/(jN))/log(x/j) times the lower cutoff has bounded variation
uniformly, as does the density analogue. Summing 1/a costs O(lambda).
Hence the total norm is
  << sqrt(Nh) lambda^{10} sum_{j>=J} j^{-1/2-3/5}
                                   sum_{e<=j^{1/10}} e^{-1/2}
  << sqrt(Nh) lambda^{10} J^{-0.05}.
In particular no assertion of independence between g(t) and g(v)
has been made. We may now suppose (e,ell)=1, e squarefree, and put
k=j e, K=ell k. For v not a prime power the only remaining factor
in (3) is E(y;K). For v=p^l use (3) twice. After dividing by phi(e)/e,
one obtains exactly
  Z_1(v) E(y;K)
   + log p [b_l-1] E(y;K)
   - 1_{p not dividing K} log p (b_l/p) E(y/p;K p),          (6)
where b_l=(1-1/p)^l for p not dividing ell, and 0 otherwise.
Indeed E(y;Kp)=E(y;K)-E(y/p;Kp)/p for p not dividing K,
by removing multiples of p from the squarefree sum and using
rho(K)-rho(Kp)=rho(Kp)/p. Formula (6) includes repeated prime
factors, including the case p|e.

By the Mellin estimate (G) of MellinJointMixed, on 2H<x<=N the
weight E(jN/(p x);Kp) with 1<=p<=j^{7/10} has size plus variation
  << lambda^{1/2} (p/j)^{0.74}.                             (7)
Take its epsilon at most 1/1000: Kp<=2j^{1.8}, j/p>=j^{0.3},
so (3/4-epsilon)-0.74 supplies enough slack to absorb (Kp)^epsilon.
For variation use Cauchy in log y and (G), over length O(lambda).
The same bound with p=1 and K alone applies to E(y;K). For any
p<=N a crude uniform bound O(lambda) holds instead by summing
the bounded variations of w(a x p/(jN))/a at a<=N and the constant
density (only p not dividing K is needed). Both bounds survive
multiplication by 1_{x>jV}/log(x/j), since log(x/j)>>lambda.

In (6) the first two terms have combined v-polynomial L4 mean norm
O(lambda^4) by (C) and the absolute correction sum, while the t
polynomial costs O(lambda^4). Estimate (5) and (7) give at most
  O(sqrt(Nh) lambda^{10} J^{-0.19})
after summing j,e. It remains to charge the last term of (6).
For a fixed prime power v=p^l the dilation is k p^l; discard kp^l>N.
Only the t polynomial remains, costing O(lambda^4), and (5) brings
an additional factor lambda. For p<=j^{7/10} the cost apart from
sqrt(Nh/k) is at most
  const * lambda^{5.5} j^{-0.74}
      sum_{p<=j^{7/10}} (log p) p^{0.74-1} sum_{l>=1} p^{-l/2}
    << lambda^{5.5} j^{-0.572}.
Here sum_{p<=X} (log p) p^{-0.76} << X^{0.24} by Chebyshev.
For p>j^{7/10}, l>=2 the crude variation gives at most
  const * lambda^6 sum_{p>j^{7/10}} (log p)/p^2
     << lambda^6 j^{-0.7}.
For p>j^{6/5} and l=1 the corresponding tail is
O(lambda^6 j^{-0.6}). The worst total is thus
  O(sqrt(Nh) lambda^6 sum_{j>=J} j^{-0.572-1/2+0.05})
   = O(sqrt(Nh) lambda^6 J^{-0.022}) = O(sqrt(Nh)).
The only term not charged is exactly (2).

## 5. Conclusion and limits
The combination to subtract from the full f is the deletion from
sections 1 and 3, together with (4) on (1) minus (2), separately
for each ell and with the outer +/- coefficients. Its clipped Haar
norm is O(sqrt(Nh)), so both raw mixed terms and the self term
together cost O(N h lambda) by Cauchy. Summing with the true
normalized shifts gives O(N lambda^2). The newly untreated term
inside (1) has one prime p in a moving interval and an extra 1/p.
The rest of the complementary sequence from CombinedGrowingRegion
persists, with the indicated new expansion for both ell. The result
does not assert a bound for (2), or for the full frozen theorem.
