# True equal primes in the smooth coprime bridge

Under ordinary RH, both threshold choices in HalfPrimeBridge can also
impose p != p' after integration on a smooth shell, retaining the same
local prediction. There is no corresponding assertion here inside an
absolute value in the frequency variable.

Use K^delta<=M<=K^(.5-delta), fixed 0<delta<1/4, the W of
JointSmoothLocalHalf and the smooth chi_i of SmoothLocalFifth. Assume
P=max(P1,P2) grows as a fixed positive power of K, P<=K, as holds in
the two applications. Write chi(p)=chi1(p/P1) chi2(p/P2).
Then for fixed K, summing over ordered coprime d,e>=2,
 sum_{d,e} sum_p (log p)^2 chi(p) b(dp/K)b(ep/K) W((d+e)p/K)
   <<_eps K^eps (K/M + K/P + sqrt(K) M).                              (1)
The first sum is signed overall. In the two applications (1) is
O(K^(1-delta/2)) by choosing eps small enough.
This note requires actual smooth prime cutoffs, not arbitrary cofactor
masks.

## 1. Angular multiplicity

Set t=d+e, u=tp/K. For each u in the fixed compact support one has
 sum_{2<=d<=t-2,(d,t)=1} b(du/t)b((1-d/t)u)
 = phi(t) F(u) + O_b(tau(t)),
 F(u)=integral_0^1 b(vu)b((1-v)u)dv.
This is inclusion-exclusion on divisors of t and the Riemann-sum
error bound by total variation in v, with O(1) for the two removed
endpoints. It holds even for t=1,2,3 by enlarging the constant. Both
sides vanish outside a fixed compact subset of (0,2). Thus t<=2K/P.
For each t the sum over integer p of |W(tp/K)| on the support is
O(1+K/(tM)) by Schwartz decay. The total error in (1) is therefore
O_eps(K^eps(K/M+K/P)). No distribution of primes is used here.

## 2. Radial sum

Put G=F W. Insert a smooth cutoff xi(p/K), one through 2 and zero
from 3 on, without changing the main term. Its Mellin representation
is the integral on Re s=3 of
 K^s G*(s) zeta(s-1)/zeta(s) A(s) ds/(2 pi i),
 A(s)=sum_p (log p)^2 chi(p) xi(p/K) p^(-s).
Here G*(s)=integral G(u)u^(s-1)du. Move to sigma=.5+eta for small
fixed eta>0. The only pole crossed is at s=2, negligible by the
frequency gap of W just as in SmoothLocalFifth §2. Truncation and
horizontal tails are justified by smooth Mellin decay and RH.
For |Im s| outside [c M,C M] (c small, C large) G*(s) decays faster
than any power of M+|Im s|: in log u the phase derivative is
2 pi M v u+Im s, 1<=|v|<=2. On the retained interval
 |G*(s)| << 1/M,   |zeta(s-1)/zeta(s)| <<_eta M^(1+eta)
by Schwartz localization, the functional equation and RH.

Also |A(s)| <<_eta log^3(2K) there. Indeed on a smooth dyadic block
p comparable to Z, apply the ordinary RH explicit formula to Lambda(n)
times log n, n^(-s) and the scaled cutoffs. Scaling the log by log(2K)
gives bounded smooth seminorms. The pole term is
O_B(log(2K) Z^(1-sigma) M^-B) by parts, the zero terms cost
 O(log(2K) Z^(.5-sigma) sum_gamma (1+|gamma-Im s|)^(-2))
 << log^2(2K)
by unit zero counting. Trivial terms are smaller and removing higher
powers costs O(Z^(.5-sigma)log^2(2K)) by elementary counting.
All blocks are away from the origin since P grows polynomially.
Summing proves the claim. Integration on the retained interval gives
O_eps(sqrt(K) M K^eps) by choosing eta sufficiently small, proving (1).
