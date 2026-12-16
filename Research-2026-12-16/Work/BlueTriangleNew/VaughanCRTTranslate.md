# Composite free factors and short translates: 1/33 instead of 1/45

Paper continuation of VaughanPastProduct. The conclusion there for
the SAME VaughanTrueFrame matrix, at every s, holds with
                    delta<=h<=1/33-delta.
In particular, with sufficiently small fixed positive a,eta depending
on delta, all entries with Y Z>=K^(1-eta) together are power saving.
This uses the amplification proof of SharpArithmeticTranslate and
SharpJointProducts, not an assertion that arbitrary composite moduli
satisfy a prime-modulus Weil bound. It does not settle the larger
prime-product region. No Lean verification of the analytic argument.

## 1. Reductions

Use VaughanPastProduct sections 2-5 unchanged for t=log_K(S/R)>h+beta:
their proof requires only R>>K^(delta/2), h<.30 and t>h+beta.
Here beta>0 is small in terms of delta. In the remaining branch
t<=h+beta, R<=S, discard all boxes with R S<K^(1-4a-epsilon) as
in section 1 of that paper. Thus both prime-power variables have size
at least K^.45 for small parameters. A higher power on the smaller
side is negligible as there. A higher power on the larger side costs
the same argument with an extra ratio S/R at most K^(h+beta):
explicitly per d,e,n the cost is
 K^(1+epsilon) S^(-1/2) (S/R+|n|)
by reversing the progression count. This remains power saving after
summing over d,e<=U and |n|<<K^(4a+eta+epsilon).
Coincident aliases are already controlled by VaughanTrueProduct.
For equal primes p=q, the nonzero alias determinant is divisible by
p, too large for the retained determinant range. Thus we now need
only the total signed expression on distinct primes p~R, q~S.

## 2. Exact physical lattice at d,e

Fix d,e<=U. Write g=gcd(d,e), D=d/g, E=e/g. Then (Dp,Eq)=1
since both primes exceed U and p!=q. Write W for the transform
integral phi(m)e(mv)dm and b_p,b'_q for the two physical masks as
in VaughanTrueProduct. For the sum over free multiples dp i, eq j
write dp i+eq j=g r. The first multiplier obeys
 i = r inverse(Dp) mod E q.
Poisson in that class has prefactor K g/(d e p q) and gives
 sum_r W((g r-K)/H) sum_k Fhat_r(K g k/(d e p q))
                            e(k r inverse(Dp)/(E q)),
where F_r(x)=b_p(x)b'_q(g r/K-x); prime log and Mobius weights
are external. The k=0 term is rapidly small after summing over r:
Taylor-expand the slowly varying integral Fhat_r(0) at gr=K to
arbitrary order, with remainder O_A((|gr-K|/K)^A). All polynomial
moments vanish by Poisson, since the transform of W vanishes near
zero and H/g grows by a fixed power. The remainder is negligible.

Set N=floor(K/g), r=N+u. Retain |u|<<1+(H/g) K^epsilon and
 0<|k|<< K^epsilon d e R S/(g K).
The tails are rapidly small by smoothness. If the latter maximum
is too small there is nothing to bound. By reciprocity, modulo 1,
 k r inverse(Dp)/(Eq)
     = k r/(D E p q) - k r inverse(Eq)/(D p).
The real first phase has size O(K^epsilon) and its derivatives in
scaled p,q have the same bound. The second splits by CRT into
 -k r inverse(D E q)/p - k r inverse(p E q)/D.
For D=1 omit the last term. Otherwise separate p,q into unit
classes modulo D, at cost at most D^2. The second summand then
depends only on k,u and the fixed classes. No factor from d,e
is left in the phase modulo p once m=D E q is used as new index.

## 3. Amplification check

Expand the smooth amplitude on the scaled p,q box, including the real
phase and reciprocal prefactor after extracting K g/(d e R S).
The summed mode cost is O(K^(C epsilon)) for an absolute fixed C:
take a fixed number of derivatives, noting the bounded scaled
derivatives of the physical masks and the Schwartz tail in k.
The modes produce independent coefficients in p,m, and the remaining
coefficient may depend arbitrarily on k,u. The m weights are supported
on multiples of D E with q=m/(D E) prime in its prescribed class.
They are bounded after extracting log factors; no density benefit
from this sparse support is assumed. Distinctness is exactly (p,m)=1.
Thus the required estimate is for
 sum_{m~X} beta_m sum_{p~A prime,(p,m)=1} alpha_p
         sum_{k,u} v_{k,u} e(-k(N+u) inverse(m)/p),
 A=R,  X=D E S,    A X / (K/g) = d e R S/(g K).
The equality on the right is essential for the reciprocal
variation condition in SharpArithmeticTranslate.

For explicit margins put nu=4a+eta+2epsilon, y=h+3nu,
alpha=log_K A, b=log_K(X/A), z=y+b+tau0, with tau0>0 small
depending on delta. The number of pairs (k,u) is O(K^y).
The amplification proof of SharpArithmeticTranslate uses the
inequality
                  2y+1.5z-b < alpha/4.                                (2)
In the limit of small beta,nu,tau0, the left side is at most 4h,
and the right side at least (1-h)/8. Thus h<1/33 with fixed margin
suffices, since b<=h+beta+4a and alpha>=(1-4a-epsilon-h-beta)/2.

For clarity the integer-translate hypotheses are stable here.
The amplifier length is K^z, larger than both |k| and the u interval
with fixed margins. Primes dividing any N+u can be removed at negligible
relative cost. All k(N+u) are distinct by rounding after division by N
since |ku|=o(N). In the paired recovery of SharpJointProducts,
|ku| K^z=o(N) as well; after rounding one recovers k1 l1-k2 l2
and hence both k's for the two distinct amplifier primes l1,l2.
The remaining step in u is at least an amplifier prime. These hold
uniformly since N>=K^(1-2a)/2 and the powers are bounded away from
one. The complementary divisor length K^z A/X=o(A), and the real
variation bound involving N max|k|/(A X) is O(K^epsilon) by section 2.
The equal-amplifier proof for arbitrary m and unequal-amplifier proof
therefore give a saving K^(-c0) over A X with c0 bounded away from
zero at small beta,nu,tau0 chosen in order (fix tau0 before taking
a,eta,epsilon arbitrarily small). All appearances of K^epsilon
here cost only a fixed multiple in the exponent. The signs of k
are handled separately.

Restoring the factor K g/(de R S) turns A X into K/g. The cost
of summing the at most U^2 pairs d,e and at most D^2 classes is
at most K^(8a), absorbed by taking a sufficiently small relative to
the fixed margin. The logarithmic box sums are harmless.
This proves the claimed extension without changing the cofactor
weights or choosing a different s for different products.
