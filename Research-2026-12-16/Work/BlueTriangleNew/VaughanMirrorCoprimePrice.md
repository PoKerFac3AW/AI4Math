# The exact cost of separating the coprimality test in short-register G norms

A limitation of one method, NOT a lower bound for the signed
integral. No RH needed. Write L=log T and use squarefree x<=T^δ,
δ>0 fixed. In the independent short-register norm of
VaughanMirrorCoprime211, coordinate x carries squared weight
1/φ(x) for a unit numerator mask at the residue. Suppose one
wants to separate the arithmetic kernel 1_{(x,x')=1} as a sum
of products f_i(x) g_i(x') and pay the sum of products
  sum_i (sum_x |f_i(x)|²/φ(x))^(1/2)
        (sum_x |g_i(x)|²/φ(x))^(1/2).                            (1)
Even complex phases or arbitrarily many summands cannot lower the
order below L². The elementary upper bound is also O(L²), using
the common-divisor expansion with μ(d), since
sum_x tau(x)/φ(x)<<L². Thus an alternative separation alone cannot
remove the remaining logarithm in the wider 211 example below.
This also applies to integrals of factorizations by the same
argument, or a shared Hilbert-space factorization by basis
expansion and Cauchy.

## 1. A norm-one dual witness

On these finite coordinates put
                M_(x,x')=1_{(x,x')=1}/sqrt(φ(x) φ(x')).
Pair this matrix entry by entry against ANY real matrix of spectral
norm at most one. By Cauchy the modulus is bounded by (1), also
for complex f_i,g_i. We give such a pairing of size >> L².

Take the primes p<=Z=T^(δ/20). On the full set of their squarefree
products (before the size cutoff) M is the tensor product of
      A_p = [1 a; a 0],        a=1/sqrt(p-1).
Use as dual witness the tensor product of
      B_p = [1 2a; 2a -1] / sqrt(1+4a²).
These are real orthogonal matrices. Restrict its rows and columns
to x,x'<=T^δ, extending by zero on the other coordinates of M.
This compression has operator norm at most one. Since the local
entrywise products are all nonnegative, the pairing equals its
uncut value
         prod_{p<=Z} sqrt(1+4/(p-1))  ~_order  (log Z)²
times the probability that both cutoffs hold under the associated
product distribution. The order follows by expanding the logarithm
and the classical prime harmonic estimate. In that distribution
the probability of p|x is 2/(p+3), and likewise for x'. Thus
 E(log x+log x') <= 4 sum_{p<=Z} log p/p <= 4 log Z+O(1)
by the standard Mertens estimate. If either cutoff fails the sum
of logarithms exceeds δ L. Markov therefore retains at least
one half the mass for large T. This proves the claimed lower
bound, with no tail model for the untruncated integers.

## 2. A balanced same-scale obstruction, not just abstract x

Take δ=.0001 on both sides. On the first side let p1 have exponent in
[.141,.1413], on the other in [.1416,.1419]. For each x,p1
allow all primes p2 in [T^(2/7)/(x p1),2T^(2/7)/(x p1)].
All p2 have exponents >.1427 for sufficiently large T.
Explicitly the
first p2 exponents lie between .14431 and .14472 and the
second between .14371 and .14412 up to o(1), giving strict
separation. Take y=x p1 p2. It follows that y~T^(2/7) and
the short-register test (y,y')=1 is exactly (x,x')=1.
One can also keep the two long primes in disjoint, fixed
constant-factor bands about T^(2/7) if desired, so no additional
coprimality condition arises. All denominators then have size
comparable with T^(4/7).

At each x on either side the total squared weight of its fiber,
using unit masks, is
  sum_{p1,p2} 1/φ(x p1 p2)  ~_order  1/(L φ(x)),
by the prime number theorem in doubled intervals and the prime
harmonic sum in a fixed exponent interval. Each representation
is unique. Average any separated factors on the fiber with its
normalized weights. By independence across the two sides,
these averages still represent 1_{(x,x')=1}. Jensen and the
fiber masses show that the original sum of norm products for
the two y-registers is at least a constant times (1)/L, hence
>> L. The direct divisor expansion attains O(L) by the same
fiber bound. This contrasts with the O(1) separation budget in
VaughanMirrorExactScale when BOTH short primes are in moving
doubled intervals.

Conclusion: even a single free short-prime exponent while the
product y stays in one doubled interval can cost a full logarithm
for this particular method. Any solution by this route must
exploit additional structure beyond separating coprimality and
applying the individual G norm estimates. In particular the
argument says nothing against a joint signed estimate with real
arithmetic phases, or against gaining more in the analytic step.
