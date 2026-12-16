# Complex resolvent: no small-denominator layer

Paper lemma for SharpHalfResolvent. Let L=log A, ell(n)=log(n)/L,
D f(n)=ell(n) f(n), lambda=Lambda/L, and * be Dirichlet convolution.
For real c0 and positive Delta set c=c0+i Delta. Then for ANY
arithmetic function f and r=(D-c)f+lambda*f one has
 f(n)=sum_{mv=n} r(v) C_{x,Delta}(m),       x=ell(v)-c0,
 C_{x,Delta}(m)=sum_{b|m} mu(b)/(x+ell(m/b)-i Delta).               (1)
There is no half-line restriction on x. This follows from
(D-c)(1*f)=1*r by pointwise division, followed by convolution
with mu. If f vanishes through A^c0, then so does r and only x>0
contributes. The truncation is a choice, not needed for inversion.

## 1. One local scale

Direct integration gives
  Delta C_{x,Delta}(m)
   =i integral_{0}^infty exp(-t) exp(-i t x/Delta)
        prod_{p^j || m}
        (exp(-i t j ell(p)/Delta)-exp(-i t(j-1)ell(p)/Delta)) dt.  (2)
The sign follows from i/(1+i y)=1/(y-i). Hence for each fixed t
the arithmetic part is bounded by
               prod_{p|m} min(2,t ell(p)/Delta).
If 1/L<=Delta<=1 and m<=A^(B Delta) for fixed B, the squared
harmonic mass with any fixed divisor weight tau_k(m)^b is
 O_{k,b,B}((2+t)^C) for a fixed exponent C. Indeed at primes
<=A^(Delta/(1+t)) sum the degree-one bound O(t^2 ell(p)^2/Delta^2)
divided by p via Chebyshev; over larger primes up to A^(B Delta)
the reciprocal prime sum is O_B(1+log(2+t)) by Mertens, also if
the lower endpoint is below 2. The degrees >=2 are summable by
polynomial growth of the divisor function at prime powers.
This remains true after any fixed number of scaled derivatives
(Delta partial_x)^j by integrating t^j against exp(-t).
In particular, uniformly in x including zero,
 sum_{m<=A^(B Delta)} tau_k(m)^b
       |(Delta partial_x)^j Delta C_{x,Delta}(m)|^2/m <<_{k,b,B,j} 1.
The statement for a product of a fixed number of such local
Dirichlet polynomials, allowing repetitions, follows by Cauchy on
factorizations with divisor weight and submultiplicativity. No
x/Delta loss appears. One should use (2) to retain separated
arithmetic coefficients when x varies with v. The formula itself
does not give a constant bound on m<=A^w when w/Delta is unbounded.

For example f=Z 1_{ell>c0}, Z=M*1 of SharpHalfResolvent, gives
 r(v)=(D-c)Z(v)+(lambda*Z)(v)
        -sum_{q|v,ell(q)>=x} lambda(q) Z(v/q)        (x>0).
On the shallow plateau the first two terms have divisor coefficient
     (x-ell(d)-i Delta) mu(d).
If the original n lies in (A^c0,A^(c0+B Delta)], every m in (1)
lies in the admitted range and x<=B Delta. For the part ell(d)<=
C Delta the scaled coefficient after (2) is bounded with all fixed
scaled derivatives. There is no gain proportional to x-ell(d)
at its zero; choose the geometric separation first. If c0 exceeds
a direct partner's log size by Delta/4 and ell(d)<=Delta/8, then
the actual free length exponent ell(v/d) exceeds the partner's by
Delta/8. This is sufficient for local dualization with a much smaller
fixed multiple of Delta as the short divisor cutoff.

## 2. An alternative exact projection with nested thresholds

There is another identity that allows repeated smooth cuts on a
single slot without accumulating arithmetic factors. Let M(1)=1,
Z=M*1, and M^(-1) its formal Dirichlet inverse. For any bounded
mask theta write
       P_theta F = M * [theta . (M^(-1)*F)]
where the dot denotes pointwise multiplication of sequences. Then
 P_theta Z=M*theta, P_1 F=F, P_theta P_phi F=P_(theta phi) F.
These are just associativity and inverse convolution, and do not
require convergence. Explicitly
 P_theta F(n)=sum_{b|n} F(n/b)
               sum_{d|b} M(d) M^(-1)(b/d) theta(n/d).             (3)
Thus if theta(u) vanishes above A^c0, the retained F argument is
also at most A^c0. For ell(b)<=gamma in the plateau, the inner
coefficient is simply sum_{d|b} mu(d) theta(n/d), since
M^(-1)(b/d)=1. If theta(n/d) is a scaled smooth cutoff at
ell(d)=O(Delta) and is tested only on ell(b)<=B Delta, Fourier
inversion as in VaughanThinEnergy gives the same local bound as
above, including for a constant plus a smooth mask. For a one-sided
step, use a compact smooth extension on the fixed normalized
interval on which d is evaluated.

The composition rule holds for fixed masks acting on the whole
slot. If other restrictions have been imposed on the intermediate
argument in (3), cancellation of the intervening M^(-1)*M is no
longer automatic. In particular changing a threshold according to
the already expanded divisor requires its own justification.
These identities alone do not bound the full five-slot problem.
