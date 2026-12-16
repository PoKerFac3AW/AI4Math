# A strict contraction of all equal dilations for the balanced signed form

Paper theorem, unconditional. Use ExactWeightDilation.md. Require
0<=chi<=1, R tending to infinity, V<=R^(.01), and the same
K^delta<=|m|<=V, R V^2<=K^(1-delta), D=8 R V.
For example R=K^(.9), V=K^(.009), delta=.001 works. This is an
initial band only. The profile h may combine all the allowed frequencies,
provided its L1 norm is polynomial as in that note. No further cutoff
hypothesis on the fixed smooth envelope b inside (0,1) is used.

There is a single sequence a_d, the same at every frequency in the
band, satisfying (2)-(3) of that note and, for all large K,
  sum_{2<=d<=D} a_d^2/d < .99 .                                          (4)
In particular if H(X)=B(X,X)/X for the **same** h and b, then
  |H(K)| <= .99 max_{2<=d<=D}|H(K/d)|
       + |sum_{2<=d,e<=D,d!=e} a_d a_e B(K/d,K/e)|/K + O_A(K^(-A)).        (5)
There is no automatic induction in (5): K/d can put the fixed h outside
a smaller input's admissible band. And no estimate of the mixed term is
asserted. At a record relative to these dilations a large H(K) forces
a mixed contribution at least .01 |H(K)| apart from negligible error.

## Arithmetic minimization

Let sigma=1+4/log R, J(r)=r^sigma prod_{p|r}(1-p^(-sigma)),
 G(U)=sum_{r<=U} mu(r)^2/J(r).
For r<=R set y_r=mu(r)/(G(R) J(r)). Define real coefficients
 lambda_d=d^sigma sum_{j<=R/d} mu(j) y_{dj},    1<=d<=R.
By inversion sum_{d<=R,r|d} lambda_d/d^sigma=y_r. Thus lambda_1=1;
the coefficients are polynomially bounded since J(r)>=1.
Put z_n=sum_{d|n,d<=R}lambda_d, a_n=chi(n/D) z_n.
Expanding the square and using gcd(d,e)^sigma=sum_{r|d,r|e}J(r)
gives the exact Selberg identity
  sum_{n>=1} z_n^2/n^sigma = zeta(sigma) sum_{r<=R} J(r)y_r^2
                            = zeta(sigma)/G(R).                           (6)

For 0<=u<=1 we have uniformly
  G(R^u)/zeta(sigma)=1-exp(-4u)+o(1).                                      (7)
Indeed assign probability n^(-sigma)/zeta(sigma) to each n>=1.
The radicals have probabilities mu(r)^2/(J(r) zeta(sigma)) by
geometric summation over prime exponents. Integral comparison gives
Pr(n<=R^u)=1-exp(-4u)+O(1/log R), uniformly even up to u=2.
Moreover the expectation of log(n/rad(n)) equals
sum_p (log p) p^(-2sigma)/(1-p^(-sigma))=O(1).
By Markov this log ratio is <=sqrt(log R) except on probability o(1).
Sandwiching Pr(rad(n)<=R^u) between the distribution functions of n
at u and u+1/sqrt(log R), up to the exceptional probability, proves (7).

For primes p=R^x, .5<x<=.9, all j<=R/p are prime to p. Hence
 z_p=1-p^sigma/(p^sigma-1) G(R/p)/G(R)
     =(exp(4x)-1)/(exp(4)-1)+o(1)                                        (8)
uniformly, by (7). These values provide a strict improvement over
crude Rankin truncation.

## Saving from already counted primes

As z_1=1, (6) implies
 sum_{2<=d<=D} a_d^2/d
 <= D^(sigma-1)(zeta(sigma)/G(R)-1)
      - sum_{R^.5<p<=R^.9} (z_p^2/p)((D/p)^(sigma-1)-1).
The first term is at most exp(.04)/(1-exp(-4))+o(1)<1.061 for all
large R. In the second use D>=R and (8). Its limiting lower bound
on each subinterval a<x<=b of [.5,.9] is at least
 (1-exp(-4a))^2 min_{u=a,b}[exp(-4(1-u))(1-exp(-4(1-u)))] log(b/a).
Indeed the pointwise product equals this integrand with x in place
of a,u and an extra factor (1-exp(-4))^(-2)>=1 in the lower bound;
the endpoint minimum follows by concavity of v(1-v), and the harmonic
prime mass tends to log(b/a) by Mertens. On (.5,.65] the displayed
constant exceeds .022 and on (.65,.9] it exceeds .051. Their sum
exceeds .073, giving (4) with room. Applying ExactWeightDilation (3)
and taking absolute values only on the equal-dilation terms proves (5).

This controls an entire family of common rescalings, not the total
number or the individual sizes of the off-diagonal terms. In particular,
the latter refer to d n+e n'=K with independent d,e and should not be
identified with a different coprimality-restricted convolution.
