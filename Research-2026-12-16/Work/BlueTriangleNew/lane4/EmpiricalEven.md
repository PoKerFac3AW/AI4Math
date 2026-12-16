# One unsmoothed empirical prime-pair discrepancy for the full triangle

Paper theorem. Ordinary RH only. No claim that the remaining signed
estimate is proved. This argument is independent of all choices of
frequency band, smoothing, prime-label cut, and wheel in the earlier
notes. It concerns the actual von Mangoldt function, not a perturbation.

## Statement

For an integer N>=4 let
  Q_N(z)=sum_{u,v>=1,u+v<=N} z(u)z(v),
  theta(n)=1_{n prime} log n,   Theta(x)=sum_{n<=x} theta(n),
  G(r)=sum_{p+q=r} log p log q
with ordered primes, including p=q. Write
  C2=product_{p>2 prime} (1-1/(p-1)^2),
  S(r)=2 C2 1_{2|r} product_{p>2 prime,p|r} (p-1)/(p-2).
This is the binary singular series, normalized to have mean ONE ON
ALL integers, not mean one on the evens. Then under ordinary RH

  Q_N(Lambda-1)
    = sum_{4<=r<=N, 2|r} [G(r)-S(r) Theta(r-1)^2/(r-1)]
        + O(N log(2N)).                                                (1)

Thus the target O(N log^2 N) estimate is equivalent to that same bound
for a SINGLE signed prefix on the right. The comparison uses the
observed prime mass, not the heuristic value r-1. There is no implicit
short-shift parameter and no exceptional set in N. Taking absolute
values term by term would be an extra condition. Merely substituting
the conjectural Hardy-Littlewood main term for G does not prove (1)
or bound its residual.

## 1. Removing prime powers without losing the full log-square budget

Put E(x)=Theta(x)-x and B=Lambda-theta, both on their natural domains.
Chebyshev gives sum_{n<=x} B(n)<<sqrt(x): the squares cost O(sqrt x)
and higher powers O(x^(1/3) log(2x)). Ordinary RH gives
 E(x)<<sqrt(x)log^2(2x) for x>=1,  integral_0^X E(x)^2 dx << X^2
for X>=2, by subtracting the same higher powers from psi and summing
dyadic intervals. For the two input estimates on psi see (1) of
Brent, Platt and Trudgian, Journal of Number Theory 238 (2022), p.741,
https://maths-people.anu.edu.au/~brent/pd/rpb274-final.pdf .
No corresponding mean square in arithmetic progressions is used.

Exactly,
 Q_N(Lambda-1)=Q_N(theta-1)+2 sum_{n<=N} B(n) E(N-n)+Q_N(B).
Here Q_N(B)<<N by nonnegativity. The sum over powers of order >=3
costs O(N^(5/6)log^3(2N)). For squares p^2<=N, let x_p=N-p^2.
The intervals [x_p,x_p+p] lie inside [0,N] and have disjoint
interiors, since consecutive integer squares are separated by 2p+1.
For any x there, |E(x)-E(x_p)|<<p log(2N) by counting integers.
Replacing E(x_p) by its average on that interval therefore costs
 << log(2N) sum_{p<=sqrt N} p log p << N log(2N).
The weighted integral averages themselves have total absolute value
 << (sum_{p<=sqrt N} log^2(p)/p)^(1/2) (integral_0^N E(x)^2 dx)^(1/2)
 << N log(2N)
by one Cauchy inequality on the disjoint intervals and partial summation
of Chebyshev's upper bound. This also covers x_p=0. Hence the entire
prime-power correction is O(N log(2N)).

## 2. Full-integer average of the model

Set b(d)=product_{p|d}1/(p-2) for odd squarefree d (b(1)=1), zero
otherwise. Then S(r)=2 C2 sum_{2d|r} b(d) and
 C2 sum_{d>=1} b(d)/d=1
by the absolutely convergent Euler product. Also sum_{d<=x} b(d)
<<log(2x). To see the latter, on odd squarefree d one has
 d b(d)=product_{p|d} (1+2/(p-2)).
Expand into a nonnegative sum over e|d with weight
z(e)=product_{p|e} 2/(p-2) on odd squarefree e, zero otherwise.
The harmonic sum over multiples of e costs O(log(2x)/e), and
sum_e z(e)/e converges. By partial summation the tail sum_{d>x}
b(d)/d is O(log(2x)/x). Consequently for integer x>=2,
 sum_{1<=r<=x} S(r)=2 C2 sum_{d<=x/2} b(d) floor(x/(2d))
                  =x+O(log(2x)).
Also 0<=S(r)<<log(2r) individually by the same b sum.

## 3. Cancellation of the empirical correction

Put t=r-1. Opening the centered convolution exactly yields
 Q_N(theta-1)=sum_{r=2}^N [G(r)-t-2E(t)].
For every r>=2,
 S(r) Theta(t)^2/t = S(r)[t+2E(t)] + S(r)E(t)^2/t.
The difference involving S(r)-1 against t+2E(t) sums to O(N log(2N)):
use Section 2 by partial summation on ALL r=2,...,N, since
t+2E(t)=2Theta(t)-t has total variation O(N) on this range and
endpoint size O(N). For the quadratic term, on each [j,j+1)
we have E(x)=E(j)-(x-j), giving sum_{j<=X} E(j)^2 << X^2 by
the integral estimate. Hence sum_{1<=j<N} E(j)^2/j << N by dyadic
summation. Multiplying by the uniform O(log(2N)) bound on S proves
that the quadratic contribution is O(N log(2N)) too.

Only now discard odd r: their singular series vanishes, and each odd
Goldbach representation has one summand 2, so their total G mass is
O(N) by Chebyshev. The term r=2 is zero on the empirical side since
Theta(1)=G(2)=0. This includes the r=3 boundary and proves (1).
If desired one can also remove p=q from G at O(N log(2N)) by
Chebyshev. The empirical comparison can exclude primes p|r in
Theta(r-1) at the same cost, since the omitted mass is at most log r,
Theta(r-1)<<r-1 and sum_{r<=N} S(r)<<N. None of these operations
estimates the signed residual in (1).

