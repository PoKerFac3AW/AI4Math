# Closing the upper dyadic layers X / log^2 X <= T <= X

Status: paper proof for real zeros under ordinary RH, not a
formalization or a novelty claim. This note uses positivity only where
the full arithmetic cost can still fit the target; it does not apply
the same absolute estimate throughout the transition region.

Use L=log(2X), X large and dyadic. Let Q(X,T) be the full gap sum
over the ordered, multiplicity-counted zeros T<gamma<=2T with weight
(1-|d|)_+ cos(d log X), d=gamma-gamma'. Let D(X,T) be the local
spectral energy in section 2 of DyadicPairTriangle.md. Then

 sum_{X/L^2 <= T <= X, dyadic} D(X,T) / T << L^2,                   (1a)
 sum_{X/L^(2-eps) <= T <= X, dyadic} Q(X,T) / T <<_eps L^2.          (1b)

Here 0<eps<2 is fixed. Both summands are nonnegative. The (1b) range can be removed from
the signed criterion (B) at cost O(L^2), since deleting the very
near pairs costs O(T log T) at each height by BlueRHMicro.pairs.
For (A) the (1a) result holds with Montgomery's cumulative F(X,T).
No claim is made about the rest of (A), (B), or (C).

## 1. A uniform upper sieve with its average

For N>=2 and integral 1<=h<=N put
 b(h)=prod_{p|h, p>2}(1+1/(p-2)).
Then

 sum_{N<=n<2N} Lambda(n)Lambda(n+h) << N b(h),
 sum_{1<=h<=H} b(h) << H.                                           (2)

For the latter expand the product; the majorizing Euler product is
prod_{p>2}(1+1/(p(p-2)))<infinity. For the former, proper prime powers
in either position cost O(sqrt N log^3(3N))=O(N). For prime pairs run
the following finite Selberg majorant (including no factor at 2).
Take z=N^(1/10), P=product of odd primes <=z, and use only divisors
of P. Write g(p)=1/p if p|h and 2/p otherwise, r(p)=g(p)/(1-g(p)),
extending multiplicatively on squarefree integers. The allowed
residue count for p|n(n+h) is p g(p), so by CRT the number with
d|n(n+h) in our interval is N g(d)+O(d g(d)). Put
 G=sum_{d|P,d<=z} r(d), y_d=mobius(d) r(d)/G for d<=z and zero else.
Define lambda_d g(d)=sum_{d|m|P} mobius(m/d)y_m.
Then lambda_1=1, lambda_d=0 for d>z, |lambda_d|<=1/g(d)<=d.
For both entries prime and N large the square of
sum_{d|P,d|n(n+h)}lambda_d is one; for any other n it is nonnegative.
The quadratic main term divided by N is
 sum_{d,e} lambda_d lambda_e g(lcm(d,e))
 =sum_{a|P} (sum_{a|d|P} lambda_d g(d))^2 / r(a)
 =sum_a y_a^2/r(a)=1/G,
by expanding 1/g(gcd(d,e))=sum_{a|gcd(d,e)}1/r(a). Its total counting
error is O(z^6) even using lcm(d,e)<=z^2 and the crude lambda bound.

For completeness G >> log^2(N)/b(h). Restrict the complete Euler
product to odd primes <=v=z^eta, eta>0 sufficiently small and fixed.
In the probability measure proportional to r(d) on these divisors,
each p is included with probability g(p). Thus E log d <=
2 sum_{p<=v} log(p)/p <= C log v <= (log z)/2 by Chebyshev and
partial summation. At least half the mass is on d<=z. The unrestricted
product is prod (1-g(p))^(-1), bounded below by
 b(h)^(-1) prod_{2<p<=v}(1-1/p)^(-2) >> log^2 v/b(h)
by comparison with the harmonic sum. This proves the asserted prime
pair bound after multiplying by O(log^2(3N)); bounded N is harmless.

## 2. The prime polynomial for X at or above T

Put a_n=Lambda(n) n^(-1/2) min(n/X,X/n), n>=2.
Uniformly for U>=2 and X>=2,

 int_0^U |sum a_n n^(-it)|^2 dt << U log(2X) + X.                   (3)

Indeed majorize the interval by a fixed constant times
(sin(t/(2U))/(t/(2U)))^2 over the real line. Its Fourier transform
is bounded by O(U), supported on |s|<=1/U. The series is absolutely
convergent, so only |log(m/n)|<=1/U remains. The diagonal contributes
O(U L) by Chebyshev (sum Lambda(n)^2 <= log Y sum Lambda(n) for n<=Y)
and geometric summation with the weight min(N/X,X/N)^2.
For m=n+h>n, N<=n<2N, N dyadic, h<=4N/U. Also h<=2N, and if U>=4
the sharper bound h<=4N/U<=N suffices. For 2<=U<4 the whole result
follows from sum a_n << sqrt X by Chebyshev. For U>=4 the upper
off-diagonal contribution of the block is by (2) at most
 C U min(N/X,X/N)^2 N^(-1) sum_{1<=h<=4N/U} N b(h)
 << N min(N/X,X/N)^2.
Sum in N to obtain O(X). This is the full logarithm improvement over
the crude Montgomery-Vaughan remainder O(X log X); it is an upper
bound, not an off-diagonal asymptotic.

## 3. Transfer without discarding a sign in the wrong range

Use Montgomery's exact explicit formula and reduction to the squared
integral at sigma=3/2, (18), (23)-(27), (30)-(31) of
https://public.websites.umich.edu/hlm/paircor1.pdf .
Unlike the subsequent small-X asymptotic, these steps and the
squared error integral O(X) of (31) apply also when X>U. Up to a unit
phase the prime component in (18) is precisely the series in (3).
The log main term and the other error have squared norms
O(U log^2(2U)/X^2) and O(U/X^2); truncating the zero sum costs
O(log^3(2U)). Bounding the squared sum by four times the sum of
squares gives for X/L^2 <= U <= 2X

 F(X,U) << U L + X.                                                  (4)

The Fourier transform of exp(-2|v|) is 4/(4+d^2). Thus the analogous
weighted energy of the shell (T,2T] is at most 2F(X,2T)+2F(X,T).
It directly dominates D(X,T) up to exp(4). To control Q, first observe
that its Fourier weight is sinc^2(v/2)/(2 pi), NOT pointwise bounded
by a multiple of exp(-2|v|). Instead use the reverse spatial Fourier
identity: the cumulative F bound alone does not directly bound Q.
The next paragraph handles this distinction.

First, summing (4) divided by T for both endpoints costs
O(L log L)+O(sum_{T>=X/L^2} X/T)=O(L^2), proving (1a).

For (1b) take H=(eps/2) log L. On |v|<=H, cover by unit intervals
centered at integers k with |k|<=H+1. The proof of (4) applies with
X replaced by X exp(k) (refer to the displayed component bounds, not
the restricted shorthand range in (4)); log(2X exp(k)) is comparable
to L, and X exp(k)>=X/(e L). Thus the sum of these weighted interval
bounds, divided by T, is
 << sum_k (L+X exp(k)/T)/(1+k^2) << L+X L^(eps/2)/T.
For |v|>H use the uniform unit-interval energy bound O(T L^2):
the translated exponential weight is bounded by the absolute sum of
the Lorentzian over shell pairs, O(T L^2) by O(L) ordinates per unit
interval and summable decay. The tail costs O(T L^2/H) per shell.
There are O(log L) layers in (1b), and sum X/T << L^(2-eps),
proving (1b). The eps margin avoids a spurious pointwise domination
of two different Fourier weights. For the sharp triangle one may
use (1a) directly: no eps loss on these layers is required.

