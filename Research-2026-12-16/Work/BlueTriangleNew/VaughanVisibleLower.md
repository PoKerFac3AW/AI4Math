# Visible band lower bound in the physical norm

Continue VaughanVisibleBand. Suppose in addition that
  Y<=K^(1/2-xi), U1^2<=H K^(-xi), J0<=J<=D=log(U1/U0),
for a sufficiently large absolute constant J0. For any nonzero fixed
smooth interior profile,
                 E(c) asymp E(I) asymp K J^2 / L.                       (1)
This is a bound on the actual physical first term, not the signed mixed
product or the full Type II energy. It shows that improving (2) there
by merely shrinking this first-term norm is not an option in this range.

## 1. Many large reduced coefficients

Let S(W)=sum_{k<=W} mu(k) log(W/k)/k and m(W)=sum_{k<=W} mu(k)/k.
Both are uniformly bounded by VaughanSharpEnergy section 3. On any
sufficiently long fixed interval of t>=1 the function S(exp(t))
is bounded below by an absolute positive constant on a subinterval
of fixed positive length. Here are elementary details.

Write H_n for harmonic numbers and gamma0 for Euler's constant.
The inequalities log(n+1/2)<=H_n-gamma0<=log n+1/(2n) follow by
bounding the tail harmonic sum by the midpoint and trapezoidal rules
for 1/x and taking limits. Hence
 |H_floor(x)-log x-gamma0|<=1/(2 floor(x))  for x>=1.
In the identity 1=sum_{k<=W} mu(k) H_floor(W/k)/k, the error from
this approximation is at most
 3/8 + (log 2)/2 + O(1/W),
using floor(W/k)>=(2/3)W/k for k<=W/2 and floor(W/k)=1 otherwise.
Thus S(W)>=c-gamma0 m(W)-O(1/W) for an absolute c>0.
Since the derivative of S(exp(t)) is m(exp(t)) almost everywhere,
its derivative integrates to O(1) on every interval. Integration of
the preceding lower bound, and the bounded Lipschitz constant of
S(exp(t)), prove the assertion.

For any sufficiently small fixed epsilon>0, a positive proportion of
integers l in every interval [X,(1+c1)X] for fixed c1>0 and large X
are squarefree and satisfy sum_{p|l} 1/p <= epsilon. Indeed restrict
first to l coprime to the product of primes up to a fixed P. This
class has density prod_{p<=P}(1-1/p) >> 1/log P by Mertens.
The density lost to p^2|l, p>P is O(1/P)+o(1) by summation up to
sqrt((1+c1)X), and the mean of sum_{p|l,p>P} 1/p is bounded by
O(1/P)+o(1) by direct counting. Choose P sufficiently large and
use Markov. For these l the coprime version of S(W) differs by
O(epsilon) uniformly: convolve mu with the indicator of numbers
supported on primes of l, whose reciprocal sum away from 1 is
prod_{p|l}(1-1/p)^(-1)-1=O(epsilon).

For U1 exp(-J/3)<=l<=U1 exp(-J/6), we have l>U0. Hence
 F_l=mu(l)/(l D) sum_{k<=U1/l,(k,l)=1} mu(k) log(U1/(lk))/k
for squarefree l. Apply the good-subinterval assertion to
t=log(U1/l) in [J/6,J/3], in disjoint intervals of fixed length.
Take epsilon sufficiently small. The good l with |F_l|>>1/(l L)
and sum_{p|l}1/p<=epsilon have total reciprocal mass >>J.

## 2. Energy on separated aliases

For each such l choose primes
  V exp(-J/3)<=p<=V exp(-J/6).
Then b=lp>=H exp(J/3), p>U1, p>>K^xi, and b<=Y. The values of b
are distinct as l,p vary because p>U1>=l. In the prime part of
C_b no other prime can contribute, so C_b(prime)=F_l log p/p.
The sum over these primes of log^2 p/p is >>L J by the prime number
theorem on doubled intervals (enlarge J0 if necessary).
For each b the interval 5b/(4H)<=a<=7b/(4H) contains >>b/H integers
coprime to b. Indeed count first all integers, then remove multiples
of primes of b using at most (7b/(4H)) sum_{q|b,q prime}1/q deletions;
this sum is small by the good-l condition and p large.

By the exact Poisson expansion of VaughanPhysicalEnergy the peaks
have centers Ka/b in [5M/4,7M/4]. All distinct centers, including
those from other fractions, are spaced by >=K/Y^2>=K^(2xi).
Integrate on fixed-radius disjoint neighborhoods of these selected
centers, choosing the radius so that the Fourier transform of the
profile has positive squared integral there. Every other peak has
rapidly small total effect by Schwartz decay, spacing, and polynomial
coefficient bounds. Thus the normalized squared norm of the prime
part is bounded below by a constant times
 K sum_{good l} l |F_l|^2 sum_p log^2 p/p >> K J^2/L.
The nonprime powers are power saving in squared norm by
VaughanVisibleBand, so the reverse triangle inequality proves (1).
This uses fixed K and does not average the center or the shell.
No Lean verification is claimed.
