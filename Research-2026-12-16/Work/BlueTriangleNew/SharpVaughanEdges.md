# Sharp external corners and internal Vaughan thresholds

Write z=Lambda-1 on positive integers, A(k)=sum_{1<=n<=k}z(n),
E(X)=max_{0<=k<=X}|A(k)|, and B(x,y)=sum_{a+b<=N; a,b>=1}x(a)y(b).
Every formula below retains the inclusive endpoint. All order estimates
are on paper; BlueSharpTail.lean proves the finite claims noted below.

## 1. Two different meanings of a,b>U

Removing the outer inputs a<=U or b<=U, let s=z 1_{n<=U}.
Inclusion-exclusion gives
    B(z,z)-B(z-s,z-s)=2 B(s,z)-B(s,s).
Both partial sums inside B(s,*) are bounded by E(N), so the absolute
error is <=3 E(N) sum_{n<=min(N,U)}|z(n)|. This holds without any
relation between N and U, including 2U>N. If 2U<=N the exact error is
    2 sum_{a<=U} z(a) A(N-a) - A(U)^2.
Chebyshev and the ordinary RH prime number theorem therefore give
O(U sqrt(N) log^2(2N)), within budget when U<=sqrt N.
When 2U<=N there is a second useful expansion:
    2 A(N)A(U) - A(U)^2 - 2 sum_{a<=U} z(a) sum_{N-a<b<=N} z(b).
Here the last short-interval term is O(U^2 log(2N)) just by
|z(b)|<=1+log(2N) and Chebyshev. Thus at U=floor(sqrt N) the entire
corner error is O(N log(2N)), with the first two terms even
O(N^(3/4) log^4(2N)) by RH. This improvement costs no short-interval
prime theorem. Lean verifies the first inclusion-exclusion and bound
as outer and edge_bound.

In contrast the internal Type II contribution in BlueExact is
 T(n)=sum_{xrj=n; x>U,r>V} mu(x)Lambda(r)
     =sum_{ab=n;a>U,b>V}mu(a) sum_{r|b,r>V}Lambda(r).
Here the coefficients are NOT z(a)z(b), and the variables multiply.
Take I=mu_{<=U}*log-mu_{<=U}*Lambda_{<=V}*1-1+Lambda_{<=V},
using Dirichlet convolution and the constant sequence 1. The correction
+Lambda_{<=V} is essential for the sharp problem. Then z=I+T.
Let L=(U+1)(V+1). Exact expansion and symmetry give
 B(z,z)-B(I,I)=2 B(T,z)-B(T,T)
 =2 sum_{xrj<=N;x>U,r>V}mu(x)Lambda(r) A(N-xrj)
   - sum_{xrj+x'r'j'<=N; x,x'>U,r,r'>V}
       mu(x)mu(x')Lambda(r)Lambda(r').
The second sum is over ordered triples on each side, not just a diagonal.
T=0 below L; when 2L>N the second sum is identically zero and
 |B(z,z)-B(I,I)|<=2 E(N-L) sum_{n<=N}|T(n)|,
with truncated natural subtraction in E. At 2L=N the square term is
T(L)^2, so the strict inequality matters. Lean verifies tail_support,
square_zero, sharp_cross and tail_error, using the existing exact
Vaughan coefficients.

## 2. A sharp edge range for the actual mixed terms

Take 1<=D<=N^(3/10), U=V=floor(sqrt N-D). For sufficiently large N,
2L>N; hence j=1 in the first sum. Every admissible x,r lies between
sqrt N-D and N/(sqrt N-D) <= sqrt N+2D. Also N-L<=2 sqrt(N) D.
For D>=N^(1/4), the total Lambda-weight in this interval is O(D):
the Brun-Titchmarsh inequality at modulus 1 gives O(D/log D) primes,
each weighted O(log N), and the total contribution from higher powers
is O(N^(1/4)) by Chebyshev up to sqrt N+2D. For D<N^(1/4) simply use
O(D log(2N)). Thus RH gives, uniformly for the displayed choices,
 |B(z,z)-B(I,I)| <= 2 sum |T(n)| E(N-L)
       << N^(1/4) D^(5/2) log^2(2N)   when D>=N^(1/4),
and the same with one extra logarithm otherwise. All these errors are
O(N log^2(2N)), with a power saving when D<=N^(3/10-epsilon).
The auxiliary sieve for the endpoint D=N^(3/10) can also be replaced
by elementary Selberg upper sieve on the single progression as in
PrimeSlopeCluster section 1 (r=1), noting that each target prime is
larger than D^.05.

This does NOT estimate B(I,I) in this range. Here UV is comparable
to N and the small-product hypothesis used by DirectVaughan or
AllShellMixed is absent. Conversely the smooth bounds for small UV
do not remove the interior Type II square in that regime. No complete
RH triangle theorem is asserted.

## 3. Log-free outer cut at the square root

One may use the same one-dimensional sieve used in section 2 to sharpen
the outer estimate. Uniformly for sqrt(N)<=U<=N/2 the whole interval
(N-U,N] has Lambda-mass O(U): the prime count is O(U/log U), by
Brun-Titchmarsh, and prime powers of exponent >=2 up to N contribute
O(sqrt N) by Chebyshev and summation over exponents. For U<=sqrt N
embed the terminal interval into (N-ceil(sqrt N),N]. Consequently the
terminal double sum in section 1 is O(U max(U,sqrt N)). The first
two terms cost O((sqrt(NU)+U)log^4(2N)) by RH. In particular for
U=floor(sqrt N) the entire sharp outer deletion costs O(N), and for
U<=sqrt N log(2N) it stays in O(N log^2(2N)). This is an exterior
cut of the ORIGINAL variables; it is not a larger internal Type II bound.
