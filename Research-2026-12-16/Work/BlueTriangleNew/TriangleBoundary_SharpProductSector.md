# A sharp product sector of the centered Goldbach triangle under RH

Let f(n)=Λ(n)-1, A_f(x)=sum_{1≤n≤x}f(n). Under ordinary RH, uniformly for N≥2 and 1≤P≤N^(5/3),
\[
\boxed{\left|\sum_{\substack{a,b\ge1\\ a+b\le N\\ ab\le P}} f(a)f(b)\right|\ll N\log^2(2N).}
\]
Both cutoffs are the original discrete inequalities. This subtracts an exact region from the hard triangle; it does **not** bound the remaining central region ab>N^(5/3), and does not prove the full triangle. No generalized RH, angle smoothing, radial averaging, or experimental enumeration is used.

## 1. Sharp rectangular product bound, including independent integer cutoffs

For any X1,X2≥1 and Y≥2, under RH,
\[
 \left|\sum_{\substack{a\le X_1,\ b\le X_2\\ab\le Y}}f(a)f(b)\right|\ll_\epsilon Y^{1/2+\epsilon}.
\]
Without changing the summation set, truncate Xi to the integer min(floor(Xi),floor(Y)). Put F(s)=-ζ'(s)/ζ(s)-ζ(s), initially the absolutely convergent Dirichlet series of f for Re s>1. Its two poles at s=1 cancel, so F is holomorphic in Re s>1/2 under RH. On compact fixed horizontal strips strictly to the right of 1/2, RH gives
\[
 |F(\sigma+it)|\ll_{\sigma_*,\kappa}(1+|t|)^\kappa
\]
for each κ>0. Here ζ uses RH implying Lindelöf; the logarithmic derivative on a fixed distance to the right of the critical line is O(log(2+|t|)) by its local zero expansion and Riemann–von Mangoldt. Near s=1 use holomorphy of the combination. For example the standard RH bounds are described in Titchmarsh, The Theory of the Riemann Zeta-function, Chapter XIV (https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf#page=182).

Here are explicit parameters to avoid a truncation at an integer being mistaken for smoothing or for a limiting hypothesis. It suffices to take 0<ε≤1/10. Put σ0=1/2+ε/10, η=ε/10, κ=ε/1000. For integer X≤floor(Y) and Re s in [σ0,2], |Im s|≤Y^4, apply truncated Perron to sum_{n≤X} f(n)n^(-s) using cutoff x=X+1/2, vertical w-line Re w=2 and height U=Y^10 (rounding U up is harmless). The error bound is
\[
 \sum_{n\ge1} |f(n)| n^{-\Re s}(x/n)^2
   \min\{1,(U|\log(x/n)|)^{-1}\}.
\]
The terms with n not in [x/2,2x] are O(x²/U); on this interval half-integer separation gives O(x^(1-Re s)log²(2x)/U). These are O(Y²log²(2Y)/U). Move to Re w=η. No pole is crossed, including the pole of 1/w that lies to the left. The two horizontal integrals are O(Y² U^κ/U) and the new vertical integral is O(Y^η U^κ log(2U)), since |Im s|≤Y^4≤U. Therefore the sharp partial Dirichlet polynomial F_X(s) is O_ε(Y^{ε/4}); the logarithm is absorbed by the spare exponent.

Apply Perron again to the finite Dirichlet series F_X1(s)F_X2(s) on Re s=2, with cutoff y=floor(Y)+1/2 and height T=Y^4. Its coefficients c(n) obey |c(n)|≤d(n)log²(2n)≪_ν n^ν for arbitrary ν>0, without dependence on X1,X2. The analogous far/near error is O_ν(Y²/T+Y^(1+ν)log(2Y)/T) and is negligible (choose ν≤1/10). Move to Re s=σ0. The horizontal integrals are O_ε(Y^(2+ε/2)/T), and the vertical integral is O_ε(Y^(σ0+ε/2)log(2Y))≪_ε Y^(1/2+ε). Both half-integer edges give exactly the specified integer inequalities; all analytic errors are estimates for these exact sums.

## 2. Outer corner cut off by the actual a+b≤N

Take X1=X2=N, Y=P in Section 1. For P<2 handle bounded coefficients directly. Taking ε=1/20 bounds the rectangle-product sum by O(N^(11/12)). For sufficiently large N, P≤N^(5/3)<N²/4, so a=b cannot contribute to its excess a+b>N. By symmetry double the part with a<b and a+b>N. In that part b>N/2 and a≤N/2. Put M=P/N and
\[
 r=(N-\sqrt{N^2-4P})/2.
\]
Because b>N-a, a(N-a)<P; the increasing lower branch on 0≤a≤N/2 gives a<r. Also r≤2M and r−M=r²/N≤4M²/N=O(N^(1/3)). Split at a≤M versus a>M, with all bounds interpreted as real inequalities on integers.

* For a≤M, ab≤P holds automatically for b≤N. So the piece is the complete hard notch N−a<b≤N. Swap the finite sums:
\[
 \sum_{N-\lfloor M\rfloor<b\le N}f(b)
   \{A_f(\lfloor M\rfloor)-A_f(N-b)\}.
\]
The bracket is O(sqrt(M)log²(2N)) by the RH prime number theorem (if M<1 the sum is empty). The absolute sum of f(b) is O(N^(2/3)): enlarge to an interval adjacent to N of that length up to a fixed constant, use Brun–Titchmarsh for primes and the Chebyshev bound for prime powers. Hence this part is O(Nlog²(2N)).
* For M<a<r, put all first coordinates in an interval of length C N^(1/3), with endpoint O(N^(2/3)), and all second coordinates in an interval of length C N^(2/3) ending at N. Taking C fixed large enough works even if r−M<1. On each enlarged window the absolute f-mass is O(its length). Indeed |f|≤1+Λ; the prime contribution is O(H log(2N)/log(2H))=O(H) by Brun–Titchmarsh for these fixed-power lengths. First-coordinate prime powers cost O(sqrt(N^(2/3)))=O(N^(1/3)), and second-coordinate prime powers cost O(sqrt N)=O(N^(2/3)); globally sum_{p^k≤X,k≥2}log p≪sqrt X by Chebyshev (k=2 directly, higher k contribute O(X^(1/3)log(2X))). So the thin outer corner is O(N) in absolute value.

Subtract the doubled outer piece from the exact rectangular product bound. This proves the claimed estimate uniformly in P. All finite, small-N exceptions are absorbed into the implied constant.

## 3. Exact remaining question

One may now take P=N^(5/3) and write the original hard sum as its remaining exact sector ab>N^(5/3) plus O(Nlog²(2N)). The proof does not control that sector or any individual Goldbach coefficient on a single fixed a+b. The exponents 2/3 and 1/3 are constraints of this particular hard-corner subtraction, not an impossibility result for other decompositions.

