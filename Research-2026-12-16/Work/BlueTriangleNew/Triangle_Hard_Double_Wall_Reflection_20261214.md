# Hard double-wall reflection calculus for the true centered triangle

2026-12-14. This note treats the actual kernel a+b<=N, ab>T with T=N^(5/3), directly on true Lambda. No smoothing, composite replacement or Lean verification. It proves a reduction modulo O(N log^2 N) under RH and exact structural identities for the remaining kernel; it does not bound the remaining signed prime term.

## 1. Exact words and the small-rank boundary displacement

On the integer domain 1,...,N-1 let K(a,b)=1_(a+b<=N, ab>T). For each s<=N define I_s={a: 1<=a<=s-1, a(s-a)>T}. It is empty if s<=2 sqrt(T); otherwise it is the hard integer interval lying strictly between the quadratic roots. The I_s increase with s, since for each positive a the product a(s-a) is increasing in s. Write R_s f(a)=f(s-a) on integers, extend f by zero off its domain, and K_s=1_(a in I_s) R_s; then K=sum_(s<=N) K_s.

In any finite word of K_s operators, the successive coordinates obey a_j=(-1)^j a+sum_(i<=j)(-1)^(j-i)s_i. Each pulled-back interval constraint remains a single integer interval in a; their intersection J is one interval, possibly empty. Therefore each word is *exactly* f→1_J(a)f((-1)^k a+d) for its net displacement d. With real center coefficients, even word expansions for signed moments have only endpoint factors f(a)f(a+d) on J, not simultaneous primality conditions on interior vertices. Word multiplicities still have to be controlled as signed weights; the identity alone does not provide their cancellation.

A row at a is the hard interval floor(T/a)<b<=N-a if nonempty. For U f(a)=f(a+1) (view f on all integers for the boundary),
K(I-U)f(a)=1_(floor(T/a)<N-a)[f(floor(T/a)+1)-f(N-a+1)].
The first operator on the right depends on only O(sqrt(T)) different input coordinates: split a<=sqrt(T) (few rows) and a>sqrt(T) (floor(T/a)<sqrt(T)). Thus this part has rank O(N^(5/6)); the upper-wall reflected boundary is not a low-rank term. Equivalently on the eligible interval in a, K is an exact restricted plain triangle minus a hyperbolic staircase of rank O(sqrt(T)). This does not control the upper wall; on any macroscopic balanced square inside [1,N-1], the product condition is eventually automatic.

## 2. Exact reflection-even/odd split and physical interval graph

Let R=R_N on 1,...,N-1. Define L_T(a,b)=1_(min(a,b)(N-max(a,b))>T), D_T(a,a)=1_(a(N-a)>T), and A_T(a,b)=sgn(b-a)L_T(a,b). Then
KR+RK=L_T+D_T,    KR-RK=A_T.
For example, KR(a,b) imposes a<=b and a(N-b)>T; RK(a,b) imposes b<=a and b(N-a)>T. The diagonal contributes twice in the sum. The graph L_T is exactly intersection of ordered real intervals (T/(N-a),a], with empty intervals admitted; for a<=b the intersection condition is T/(N-b)<a. It is not automatically a positive operator: an interval-intersection adjacency with its diagonal can have negative eigenvalues.

For f_+=(f+Rf)/2 and f_-=(f-Rf)/2, the exact quadratic decomposition is
<f,Kf> = 1/2 <f_+,(L_T+D_T) f_+> − 1/2 <f_-,(L_T+D_T) f_-> + <f_-, A_T f_+>.
This follows from R commuting with L_T+D_T and anticommuting with A_T, whose adjoint is -A_T. In the unrestricted product limit T=0, L_T is all ones so the pure parity terms are rank-one plus diagonal. The actual product wall retains interval clipping, and even at T=0 the oriented mixed term survives. This is a concrete signed interaction one cannot omit.

## 3. True-prime and odd-coordinate hard reduction

Write f=Lambda-1 and P(n)=log n if n is prime, 0 otherwise, and V=Lambda-P for higher prime powers. Under RH the prime-centered prefix satisfies
sum_(n<=x)(P(n)-1)=O(sqrt(x) log^2(x+2)),
using the RH Chebyshev bound and the elementary higher-power total sum_(n<=x) V(n)<<sqrt(x). For every row of K its sum on P-1 is therefore O(sqrt(N) log^2(N+2)), and sum V(n)<<sqrt(N). Expanding the quadratic form consequently removes both mixed terms with V at cost O(N log^2 N), and the V×V term at cost O(N), uniformly in T. This does not take absolute values of the genuine two-prime centered product.

Now set b(n)=(-1)^(n+1) and h(n)=P(n)-2·1_(n odd) for n>=3; set h(1)=-2 and h(2)=0. For sufficiently large N, every eligible coordinate is greater than 2 since ab>T and a,b<=N. Thus P-1=b+h across the entire hard kernel. The signed sum of b over any hard row has magnitude <=1, and sum_(n<=N)|h(n)|<<N by Chebyshev. Hence mixed b terms cost O(N) and b×b costs O(N). The exact remaining form is entirely odd×odd:
sum_(a+b<=N,ab>N^(5/3)) (Lambda(a)-1)(Lambda(b)-1)
= sum_(same region, a,b odd) (P(a)-2)(P(b)-2) + O(N log^2 N).
In this prime-only formulation words with endpoints of opposite parity contribute zero exactly; restricting each edge to odd arguments leaves only even hard centers. The required unresolved cancellation concerns those same-parity, true prime weighted endpoints. No signed bound for that remaining term is proved here.

## 4. One-sided zero-mass normalization: rigorous reduction to the mixed term

This section uses the established signed product-wall separation for the true f=Lambda-1, not any unproved bound for reflected f under the product wall. Specifically, TriangleGeometry_CentralWallEquivalence_20261214.md gives the exact identity between the central region and the clipped triangle minus its product staircase, with the latter true-weight form O_epsilon(N^(5/6+epsilon)) under RH. Fix epsilon<1/6. Let
r=(N-sqrt(N^2-4T))/2, y=floor(r), I={y+1,...,N-y-1}.
Then I is invariant under a→N-a even if r is an integer, and y=O(N^(2/3)). Write Q(g,h)=sum_(a,b in I,a+b<=N) g(a)h(b), and let M0=sum_(a in I) f(a). The remaining double-wall expression equals Q(f,f)+O_epsilon(N^(5/6+epsilon)).

Put U={b in I:b>N/2}, H=|U| (comparable to N), and phi=1_U/H. This is a hard uniform weight, not a smoothed cutoff. Its mass is 1 and Q(phi,phi)=0 exactly. Put Z=ceil(N/2). For every row a in I the upper endpoint N-a is itself in I; counting b in U exactly, including integer parity, gives
Q(f,phi)=H^(-1) sum_(y<a<=Z) (Z-a)f(a).
The endpoint a=Z carries zero weight, so this formula covers odd and even N alike. Under ordinary RH,
sum_(a<=Z)(Z-a)f(a) = O(Z^(3/2)).
Indeed the once-integrated von Mangoldt explicit formula has main Z^2/2 and zero terms -Z^(rho+1)/(rho(rho+1)), whose absolute sum is O(Z^(3/2)) by RH and Riemann--von Mangoldt counting, plus O(Z). The integer background sum is Z^2/2+O(Z). This formula is continuous in Z (its integer endpoint has zero weight); see for example equation (13) in Sharper bounds for the error in the prime number theorem assuming the Riemann Hypothesis, Journal of Number Theory, https://www.sciencedirect.com/science/article/abs/pii/S0022314X26000090 . The omitted a<=y contributes O(N sqrt(y) log^2(2N)) by Abel summation with the ordinary RH prefix bound. Since y=O(N^(2/3)), this is o(N^(3/2)). Therefore Q(f,phi)=O(sqrt(N)).

Now take c=f-M0 phi on I, with exactly zero total. RH gives |M0|<<sqrt(N) log^2(2N). Since Q(phi,phi)=0,
Q(f,f)=Q(c,c)+2 M0 Q(f,phi)=Q(c,c)+O(N log^2(2N)).
The sign and equality can be checked by expanding Q(c,c) directly. Also ||c||_2^2<<N log(2N): use sum f^2<<N log(2N) by Chebyshev and Lambda^2<=Lambda log(2N), and M0^2||phi||_2^2<<log^4(2N)=O(N log(2N)).

For the clipped plain triangle on reflection-invariant I, the exact section 2 identity with T=0 has rank-one L_0 and D_0=identity. With c_±=(c±R_N c)/2, both components have zero total, so the rank-one parts vanish exactly. The residual pure diagonal is (||c_+||_2^2-||c_-||_2^2)/2=O(N log(2N)). Thus, with A(a,b)=sgn(b-a) on I, the central expression is
<c_-, A c_+> + O(N log^2(2N)).
The mixed term is a signed ordered sum over a<b in I. No assertion of positivity for L_T or improved pointwise RH prefix estimates is required. In particular the naive pure-term estimate would have faced the square of the RH prefix O(N log^4 N), but the unilateral normalization genuinely removes that square with no quadratic self-cost. Bounding this single remaining mixed term by O(N log^2 N) would solve the central target; no such estimate is proved here.
