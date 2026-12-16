# Exact central two-wall minors and controlled mixed product-wall transfer

Paper-level. Ordinary RH where used. This does not bound the central signed additive wall or prove the centered Goldbach triangle.

Set T=N^(5/3), m=N-1, H(i,j)=1_{i+j<=N, ij>T}, a_i=Lambda(i)-1. Each row interval I(x)=(T/x,N-x] intersect Z, interpreted as empty when endpoints cross, has both endpoints decreasing as x increases. For i<j,k<l, if H(i,k)H(j,l)=1 then all four entries equal 1. Hence minors are always 0 or -1, and
-det H_(i,j),(k,l) = H(i,l)H(j,k) [1_{ik<=T} + 1_{j+l>N} - 1_{ik<=T,j+l>N}].
Indeed when both off-diagonals are present, the northwest can fail only on the product wall, and the southeast only on the additive wall. Both failures count once. Thus a single exact rank-two exterior identity is obtained with product-wall, additive-wall, and overlap labels; they cannot be added as disjoint pieces.

Let B=1^TH1, C=a^TH1; then B a^THa-C² is the negative of the above union indicator summed against (a_i-a_j)(a_k-a_l). B is comparable to N² for large N, by e.g. the square [N/4,N/3]^2 well inside the central region. Define f(x)=(N-x-T/x)_+ and w(i)=#I(i). Then w=f+O(1), and f is supported between its roots r_- comparable to T/N and r_+ comparable to N. Since sum |a_i|<<N, replacement in C costs O(N). The integrated RH prefix A1(x)=sum_{n<=x}(x-n)a_n is O(x^(3/2)) by absolute zero-coefficient summability. Integrating against f'' inside the support gives O(T/sqrt(r_-))=O(N^(4/3)); the endpoint derivative jumps contribute O(N^(4/3)+N^(3/2)). Hence C=O(N^(3/2)) and C²/B=O(N).

## Exact factorization of the product-wall term
Write E(i)=sum_{k in I(i)}a_k, with E=0 for empty rows. At ik<=T, the off-diagonals H(i,l)=H(j,k)=1 already force j>i, l>k. Product-wall sum factorizes exactly as
sum_{ik<=T} [w(k)a_i-E(k)] [w(i)a_k-E(i)].
So it is a separably weighted small-product quadratic Q= sum_{ik<=T}w(i)w(k)a_i a_k, a pure E×E term, and a mixed transfer -2sum_i a_i E(i)V(i), V(i)=sum_{k<=T/i}w(k).

The pure term is O(N³): sum_i |E(i)|<<N^(3/2). For A(N-i) use the RH prefix L² over [1,N]. For A(floor(T/i)), i<=sqrt(T) has bounded preimage multiplicity; for i>sqrt(T), each dyadic argument y≈Y>=T/N has multiplicity O(T/Y²) and sum_{y≈Y}|A(y)|<<Y^(3/2), giving geometric total O(T/sqrt(T/N))=O(N^(4/3)) there. Floors or the removal of empty rows do not affect the bound.

## The mixed transfer is O(N³ log²N)
Replace V(i) by its smooth analogue W(x)=integral_{0}^{T/x} f(t)dt. The absolute error is O(N), since f is nonnegative unimodal of size O(N), rectangle sums differ by O(N), and the floor errors sum to O(N). Since |a_i|<<log N, this costs O(N^(5/2)log N) by the previous bound. In an x-block x≈P the estimates W<=O(NT/P), |W'|<<NT/P² hold.

We record the analytic inputs explicitly. For y≈Y>=2, A(y)=psi(y)-floor(y) agrees almost everywhere with -sum_rho y^rho/rho+O(1) under RH. Split into low |gamma|<=Z and high |gamma|>Z, Z>=2. On any fixed-length logarithmic interval, the squared L² norm of the high series after factoring sqrt(y) is O(log²(2Z)/Z). For the derivative of the low series in y, after multiplying by sqrt(y), it is O(Z log²(2Z)). Indeed use a compact smooth larger interval cutoff in log y; pairwise unit-height bins have decaying Fourier kernel, bounded via Schur, while their l¹ masses are O(log(2+k)/(1+k)) for original coefficients and O(log(2+k)) for differentiated coefficients. Tail convergence in L² and identification almost everywhere follow from the explicit formula. The pointwise low series is O(sqrt(Y)log²(2Z)). Also RH gives ||A||_L²(x≈P)<<P and A(x)<<sqrt(x)log²(2x).

Between active endpoints r_- and r_+, E(i)=A(N-i)-A(floor(T/i)). In dyadic x≈P, compare the discrete sum to the integral against a step function equal to a_i for x in [i,i+1). Its primitive differs from A(x) by O(log N), and inherits both RH prefix estimates. Replacing A(T/i) by A(T/x) on each such interval costs O((1+T/P²)log N) pointwise by the trivial pointwise Mangoldt bound; replacing A(N-i) costs O(log N). With sum_{i≈P}|a_i|<<P and the W derivative bound, these changes and boundary pieces cost at most O((P+Y)log N * NT/P) per product-argument block (Y=T/P), and O(P log N * NT/P) for the additive argument, plus smaller W interpolation or isolated endpoint costs. Over dyadic P>=r_- this is O(N³log²N): the Y/P contribution is geometric and the constant P/P contribution costs at most O(log N).

For the product argument y=T/x≈Y, logarithmic Jacobian dx comparable P du; the low derivative in x has L² norm O(sqrt(YZ/P)log(2Z)), the high part O(sqrt(PY/Z)log(2Z)). Integrate the low part by parts against the step primitive (L² norm O(P)). The derivative contribution with W removed as a supremum is O(sqrt(PYZ)log(2Z)); the high piece by Cauchy is O(P sqrt(Y/Z)log^(3/2) N), since sum_{i≈P} a_i²<<Plog N. Take Z=max(2,sqrt(P)). Endpoints and the derivative of W cost O(sqrt(PY)log^4 N) times Wmax, smaller by a power. Thus weighted contribution per block is O(N T^(3/2) P^(-3/4) log²N). The geometric dyadic sum is O(N³ log²N), since P>=T/N and T=N^(5/3).

For the additive argument y=N-x with x≈P<=N/2, Y≈N; dyadic high norm is O(N log(2Z)/sqrt(Z)), and low derivative norm O(sqrt(Z)log(2Z)), by the linear Jacobian. Taking Z=max(2,N/sqrt(P)) balances O(P sqrt(Z) log(2Z)) with O(N sqrt(P/Z)log^(3/2)N). Weight derivative and boundaries cost O(sqrt(N P)log^4 N) times Wmax and save a power. The resulting weighted bound O(N^(3/2) T P^(-1/4)log² N) is geometrically summable to O(N³log²N) from P>=T/N. For x>=N/2, partition instead by Y≈N-x >= T/N, with interval length O(Y); here Wmax<<T; take high norm Ylog(2Z)/sqrt(Z), low derivative norm sqrt(Z)log(2Z), global prefix primitive L² norm O(N), and trivial step L² norm O(sqrt(Y)log N). Then Z=max(2,Y^(3/2)/N) gives O(T sqrt(N)Y^(3/4)log²N), summing to O(N^(35/12)log²N). Boundaries again save Y^(1/4); W derivative costs at most O(TY) before logarithms. This establishes the stated mixed term bound.

## What has and has not been controlled
The complete product wall equals Q+O(N³ log²N). Any previously established small-product bound uniform in upper rectangular cutoffs, for the same T, transfers to Q by two Abel summations because each w is f+O(1) with smooth f total variation O(N). For using the smooth f in Q without demanding variation of the floor error, the correction is O(N³ log²N): one error factor O(1) can be summed absolutely in its variable, then the other variable has its weighted a-prefix at min(N,T/i), bounded O(N sqrt(min(N,T/i)) log²N) by RH and weighted Abel; summing i with sum on a dyadic i-block |a_i|<<P gives O(N³ log²N) even with the weaker bound sqrt(N), and the two-error term O(N²). In fact the one-error bound from this weaker sqrt(N) estimate is O(N^(5/2)log²N). A small-product estimate that itself assumes the additive hard triangle is not automatically the needed rectangular-cutoff estimate. The other union terms, additive wall minus intersection (equivalently the additive wall with ik>T), remain open. No overlap is discarded.


## Remaining additive wall, with the overlap removed
Assuming the cited independent rectangular small-product estimate O_epsilon(T^(1/2+epsilon)), Q=O_epsilon(N² T^(1/2+epsilon))+O(N^(5/2)log²N), so the whole product wall is O(N³log²N). Fix epsilon in (0,1/10). No remaining additive-wall term with ik<=T should be kept: that intersection has already entered through the product wall.

The remaining additive-wall numerator is exactly
sum_{j+l>N} sum_{i<=N-l,k<=N-j,ik>T} (a_i-a_j)(a_k-a_l).
Here the off-diagonal product constraints follow from ik>T because j>i,l>k automatically in these ranges. Its lower-lower contribution is O(N³) plus O_epsilon(N²T^(1/2+epsilon)): with no product restriction put u=N-l,v=N-j and bound sum_{u+v<N} A(u)A(v) by (sum |A|)^2. Subtracting ik<=T uses no softening since it is exactly a sum of at most N² lower rectangular estimates with independent upper bounds u,v.

Its mixed contribution is exactly minus
sum_{i+l<=N,il>T} a_i a_l [binom(l-floor(T/i),2)+binom(i-floor(T/l),2)] .
For one orientation, summing over N-j=v=1,...,l-1 counts sum_v(v-floor(T/i))_+=binom(l-floor(T/i),2) when il>T; the symmetric term gives the other binomial. The upper-upper contribution is
sum_{j+l>N} a_j a_l M_T(N-l,N-j), where M_T(u,v)=# {i<=u,k<=v:ik>T}.
It is zero unless (N-l)(N-j)>T, which in this upper tail forces jl>T by jl=(N-l)(N-j)+N(j+l-N). Thus the only unresolved signed central numerator is this exact reflected upper product transport minus the explicitly weighted lower-central sum. The pure lower term and the overlap are no longer hidden in that statement.

