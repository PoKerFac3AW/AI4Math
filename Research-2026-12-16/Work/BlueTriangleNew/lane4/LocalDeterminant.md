# One common dyadic origin: a signed short-window criterion with endpoint certificates

Paper theorem, ordinary RH. Use SingleEndpoint.md, with the harmless
clarification that deleting the center there gives an odd tent acting
on the *exponentially weighted sequence*. Here we remove the exponential
first, and the kernel itself is exactly odd. The result is a reduction;
the bound for the middle-scale signed sum remains open.

Let lambda=1+log N, T=exp((log N)^(2/3)). Write f(n)=Lambda(n)-1
for positive integers and zero otherwise, g(n)=f(N-n), and
 D(m)=sum_{a+b=m} f(a)f(b), tri=sum_{m<=N}D(m).
No signed sum below includes extra negative-index values of Lambda.
For t>0 set
 P_t=sum_{m>=1} sign(N-m)(1-|m-N|/t)_+ D(m),   sign(0)=0.
Take a,H dyadic positive integers with lambda^2<=a<2 lambda^2 and
N/(2T)<=H<N/T (for large N, a<H). We prove, for every such N,
 a uniform average over integer origins tau=0,...,H-1 satisfies
      avg_tau |G(tau)-2 tri| << N lambda^2,                             (1)
with G(tau) the real signed dyadic sum below. Moreover a fully
deterministic estimate, for each individual origin, is
 |G(tau)-2 tri| <= E_H(tau)+E_a(tau)+O(N lambda^2),                     (2)
where the E's use **only the two endpoint grids**, not the middle
scales. In particular the target |tri|<<N lambda^2 is equivalent to
EITHER one of the following:
* For every sufficiently large N, there exists a single tau such that
  |G(tau)|+E_H(tau)+E_a(tau) <= C N lambda^2, with C independent of N.
* For every sufficiently large N at least c H origins satisfy
  |G(tau)|<=C N lambda^2, with c>0 and C fixed independently of N.
No averaging over N suffices in these criteria.

## 1. The physical endpoint values

For N/(2T)<=t<=N, t real, we have
 P_t=2 tri+O(N lambda^2).                                              (3)
Indeed, on either half of the tent the difference between the
normalized exponential and uniform weights is
 b(m)=(exp(1-m/N)-1)(1-|m-N|/t)_+
on the chosen half, zero elsewhere. It is continuous even at N and
its derivative has total variation O(1/N): slopes jump by O(1/N)
at the two ends and curvature in each interior is O(1/(Nt)).
For U(x)=sum_{m<=x}(x-m)D(m) we have U(x)<<x^2 by the physical
identity in SingleEndpoint section 1. Thus integrating b against
the second derivative of U, or just reversing the finite sum in
integral U db', gives O(N) for either half. This holds for every
1<=t<=N. In SingleEndpoint (4), replacing Z by D costs O(N);
deleting the center costs O(N lambda), as |D(N)|<<N lambda.
This proves (3) for integer t. For real t one can interpolate EXACTLY
between adjacent integer tents by linearity in 1/t, including new
endpoints of weight zero. For N/(2T) at the lower boundary, round
down with a fixed factor of two to spare in the error estimate.

For lambda^2<=t<=4 lambda^2, |P_t|<<N lambda^2. Indeed the full
nonnegative tent applied to R(m)=sum Lambda(n)Lambda(m-n)
costs O(N lambda^2): its application to D costs O(N lambda^2)
by Languasco-Zaccagnini Theorem 2(3), https://arxiv.org/pdf/1606.00869,
the Z to D change, and the above exponential correction; the linear
term L(m)=2 Psi(m-1)-(m-1) costs O(Nt) by Chebyshev. Positivity now
bounds the unsigned cost for D by the corresponding R and |L| costs.
These endpoint comparisons do not replace a block product by the
square of the total prime discrepancy.

## 2. The common grid and cancellation through the scales

For each dyadic L dividing H let the grid consist of all integer
blocks I={tau+jL+1,...,tau+(j+1)L}, j in Z. Use the SAME tau at
every scale. Write f(I),g(I) for the corresponding sums, and
 det(A,B)=f(A)g(B)-g(A)f(B).
Let I_left,I_right be the two consecutive halves of a block.
Define
 G(tau)=sum_{L=2a,4a,...,H} sum_{I of length L} det(I_left,I_right),
 Q_L(tau)=sum_{I of length L} sum_{x<y in I} [f(x)g(y)-g(x)f(y)].
Only finitely many blocks matter: any contributing pair lies in
[1-L,N-1+L], since f vanishes below 1 and g above N-1.
By partitioning each parent into its two children,
           G(tau)=Q_H(tau)-Q_a(tau)                                    (4)
exactly. This retains each ordered off-diagonal pair just once at
its first separation, with no sum of absolute values in scale.
For x<y the exact fraction of origins with x,y in the same block
is (1-(y-x)/L)_+, since tau is uniform modulo L. Consequently
                   avg_tau Q_L(tau)=P_L.                              (5)
Indeed in f(x)g(y) put m=x+N-y<N; in f(y)g(x) put m=y+N-x>N.
The equal-position terms are absent. In particular (5) is the
signed triangular taper, NOT the full-support sign kernel.

## 3. A single-origin, finite endpoint certificate

For a block I let A_I(d) consist of the first d entries, B_I(d)
the remaining L-d entries. For every L define
 E_L(tau)=L^(-1) sum_{1<=d<L} sum_{I meeting [-3L,N+3L]}
            sum_{J=A_I(d),B_I(d)} ( f(J)^2 + g(J)^2 ).
This is finite including the two boundary boxes. Moving tau to tau+d
makes each new block the concatenation of B_I(d) and A_{I+1}(d).
All internal ordered products in these pieces cancel when comparing
Q_L(tau) with Q_L(tau+d). Only det(A_I,B_I) and det(B_I,A_{I+1})
remain with opposite signs. All nonzero determinants use pieces
of the displayed finite blocks, by the support observation in section 2.
Since |det(A,B)|<= (f(A)^2+g(A)^2+f(B)^2+g(B)^2)/2, each piece is
charged at most twice. Average in d (including the zero shift with zero
cost) and apply (5):
              |Q_L(tau)-P_L|<=E_L(tau).                               (6)

We also have
               avg_tau E_L(tau) << N log^2(2N/L).                     (7)
For fixed d, averaging over tau and summing j traverses all integer
starting points once with weight 1/L. For intervals of length
r=d or L-d, the sum of squared f masses over the possible starts
is O(N r log^2(2N/r)). Indeed all starts are in [-5L, N+5L].
For nonnegative starts use Goldston-Yang Lemma 6 (6.4),
https://arxiv.org/pdf/1601.06902, with upper limit 3N and integer
length r; integrals over unit cells agree exactly. For negative
starts crossing zero use the Cramer bound (6.3) as in SingleEndpoint,
giving O(r^2). Reflection gives the same bound for g, enlarging
the starting interval by at most L. These estimates apply for large
N since L<=H=o(N). Dividing by L twice gives (7) via
 sum_{r<=L} r log^2(2N/r) << L^2 log^2(2N/L).
Now (3)-(7) prove (1),(2); the bottom endpoint is charged once.
If a positive fraction c is good, the triangle inequality and (1)
restricted to that fraction give |2 tri|<=C N lambda^2+O(N lambda^2/c).
Conversely if tri has the target size, (1) and Markov give a good
fraction, and (7) gives a single origin with the stated certificates
using (2). No origin may be chosen separately for each scale.

## 4. Continuous version in genuine short prime increments

A second usable formulation does not require any grid. Put
 h0=lambda^2, h1=N/(2T), Y=N/lambda^2,
 B_h(x)=sum_{x<n<=x+h} f(n), D_h(x)=Psi(x+h)-Psi(x)-h for x>=0.
Then
 tri=1/(4 log 2) integral_{h0}^{h1} integral_Y^{N-Y}
       [D_h(x)-D_h(x+h)] D_{2h}(N-2h-x) dx dh/h^2
       + O(N lambda^2).                                                (8)
The second factor is the complementary parent mass, not the square
of the first factor. For proof, on the entire real line the identity
 integral B_h(x) B_h(M-h-x) dx/h = sum_m (1-|m-M|/h)_+ D(m)
holds by interval overlap. Subtract with M=N-h and M=N+h; the two
triangular weights give exactly 2(P_{2h}-P_h) by elementary linear
interpolation, also at m=N. Moreover
 integral B_h(x)[B_h(N-2h-x)-B_h(N-x)] dx
    =integral [B_h(x)-B_h(x+h)] B_{2h}(N-2h-x) dx
by expanding and changing x to x+h in the second term. This is a
whole-line identity; do NOT shift a clipped interval without correction.
Integration with dh/h gives
 2 integral_{h1}^{2h1} P_t dt/t - 2 integral_{h0}^{2h0} P_t dt/t
     =4 log(2) tri+O(N lambda^2)
by the exact end estimates of section 1.

The clipping error in the symmetrized expression is harmless. The
integrand is supported in [-2h,N]. On either discarded end at least
one side lies at an argument in [-2h,Y+2h]; by Cramer at negative
arguments and (6.4) at positive ones its squared integral is
O(h Y lambda^2). The other side has squared integral O(h N lambda^2).
Here h<=h1=o(Y); for real h the floor discrepancy adds at most one
per increment. The product bound integrated against dh/h^2 therefore
costs O(sqrt(NY) lambda^3)=O(N lambda^2).
On the central interval replacing each B by D changes it by at most
one, so Cauchy costs O(N sqrt(h) lambda+N) per h before dh/h^2,
giving O(N) in total. This proves (8) with the genuine continuous
increments and all rounding terms accounted for.

For instance a sufficient additional short-window estimate is
 integral_{h0}^{h1} | integral_Y^{N-Y} [D_h(x)-D_h(x+h)]
                  D_{2h}(N-2h-x) dx /h |^2 dh/h << N^2 lambda^3.
By Cauchy in log h this gives (8) at the desired scale. It is only
a sufficient condition. The usual RH bound (6.4) applied independently
costs O(N^2 lambda^5) on this last left side and does not establish it.

