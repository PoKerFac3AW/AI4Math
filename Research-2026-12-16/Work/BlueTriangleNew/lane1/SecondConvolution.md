# A complementary large-d mixed region: two centered prime variables
Paper proof under RH, following GrowingFullMixed.md. We preserve its
continuous true partition, notation and 0<delta<5/11, V=N^{1-delta},
lambda=1+log N. This note removes a part of **d>j^{1/10}** together
with all its cross terms against the full sequence. No claim is made
about the remaining square. Cutoffs log^C are asymptotic; their large
exponents are not claimed practical.

## 1. Exact subregion
For one of the completely multiplicative functions g=g_a or g'_j write
  Z_g(v)=Lambda(v)g(v)-1,   D_g(d)=prod_{p|d}(1-g(p)).
The original large-d terms in the centered T_w have the factors
  mu(d) g(d) Z_g(v),  B=j d v,
times 1/log(dv), a minus sign and the w(a d v/N) weight on the a
side, and the matching plus sign and density weight on the other side.
Only for
  lambda^{300}<=j<N^delta,    d>j^{6/5}
apply the exact second identity
  mu(d) g(d) = -[sum_{e t=d} mu(e) g(e) Z_g(t) + D_g(d)]/log d.
The first new branch keeps
  e<=j^{1/10},   t>j^{6/5},   v>j^{6/5},   e t v>V.          (A)
In particular d=e t is **not** restricted to be short and its lower
condition follows automatically. The second branch keeps the entire
D_g(d) term over d>j^{6/5}, dv>V without a v cutoff.

Explicitly the first branch R2(B) is the sum at j e t v=B under (A)
and the indicated j range of
  mu(e)/(log(e t) log(e t v)) times
  {sum_{a>=1,(a,j)=1} mu(a)^2 w(a B/(jN))/a
                    g_a(e) Z_{g_a}(t) Z_{g_a}(v)
   - I_w rho(j) g'_j(e) Z_{g'_j}(t) Z_{g'_j}(v)}.
The second branch W2(B) is the same expression with mu(e)g(e)Z_g(t)
replaced by D_g(d), e t by d, and its own indicated range. These are
literal terms of the new identity, not estimates on uncentered primes.
For example at delta=1/5 the branch (A) contains j near N^{1/10},
e=1 and t,v near N^{0.45} chosen with j t v between N/2 and N.
For every Y>=4H and 1<=h<=H we show
  ||H_h R2||_{l2(Y<i<=N)} + ||H_h W2||_{l2(Y<i<=N)}
                    <<_delta sqrt(N h).                    (B)
Thus R2 and W2 can be added to the already removed branch R and drifts
of GrowingFullMixed.md **in the same comparison with Lambda-1**.

## 2. Elementary uniform polynomial bounds on the moving line
Put sigma=1/2+1/lambda and assume N sufficiently large.
For 1<=A<=N, z=sigma+i tau, use the normalized L4 norm on |tau|<=T
for any 1<=T<=N^8. We have
  ||sum_{v<=A} (Lambda(v)-1) v^{-z}||_4 << lambda^4.         (C)
Here are details because an individual pointwise logarithmic bound
for zeta on this moving line is not justified.

First, the fourth moment of zeta on Re s=1/2+1/(2lambda) over
|Im s|<=D, 1<=D<=3N^16, has normalized fourth root O(lambda^2).
Indeed start with the classical fourth moment upper bound
integral_0^D |zeta(1/2+it)|^4 dt << D log^4(2D).
Move off the line by Cauchy inversion in the strip [1/2,2] applied
to zeta(s) exp((s-z0)^2)/(s-z0) with z0 at the desired point.
The pole at 1 contributes O(1), the line 2 is bounded, and the
critical line costs at most O(lambda) times convolution with a
Gaussian. Minkowski and the same fourth moment on enlarged intervals
prove the claimed bound (use Gaussian decay for the infinite tails).

Apply truncated Perron separately to -zeta'/zeta and zeta at z+w,
with endpoint X=floor(A)+1/2, Re w=2 and height N^16. Shift to
Re w=-1/(2lambda). Both residues X^{1-z}/(1-z) at w=1-z cancel
in the difference; the residues at w=0 are just the two functions
at z. Truncation is negligible by absolute convergence on the
initial line and log spacing >>1/N. On the horizontal sides zeta
has at most O((1+|Im s|)^{1/2}) growth in this strip by Euler
summation up to height 1+|Im s|, which suffices for negligible errors.
On the shifted line, on the horizontal sides and at z the logarithmic
derivative is O(lambda^2) by RH and the classical local partial
fraction formula: there are O(log(2+|Im s|)) nearby zeros, each
at distance >=1/(2lambda), and the remainder is O(log(2+|Im s|)).
These locations stay uniformly away from the pole at 1.

For the zeta term on the shifted integral divide Im w into absolute
dyadic intervals of length comparable to D>=1 and a unit central
interval. For the central interval the kernel 1/|w| is O(lambda),
and the fourth moment bound applies to tau+Im w on [-T-1,T+1].
On any other interval the kernel is O(1/D). By Jensen the normalized
joint fourth moment is controlled by integrating in the longer of
tau and Im w, since the sum has density O(1/max(T,D)) on a comparable
interval about zero. Each piece thus costs O(lambda^2) in normalized
L4, before summing O(lambda) pieces. The residues at w=0 satisfy
the same moment bounds by the same argument. This proves (C).

Put Z_1(v)=Lambda(v)-1. The difference Z_g-Z_1 is supported at prime
powers. For each g under consideration and a<=N, the absolute sum
  sum_{j^{6/5}<v<=N} |Z_g(v)-Z_1(v)| v^{-sigma}
                   << lambda^3 j^{-3/5}.                   (D)
Indeed |g_a(p^l)-1|<=l/p+1_{p|a}, |g'_j(p^l)-1|<=2l/p,
and v^{-sigma}<=j^{-3/5}. Sum (l+1)log p/p over p^l<=N and bound
sum_{p|a,l:p^l<=N} log p by O(lambda^2). Without the lower cutoff
the same bound holds with j^{-3/5} replaced by 1. Thus (C) also
holds for Z_g. All these conclusions persist under taking partial
intervals and inserting a monotone weight of bounded absolute size,
by summation by parts and Minkowski. In particular the weight
1/log(e t) on t>j^{6/5} is allowed.

## 3. A packet estimate for any polynomial with these mean bounds
Let A(z)=sum_{m<=N^2} a_m m^{-z} be one of the products below;
assume the normalized L2 norms for |Im z|<=T, 1<=T<=N^8, on the
sigma line are at most B0. For a dilation k<=N suppose
sum |a_m|m^{-sigma} << N lambda^6, as is immediate in our applications.
Then on the physical sequence 1_{k|x} a_{x/k}, the Haar norm on
2h<i<=N is bounded by
  O( sqrt(N h/k) (B0+N^{-2}) ).                             (E)
Indeed invert k^{-z}A(z)/z on the sigma line. This is a finite
polynomial, so it has no zeta residue and gives its step prefix
a.e. by ordinary Perron or Mellin Plancherel. Split at T=(N+1)/h.
The squared high part integrated through N+1 is at most a constant
times (N+1)^{2sigma+1}/k times
  [B0^2/T + O(N^2 lambda^{12}/N^8)]
by dyadic summation; the tail O(N^{-6}lambda^{12}) is absorbed by
N^{-4}/T. The low derivative squared integral is at most a constant
times (N+1)^{2sigma-1} T B0^2/k. Take the second difference as in
AllScaleSmallDivisors and use (N+1)^{2sigma-1}=O(1) to obtain (E).

If we multiply the physical sequence by any bounded-variation weight
w0 on [1,N], the bound (E) holds with an extra factor
  O(lambda)(sup |w0|+Var w0).
To see it for a cut x>r, all but <=2h indices either agree or vanish.
On those remaining indices partial sums through any y<=N have
size O(sqrt(N/k) lambda (B0+N^{-2})): apply Perron at floor(y/k)+1/2
on the sigma line to A itself, with height N^8. The truncation error
is negligible from the absolute sum bound and log spacing >>1/N;
the integral is at most O(lambda B0) before the endpoint factor
by Cauchy on dyadic pieces. Sum cuts with coefficients given by
successive differences. It is also permissible to prescribe the
weight only on x>2H, extending by zero below; in the queried region
i>Y this does not change its use.

## 4. Application to the two branches
For R2 take k=j e. Replace both Z_g factors by Z_1 first. The
Dirichlet polynomial of their convolution on t,v>j^{6/5} (both
truncated at N), t weighted by 1/log(e t), has B0<<lambda^8 by (C)
and Holder. No extra dependent hyperbola cutoff is needed because
the physical coefficient x=k t v is only used through N.
As in (6) of GrowingFullMixed, the remaining weight is, up to
mu(e)phi(e)/e,
  1_{x>j V} E_w(jN/x;je)/log(x/j).
Its size plus variation on 2H<x<=N is O_delta(j^{-0.59}).
Indeed (5) there gives the sharper bound on its derivative by
O_delta(j^{-0.59}(x/N)^{0.59}/x) a.e.; this is integrable uniformly.
The possible jump at j V also costs O_delta(j^{-0.59}).
By (E) the resulting norm is O_delta(sqrt(Nh/(je)) lambda^9 j^{-0.59}).

For the difference from the preceding replacement use (D) in one
factor and (C) in the other. This gives B0<<lambda^8 j^{-3/5} for
the difference of products for each a, and for the density version.
The individual remaining weights w(a x/(j N))/log(x/j) with the
lower cutoff have bounded variation uniformly; the density version
does as well. The sum of 1/a costs O(lambda). Consequently the total
norm of R2 is at most
  O_delta(sqrt(Nh) lambda^{10}
        sum_{j>=lambda^{300}} j^{-0.59-1/2} sum_{e<=j^{1/10}} e^{-1/2})
    <<_delta sqrt(Nh) lambda^{-2},
since the j summand is O(j^{-1.04}). The N^{-2} terms in (E) are
absorbed throughout, using j<N^delta.

For W2 take k=j. Its first polynomial, on d>j^{6/5} through N,
has absolute weighted norm
  sum D_g(d) d^{-sigma}/log d
     << j^{- (6/5)(1/2-1/40)} sum_{d>=1} D_g(d)d^{-1/40}
     << j^{-0.57} prod_{p|a}(1-p^{-1/40})^{-1}
     << j^{-0.56}.
For the last inequality the relevant a satisfy a<=jN/(2H)
<=4j lambda^2<=j^2 for sufficiently large N, so the product is
O(a^{1/200}); in the density case no exceptional primes are needed.
Use (C) for the second polynomial Z_g(v) truncated at N and (E)
with the same bounded-variation cutoffs. Including the sum of 1/a
costs at most
  O_delta(sqrt(Nh) lambda^6 sum_{j>=lambda^{300}} j^{-1/2-0.56}),
which is sufficient. This proves (B).

Together with GrowingFullMixed (2) and its drift estimates, Cauchy
against the full Haar power O(Nh lambda^2) proves a total cost
O_delta(N lambda^2) after every reflected shift, common cutoff
average and dyadic normalization. Neither the remaining complementary
square nor individual noncentered Type II correlations are bounded
here. In particular the range j<lambda^{300}, d>j^{1/10} has not
been treated by this second identity.
