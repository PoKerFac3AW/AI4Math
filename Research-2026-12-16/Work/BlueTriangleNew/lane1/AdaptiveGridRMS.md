# A de-aliased RMS theorem on the actual adaptive integer grids
Paper proof under RH; the proof uses RH also for the principal character
in Section 2. Not a pointwise bound on the grid.

Use E_X of AdaptiveSpectralPeak.md with the same smooth real cutoff,
lambda=1+log X. Put R=ceil(lambda^2) 2^j, D=ceil(lambda^2) 4^j,
where j>=1 is integral (in particular the indicated dyadic indices).
Fix 0<epsilon<1/20. Assume D<=X^{1/4-epsilon}. Let b(t) be
arbitrary measurable, |b|<=1, supported in the actual low-pass band
  X^{-1/4+epsilon} <= |t| <= 1/R.
Define
  H_b(n)=integral b(t) E_X(t)^2 e(-nt)/(1-e(t)) dt
over the circle, and let G be the integers in [X/2,5X/2] congruent
to any one fixed a modulo D. Then
  RMS_G H_b <<_epsilon X log(2lambda)
       [lambda^{3/2} + (1+j) lambda sqrt(tau(D))].          (1)
The first term is unnecessary for the alias band 1/D<=|t|<=1/R
alone. Since tau(D)<= (2j+1) tau(ceil(lambda^2))
<<_eta (1+j)lambda^eta, for every fixed eta>0, and j=O(lambda),
(1) is o(j X lambda^2) uniformly as X tends to infinity.
The elementary divisor bound used here follows by controlling r+1
by p^{eta r/2} for all sufficiently large primes and absorbing a
fixed constant per remaining prime. In particular the fraction of
grid centers exceeding c j X lambda^2 in absolute value is
O_{epsilon,eta,c}(lambda^{-1+eta}) for every fixed c>0.
The shift a may be zero as requested. We do not estimate the maximum
on the grid, nor the complementary band |t|<X^{-1/4+epsilon}.

## 1. Folding and the lattice coincidence
By Parseval after folding the circle, for F=b E_X^2/(1-e),
  sum_{n in a+D Z} |H_b(n)|^2
    = D^{-1} integral_0^{1/D}
        |sum_{l=0}^{D-1} F(t+l/D) e(-a(t+l/D))|^2 dt.       (2)
For |t|<1/D in circle coordinates there are at most three aliases,
so Cauchy and the Parseval estimate in HighQuarterRMS.md give
O_epsilon(X^3 lambda^3 log^2(2lambda)/D), using the same high
frequency lower endpoint. The estimate concerns all integers;
restricting to G only decreases it. If this part is empty omit it.

For the rest take a dyadic shell 1/(2Q)<=|t|<=1/Q,
R<=Q<=D, with arbitrary further truncation; the last shell may
be shortened. There are at most 1+j shells. We claim, uniformly
at every folded coordinate t,
  sum_{l in shell} |E_X(t+l/D)|^2
        <<_epsilon X^2 log^2(2lambda) tau(D)/Q.              (3)
Here l in shell means the centered representative alpha_l of t+l/D
lies on the indicated shell. There are O(D/Q) such points.

Set M=floor(X/(D lambda^{24})). Approximate each alpha_l by a
reduced fraction a_l/q_l, q_l<=M, with error <=1/(q_l M).
Since M/Q tends to infinity, a_l is nonzero and q_l>=Q/2.
If q_l>D lambda^{24}, the classical Vaughan bound gives
|E_X(alpha_l)|<< X/sqrt(D). Indeed for a prefix ending at y<=6X
with y>=q_l the bound for the prime sum is
  O((X/sqrt(q_l)+sqrt(X q_l)+X^{4/5}) lambda^4).
For y<q_l use Chebyshev and q_l<=M. The constant part costs
O(Q) by a geometric sum; transfer to the fixed smooth weight by
partial summation. See Tao, https://arxiv.org/pdf/1201.6656,
formula (1.3) and the classical Vaughan estimate there.
These aliases together contribute O(X^2/Q).

For the other aliases section 2 gives
  |E_X(alpha_l)| <<_epsilon X log(2lambda)/sqrt(q_l).        (4)
If two such approximations occur their difference is EXACTLY
alpha_l-alpha_{l'}: after multiplication by D q_l q_{l'}
the absolute error is <=D(q_l+q_{l'})/M << D^3 lambda^{48}/X=o(1)
and the result is an integer. Thus all these rational numbers
are translates of a single rational a0/q0 by (l-l0)/D modulo 1.
Put g=gcd(q0,D), q'=q0/g, D'=D/g. Their denominators satisfy
  q_l=D q'/gcd(a0 D'+(l-l0)q',D).
Indeed the numerator is coprime to q'. For any k|D dividing this
numerator the possible l lie in one residue class modulo k, as
(k,q')=1 is necessary. The shell is a union of boundedly many
intervals of l, of total length O(D/Q). Moreover the actual gcd
is <=2D q'/Q since q_l>=Q/2. Charging each gcd to that divisor,
  sum_l 1/q_l <= (D q')^{-1}
       sum_{k|D,k<=2D q'/Q} k O(D/(Q k)+1) << tau(D)/Q.
This proves (3). Crucially the saving is not obtained by assuming
the values of the prime sum at distinct aliases are independent.

For each shell, Cauchy (or the absolute sum followed by (3)) bounds
the squared folded integrand by
  O(Q^2) [sup_t sum_l |E_X(t+l/D)|^2] sum_l |E_X(t+l/D)|^2,
with both sums restricted to the shell. Integrating the last sum
unfolds it into one ordinary shell. The local estimate of
MicrolocalRH used in AdaptiveSpectralPeak bounds this by
O((X/Q) lambda^2). Thus (2) costs at most
  O_epsilon(X^3 log^2(2lambda) tau(D) lambda^2/D)
per shell. The grid cardinality is 2X/D+O(1); apply Minkowski
over the shells to obtain (1). In contrast, merely sampling
the unrestricted RMS would lose the exponentially large factor
D/R=2^j in the squared alias estimate.

## 2. The rational estimate with an enlarged modulation
We supply the change needed to the small-modulus proof in
HighQuarterRMS.md. Here q<=D lambda^{24}, q>=Q/2>=R/2,
|beta|X<=2D lambda^{24}/q, where beta=alpha_l-a_l/q.
This can exceed any fixed log power, so the unmodified small
modulation lemma does not suffice. Set
  B=(1+D/q) X^{epsilon/50}.
Then B/(1+|beta|X) >> X^{epsilon/50}/lambda^{24},
qB<=X^{1/4-0.9epsilon} for large X, and B<<q X^{epsilon/50}
because D<=R^2<=4q^2. In particular
  (q^2 B)^{2+epsilon} <= (qB)^{4+2epsilon}
      <= X^{1-3epsilon}.                                   (5)

Expand the smooth weight into dyadic blocks m~Y, with bounded
scaled smooth derivatives before modulation, omitting m<<X^{0.86}
at cost O(X^{0.86}) by Chebyshev, acceptable for (4). We show
that summed over these blocks and the primitive inducers of the
characters modulo q, the absolute values of
  sum_m Lambda(m) chi*(m) g_Y(m/Y) e(beta m)
total O_epsilon(X). The principal pole is counted once. For
zeros of real part >=4/5 and height <=B the total of X^{Re rho-1}
is O_epsilon(1) by (5) and the hybrid log-free density theorem
of Jutila as stated by Thorner-Zaman,
https://arxiv.org/pdf/1906.07717 (1.6). Indeed primitive conductors
are <=q and the inducers are distinct. Bin 1-Re rho in lengths
1/log X and sum the resulting geometric series. The principal
character is counted separately: on RH its nontrivial zeros are
on the critical line and are covered by the bound below for real
part <3/4.

Here are details for the remaining intermediate zeros; the critical
change is to use the hybrid mean value bound only once, without
paying another factor of B for multiplicities. Let
3/4<=sigma<=4/5. For nonprincipal chi mod q and a zero
rho=sigma'+i tau of its primitive inducer with sigma<=sigma'<=4/5,
|tau|<=B, let Z0=floor(q B^{4/3}(qB)^epsilon).
By Polya-Vinogradov for the primitive character and inclusion-exclusion
for the modulus, the full character sum up to any endpoint has
modulus O(tau(q) sqrt(q) log(2q)). Partial summation using L(rho,chi)=0
therefore bounds
  |sum_{m<=Z0} chi(m)m^{-rho}| << (1+B) tau(q) sqrt(q)
                                            log(2q) Z0^{-sigma'}.
Multiply by sum_{l<=q} mu(l) chi(l) l^{-rho}, of size O(q^{1-sigma'}).
The product is o(1): apart from log and divisor factors it costs
  q^{3/2-2sigma'} B^{1-4sigma'/3} (qB)^{-epsilon sigma'}.
Both first exponents are nonpositive, and qB>=X^{epsilon/50}.
The coefficient of 1 in this product is 1 and those of 2,...,q
vanish, so
  |G_chi(rho)|>=1/2,  G_chi(s)=sum_{q<n<=q Z0} c_n chi(n)n^{-s},
with |c_n|<=tau(n), independent of chi.

On a block W<n<=2W, W>=q, for arbitrary coefficients b_n,
  sum_{chi mod q} integral_{-B-2}^{B+2}
      |sum b_n chi(n)n^{-it}|^2 dt
       << (q B+ W log(2W)) sum |b_n|^2.                   (6)
Expand, use orthogonality modulo q, and bound off-diagonal integrals
for n-m=k q by O(W/(|k|q)); sum with 2|b_n b_m|<=|b_n|^2+|b_m|^2.
Apply this to G and its first derivatives in each real coordinate
(including the mixed derivative), at real parts >=sigma. As
sum_{n<=2W} tau(n)^2 << W log^3(2W), a block costs at most
  O(lambda^C) (qB+W) W^{1-2sigma}.
On each unit-height strip of [sigma,sigma+1] the elementary
two-variable Sobolev inequality bounds the squared supremum by
the integral of those four squares on that strip. Each individual
character has O(log(2q(B+2))) zeros per such strip, counted with
multiplicity. Therefore summing over the strips, then using (6)
and Cauchy over O(lambda) blocks, bounds the number of these zeros by
  O(lambda^C) [ B q^{2-2sigma} + (q Z0)^{2-2sigma} ].
The first term is bounded by O(X^{epsilon/50}(qB)^{4(1-sigma)})
since B^{4sigma-3} q^{-2(1-sigma)}<<X^{epsilon/50};
the second by (qB)^{(4+2epsilon)(1-sigma)}. By (5), binning as
before and using 1-sigma>=1/5 gives a power saving in the normalized
zero sum. For real part <3/4 and height <=B the elementary bound
O(q(B+1)lambda X^{-1/4}) suffices.

Finally the Mellin transform of g_Y(v)e(beta Yv) is bounded in
0<=Re s<=1, and on -1/2<=Re s<=2 has modulus
  <<_r (1+|beta|X)^r (1+|Im s|)^{-r}
for each fixed r by repeated integration by parts. Shift the
logarithmic derivative from 2 to -1/2 as in HighQuarterRMS.
The zero tail above B, divided by X, costs at most
  O_r(q B log(2qB) ((1+|beta|X)/B)^r lambda)
by the unit-height count and the O(lambda) blocks. This is o(1)
for a sufficiently large r depending only on epsilon. Below B,
sum Y^{Re rho} over the blocks by a geometric sum for Re rho>=3/4;
for the lower zeros a factor lambda is harmless. The left vertical
integrals are bounded in total by
O(q X^{-0.43}(1+|beta|X) lambda^C) by the primitive functional
equation; any zero at 0 costs O(q lambda). The pole contributes
O(sum Y)=O(X). This proves the stated total.

For units mod q the multiplicative Fourier coefficients of e(a_l m/q)
are bounded by sqrt(q)/phi(q) by the primitive Gauss sum and induction.
Nonunit prime powers and changes to the inducer cost O(lambda^2)
per character before summing the blocks, or O(lambda^3) allowing
the block count. Thus the final bound is
  O_epsilon(X sqrt(q)/phi(q)+sqrt(q) lambda^3+X^{0.86}+Q)
       <<_epsilon X log(2lambda)/sqrt(q),
using q/phi(q)<<log log(3q) and the geometric-sum estimate on the
unweighted sequence. This finishes (4).
