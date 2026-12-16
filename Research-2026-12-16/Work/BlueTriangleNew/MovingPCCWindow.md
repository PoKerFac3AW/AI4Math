# A moving-frequency PCC test for the signed Goldbach budget

Status: mathematical proof for the sine-process model and an exact
deterministic sufficient criterion. No transfer from RH to the new
criterion is claimed. This file does not assert a Lean proof or a
submission. See DyadicPairTriangle.md, condition (B), and the Stage 51
correction: we do not require a small nonnegative phase defect.

## 1. Normalize the actual test, not just a fixed pair statistic

Let X=2^j and T=2^t (j,t integers), in the range
exp(log(2X)^(2/3)) < T <= X. Put
 R=log(2T)/(2 pi), M=T R, alpha=log X/log(2T)=j/(t+1), c=1/(2 pi).
For gamma in (T,2T] use y=R(gamma-T) in (0,M]. Thus alpha>=1/2,
and for fixed t only O(t^(3/2)) different j occur. The t-th inner
sum in (B), with ordered pairs, is exactly
 U(j,t)=sum_{y != z (indices)} f(y-z),
 f(u)=1_{c<|u|<R} (1-|u|/R) cos(2 pi alpha u).
Repeated ordinates contribute zero to this test. Note both the growing
support R and the moving frequency alpha. A limiting law on fixed
compact tests has no quantitative authority over this family.

## 2. A positive result for the GUE bulk (sine-kernel) model

Take in (0,M] the restriction of a stationary unit-intensity sine
process, with k-point factorial densities
 rho_k(y_1,...,y_k)=det[sinc(pi (y_i-y_l))]_{i,l<=k},
 sinc(v)=sin(v)/v, sinc(0)=1.
This is a precise stochastic model, not an assertion about zeta.
The standard determinantal framework is in A. Soshnikov,
https://arxiv.org/abs/math/0002099. Only densities through order
four will be used. The following estimates are derived here.

Uniformly for all relevant j,t (say R>=1),
 |E U| <= C M,    Var(U) <= C M R^2.                         (1)
Indeed E U equals
 integral_{-R}^R (M-|u|) f(u) (1-sinc(pi u)^2) du.
The sinc-squared part costs O(M) since it is integrable. On the
positive interval [c,R] the remaining nonnegative amplitude
(M-u)(1-u/R) decreases from at most M to zero. Integrating cosine
by parts costs O(M/alpha)=O(M), and likewise for the negative half.

For the variance expand U squared by the number of distinct indices.
The two-index terms cost O(MR), three-index terms O(MR^2), since
|f|<=1 and rho_k<=1 by the Gram matrix bound (the sine kernel is
the Fourier integral of the uniform measure on [-1/2,1/2]).
For four distinct indices subtract (E U)^2. In the determinant
rho_4 the terms preserving the two groups {1,2} and {3,4} give
exactly rho_2(1,2)rho_2(3,4); every other permutation has at least
two cross factors. Use |ab| <= (|a|^2+|b|^2)/2 on two of them and
bound the rest by 1. Hence the absolute difference is at most
 C sum_{i=1,2; l=3,4} sinc(pi(y_i-y_l))^2.
The cross integral costs O(M) per choice and each remaining partner
lies within R of its mate. This proves the asserted variance,
including endpoint effects and with no independence approximation.

Chebyshev gives P(|U-E U|>M) <= C R^2/M = O(t 2^(-t)).
Summing this over t and over the O(t^(3/2)) admissible j is finite.
The first Borel-Cantelli lemma now shows that with probability one
|U(j,t)| <= C' M for every relevant j,t, with a finite realization-
dependent constant. Independence across heights or frequencies is
unnecessary. Thus
 sum_t U(j,t)/2^t <= O(sum_{t<=j} (t+1)) = O(j^2).
So the full signed medium-gap budget (B) holds in this model,
simultaneously in all dyadic X. This statement is much stronger than
an expectation at one height but is not a theorem on actual zeta zeros.

The calculation used only: a bounded two-point oscillatory mean as
above, bounded rho_2 and rho_3, and a uniformly integrable cross
envelope for rho_4-rho_2 rho_2. More generally it suffices to have
E U <= C M and a summable series of probabilities of U-E U>M
over the triangular (j,t) family. Neither distributional convergence
of a fixed low-order statistic nor any claim of independence of the
actual zeros is being used.

## 3. Why even exact limiting fixed-test PCC is insufficient by itself

Here is a deterministic countermodel to that inference, not to RH
or to a conjecture on the actual zeta function. Start with a family
of simple normalized configurations in (0,M_t] satisfying
 N_t ~ M_t, and, for every compact continuous test h,
 M_t^(-1) sum_{i != l} h(y_i-y_l) -> integral h(u)(1-sinc(pi u)^2) du.
Such a family exists: choose the sine process on each block. For a
fixed compact test the same variance proof gives O_h(M_t), and the
count has variance at most M_t from rho_2. Chebyshev and Borel-
Cantelli give these limits for a countable dense family, including
compact continuous majorants of each bounded interval. Those majorants
bound the local pair mass, giving all compact tests by approximation.
Pick a single realization having the stated limits.

For n=4^m sufficiently large and all integer t in [n,2n], set
 j_n=ceil(n^(4/3)), alpha_t=j_n/(t+1).
These t blocks are mutually disjoint as m varies and all fall within
the allowed range of (B) for j_n. Move each point to a distinct point
within 1/(100 alpha_t) of the left endpoint of its cell
 [k/alpha_t,(k+1)/alpha_t), keeping it positive and within (0,M_t].
This is possible even for the last truncated cell, using arbitrarily
small distinct offsets; for a right endpoint at M_t exactly on a
mesh point use a tiny leftward displacement. All other t are unchanged.
The maximal motion is O(n^(-1/3))=o(1) in normalized spacing units.
Each fixed-test limit survives by uniform continuity and the original
O(M_t) local pair counts on a slightly enlarged support. The counts
N_t do not change.

Yet for j_n all pair phases on every selected block differ from
a multiple of 2 pi by at most 4 pi/100. Partition (0,M_t] into
O(M_t/R_t) intervals of length <=R_t/2. Cauchy gives at least
a constant times M_t R_t ordered pairs in common intervals, including
the diagonal. Only O(M_t) have distance <=c, by fixed-test local
bounds. All remaining same-interval pairs contribute a fixed positive
amount and every other included term is nonnegative. Consequently
 U(j_n,t) >> M_t R_t  on n<=t<=2n.
At other eligible heights the full triangular form is nonnegative
by positive definiteness (or the window identity below); removing
the microscopic pairs decreases it by at most O(M_t). Therefore
 sum_t U(j_n,t)/2^t >= c_1 n^3 - O(j_n^2).
Since j_n^2 is of order n^(8/3), condition (B) fails in this
countermodel. The obstruction comes from a perturbation invisible
to every fixed compact pair test, without deleting or duplicating points.
The construction does not assert that the perturbed sets satisfy
the explicit formula, all proved Montgomery frequency estimates, or
any arithmetic property of the actual zeros.

## 4. An exact deterministic target with one random sampling variable

Use the actual zeros now. For a given j choose t among its admissible
heights with probability R_t / sum_s R_s, then choose v uniformly
in [T-1,2T]. Define the random observable (only t,v are sampled)
 Z_j = |sum_{gamma in (T,2T] intersect (v,v+1]}
                exp(i gamma log X)|^2 / R_t.
Set Z_j=0 when there are no heights. Overlap of two unit intervals
has length (1-|gamma-gamma'|)_+, so that the full triangular form
 Ffull(j,t)=integral_[T-1,2T] |sum_{gamma in window}
                            exp(i gamma log X)|^2 dv
is exactly U(j,t) plus the near-diagonal contribution including
coincident ordinates. Consequently
 E Z_j = (sum_t Ffull(j,t)/(T+1)) / sum_t R_t.                  (2)
For j large sum_t R_t is comparable to j^2. Under RH the near-
diagonal count is O(T log(2T)), by the proved small-frequency
Montgomery input explained in DyadicPairTriangle.md. Thus (B) is
equivalent up to constants to sup_j E Z_j < infinity, using
nonnegativity of Ffull and comparability of T and T+1. This is
a deterministic identity and transfer, not a new cancellation bound.

A concrete sufficient probabilistic estimate, requiring no full GUE
law, is for some fixed epsilon>0 and all lambda>=1,
 P(Z_j>lambda) <= C/[lambda log(2+lambda)^(1+epsilon)]            (3)
uniformly in j, or any other uniform integrable tail. This follows
by the layer-cake formula. Alternatively, a uniform bound on
sum_{m>=0} 2^m P(Z_j>2^m) suffices, allowing j-dependent tail shapes.
The known unit-interval zero count only gives Z_j << t+1: it does
not supply (3). Ruling out sparse high-amplitude windows or directly
controlling their integrated mass is precisely what is left for RH.
The averaging here retains every required fixed X; there is no
substitution of a typical center for an arbitrary center.

## 5. What fixed-test PCC does buy: o(j^3), not O(j^2)

Keep the configuration notation of section 1. Assume N_t/M_t -> 1
(counting multiplicity), and convergence for compact continuous
tests of the ordered off-DIAGONAL-INDEX pair measure normalized by
M_t to (1-sinc(pi u)^2)du. Equal ordinates of distinct indices are
included in this assumption. The Riemann-von Mangoldt main term has
the required N_t/M_t for actual zeros. The PCC assumption is extra.

Define
 Q_t(h,a)=sum_{i,l} (1-|y_i-y_l|/h)_+ cos(2 pi a(y_i-y_l))
 = h^(-1) integral_R |sum_{v<y_i<=v+h} exp(2 pi i a y_i)|^2 dv.
All points are first restricted to (0,M_t]; the integration in v is
over the whole line, including boundary windows. This exact overlap
identity includes every ordered pair and coincident point. It follows
by subdivision of (v,v+R] into q equal half-open intervals, Cauchy
on the q sums, and translation invariance of the integral, that
 Q_t(R,a) <= q Q_t(R/q,a).                                           (4)

Fix A>1, H>=1 and let q=ceil(R/H), h=R/q, so h->H. For t large
h is in [H/2,H]. The continuous triangular test times cosine for
h in [H/2,H] and a in [1/2,A] is a compact family in the uniform
norm, all supported on [-H,H]. A single continuous cutoff identically
one there controls the pair masses divided by M_t; a finite net
therefore upgrades fixed-test convergence to uniform convergence on
this compact family. The limiting Q_t(h,a)/M_t is, up to o(1),
 1+integral (1-|u|/h)_+ cos(2 pi a u)(1-sinc(pi u)^2) du.
The diagonal contributes the initial 1 by N_t/M_t ->1. The flat
part of the integral is h sinc(pi a h)^2 <= 1/(pi^2 a^2 h);
the remaining part costs at most the integral of sinc(pi u)^2,
namely 1. Thus the limiting upper bound is absolute, independent
of A,H; only the height threshold can depend on them.
It follows from (4) that limsup_{t->infinity} sup_{a in [1/2,A]}
Q_t(R,a)/(M_t R) <= C/H. Let H grow to infinity. The bound is o(1).

For the remaining heights with alpha>A, one has t<j/A and
Q_t(R,alpha) << M_t R. Indeed count pairs on bins of length 1,
pay O(M_t) for the sum of squared occupancies by fixed-test PCC,
and O(R) neighboring bins by Cauchy. These heights thus cost
O((j/A)^3) after division by T and summation. The other heights
cost o_A(j^3) since t tends uniformly to infinity in the eligible
range. Sending A to infinity gives sum_t Q_t(R,alpha)/T=o(j^3).
The near-diagonal terms are O(j^2) in absolute value by the same
compact test, so the signed budget is o(j^3). The example in
section 3 shows why this is not enough. More generally, j_n may
be rounded from n g(n) for any slowly diverging g(n) with
g(n)=o(sqrt n); then the same construction yields a lower bound
of order j_n^3/g(n)^3. Thus fixed-test information alone does
not guarantee even a prescribed slowly diverging saving factor.

## 6. A scale-dependent sufficient criterion

For each j,t choose a positive integer q_{j,t}; set h=R/q_{j,t}.
If Q_t(h,alpha)<=C M_t uniformly for these tests, (4) gives
 sum_t Q_t(R,alpha)/T <= C sum_t q_{j,t} R_t.
In particular q_{j,t} = ceil((j/(t+1))^b), for a fixed 0<b<2,
works if this shortened-window bound is available, since
sum_{t<=j} (t+1)^(1-b) <<_b j^(2-b). This allows the testing radius
to decrease with growing frequency. It still requires a fixed
positive fraction of the full physical window when t is comparable
to j. For b=2 one pays an extra logarithm unless the height range
or the weight is adjusted. An endpoint variant is
 q=ceil(alpha^2 / log(2+alpha)^(1+epsilon)):
on j/2^(k+1) < t+1 <= j/2^k its contribution is
O(j^2/(1+k)^(1+epsilon)), summable in k. These are conditional
analytical implications only, not existing bounds for true zeros.
