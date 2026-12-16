# A vector large-value inequality for the actual prime transform

Paper argument. No GRH or ordinary RH. Here the gain is in the
number of tests at once, not an improved scalar exponent. Keep
the original P in BlueMirrorAssembly (BMA), with the same taper.
There is an absolute d>0 such that for every epsilon>0,
X^.472 <= q <= 2 sqrt(X), (a,q)=1, we have

 sum_{b,c} sup_{|E|<=2/(q sqrt X)}
       |P((a b c^{-1} mod q)/q + E)|^2 <<_epsilon X^(19/12+epsilon),     (1)

where b,c are positive integers <=X^d with (b,c)=1 and (bc,q)=1.
The inverse is taken modulo q. Thus even allowing an independently
chosen offset at each rational center, a polynomial-size family
of multiplicative neighbors costs only the previous scalar upper
bound squared. In particular only X^o(1) of those neighbors can
carry peaks of size X^(19/24-o(1)). The statement is local in
the multiplicative group. It is NOT an assertion that these
rational neighborhoods cover the middle support with small overlap.

The arithmetic construction is suggested by derivative supports
in OpenAI math, lean/OAI/Combinatorics/Progressions/Estimates/
GowersWeightedDerivative.lean, and bilinear sieve norms in
Google DeepMind formal-papers, PaperLib/NumberTheory/Sieve/
BilinearLargeSieve.lean. Neither is assumed to supply (1).
Use MPR (Maynard, Pandey and Radziwill, arXiv:2608.14777) and
CGL (Chen, Gupta and Li, arXiv:2507.08296, Thm 1.1) as in
MirrorTenPairs.

## 1. Uniform ratio operator bound

Let C(chi)=sum_{n<=M} a_n chi(n) with |a_n|<=X^o(1),
B(chi)=sum_{b,c} z_bc chi(b) conj(chi(c)), with the stated
restrictions, b,c<=R, and sum |z_bc|^2<=1. When M R^2<q,
         sum_{chi mod q}|C(chi) B(chi)|^2 <= q M X^o(1).         (2)
Indeed character orthogonality groups by bn/c mod q. Distinct
reduced fractions u/v cannot collide because cross-products
are at most M R^2. Write g=(n,c), using (b,c)=1. For fixed u,v
the terms have c=g v, n=g u/b, b|u. Cauchy in b and g with
weights 1/g costs at most tau(u)(1+log R)=X^o(1). In the
remaining sum over n,b,c the extra weight is (n,c). For fixed c,
 sum_{n<=M}(n,c) <= sum_{k|c} k floor(M/k) <= M tau(c).
This proves (2) uniformly for any complex z, even if chosen
separately at every integration point. The same bound holds
with the inverse character convention by interchanging b,c.
With B absent the usual bound is (q+M) M X^o(1), by grouping
integers into residue classes.

## 2. Passing to products while retaining the output vector

We prove existence of d by contradiction. If (1) fails for
every d, choose d_j decreasing to zero, d_j<.01, and for each
j choose 0<epsilon_j<=1/j for which (1) fails at arbitrarily
large X. We may take X_j sufficiently large that all uniform
subpower losses in the proof below are at most X_j^(epsilon_j/100)
in aggregate. For clarity, this is a diagonal choice: all
analytic estimates have an arbitrary positive loss parameter
and absolute polynomial support bounds, independent of j.
Apply them with loss sufficiently small in terms of epsilon_j
and then take X_j as large as needed. In the computations below
write o_* for a loss bounded in magnitude by o(epsilon_j)
in exponent, taking e.g. parameters O(epsilon_j^2); o(1)
alone need not be that small. No exponent loss involving d_j
will be paid in the final estimate. Set X=X_j, R=X^d_j.

Choose witnesses E_bc and an l^2 unit dual vector for their
values. Split 1+X|E_bc| into doubled bins H, losing logarithms.
The background at each fraction is O(q) by bounded variation;
prime powers not coprime to q cost log powers. Even after
multiplication by R these are negligible. The Gauss expansion
of the prime term has coefficients bounded by q^(-1/2+o_*),
times chi(a) chi(b) conj(chi(c)) up to choice of conjugation.
Use the smooth A from ActualPrimeMajorArcs for the common taper.
The Mellin transform of A(u)e(-XE_bc u) on the imaginary axis
is bounded by H^(-1/2) X^o_* and may be restricted to |t|<=T
with T=H X^o_*, T>=H. This follows on logarithmic u blocks by
the second derivative estimate for the oscillatory phase when
H is large (u>>1/log^2 X); otherwise use the trivial bound.
Outside H X^(epsilon_j^2) use integration by parts sufficiently
many times for this fixed j. The estimates for the interpolant
in ActualPrimeMajorArcs hold to every fixed order. Divide the
Mellin weights by the common bound, incorporating them and the
dual vector into z_bc(t), so sum |z_bc(t)|^2<=1 pointwise.

Expand the prime weight directly by the smoothed Heath-Brown
product decomposition of MirrorSimultaneousPeak section 1,
using order 5 and merging at product length X^(1/4).
The unrestricted raw variables can be smoothly partitioned as
in MirrorNecessaryClusters. The product scale is X^(1+o_*)
by the taper. Every pair of surviving factors has product
length at least X^(1/4), and longer single factors above
X^(1/4) are smooth unweighted or log-weighted pieces.
We are left with bounding, for each one product,
  sum_{chi mod q} int_{-T}^T |B_t(chi)| prod_i |F_i(it,chi)| dt.          (3)
Put s=log_X(qT), so .472<=s<=.5+o_*.
Failure forces (3) >= X^(19/24+s/2+epsilon_j/2-o_*),
because the initial norm is larger than X^(19/24+epsilon_j/2).
For at most four factors the argument of MPR Lemma 3.8
(MirrorNecessaryClusters section 1) gives at most
X^(1+o_*) even on removing B_t; paying R=X^o(1)
here is harmless by a fixed margin. For this step only, enlarge
the time range to T'=max(T,sqrt(X)/q) before invoking the
fourth moments. Then qT'=X^(.5+o_*), and each merged factor
of length <=X^.25 has length squared <=qT'; longer factors
are smooth, treated by the L-function fourth moments.

## 3. Limiting equality and the lossless final calculation

Discretize the sizes of the F_i only, at doubled levels, discarding
negligible values below X^-10. Also fix one inducing conductor r|q;
the loss is X^o_*. Write X^w for the character-time measure of
the chosen set, X^l_i for lengths, X^(l_i/2+v_i) for values up
to a factor two. Replacing |B_t| by R, the limiting argument of
MirrorTenPairs applies. To recall why, any subset length strictly
between limiting powers 5/12 and 7/12 gives a fixed gap by the
ordinary second moments and Cauchy. The combinatorial check there
forces five factors, limiting pair lengths in [3/8,5/12].
Separated-point estimates apply to measure by greedy unit
spacing per character; the norm coefficients for induced
characters include 1_{(n,q)=1}. If w has negative limit, it
can be replaced for this limiting argument by zero, since the
set is nonempty; saturation will force a positive limit anyway.
The ten pair estimates there force
     s -> .5, w -> 1/3, v_i -> 1/24, log_X r -> .5.
The following last step uses actual exponents, not their limits.

For each pair write b0=l_i+l_j, v=v_i+v_j. If any b0>5/12,
use (2) on that pair with B_t (the length times R^2 is <q
by the limiting conditions), and the ordinary mean square
of the other three. Integrating over t, or using the hybrid
second moment for the latter, bounds (3) by
     X^((s+b0)/2 + (1-b0) + o_*) <= X^(19/24+s/2+o_*),
since 1-b0>s by fixed slack. This contradiction allows
b0<=5/12 for every pair. The unweighted continuous second
moment and CGL Theorem 1.1 on the same levels now give
  v <= (s-w)/2+o_*,   v <= (D-w)/4+o_*,   D=s/2+5/12.
Indeed in CGL the first alternative (b0-w)/2 is separated
from 1/12 by a fixed gap, while the other three terms use
max(s/2+b0,4s/3,s+.4b0)<=D+o_*.
The length condition b0>2s/3 has fixed slack.

On the chosen set use (2) again at each t and Cauchy in the
character-time measure. The mean of |B_t| there is at most
      X^((s-w)/2-v+o_*)
for EVERY pair. Average the ten exponents (or take their
minimum). With V=(2/5)sum_i v_i the mean pair value exponent,
the logarithmic exponent of (3) on this set is at most
   1/2 + (s+w)/2 + (3/2) V + o_*
   <= 1/2 + (s+w)/2 + (3/2) min((s-w)/2,(D-w)/4) + o_*.
The maximum in w occurs at w=2s-D, giving 1/2+3s/4+D/4,
at most 19/24+s/2+o_* by s<=.5+o_*.
This contradicts the selected lower bound. Thus some fixed d
works. There is no need to assume a quantitative gap between a
pair length and 5/12, nor a quantitative version of the compactness
argument. Only the strict fixed-slack cases use ordinary o(1).

