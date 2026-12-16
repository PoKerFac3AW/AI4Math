# High moments at sparse reciprocal integer centers, arbitrary signs

Paper theorem assuming ordinary RH. As in BlueSignedDilations let
S(N)=sum_{a,b>=1, a+b<=N} (Lambda(a)-1)(Lambda(b)-1).
For real Y>=3, U>=4 put L=log(2Y), D=(log U)^3/(L+log U)^2,
and let E denote the uniform average over integers U<u<=2U. Then
for integers 1<=k<=L we have, with absolute c,C>0,
  ( E |S(floor(UY/u))|^(2k) )^(1/(2k))
      <= C Y [sqrt(k) L^(5/2) + L^3 exp(-c D/k)].                 (1)
In particular the RMS and any signed or unsigned first moment are
O(Y L^(5/2)) as soon as U>=exp(C1 L^(2/3)(log L)^(1/3)) for C1
sufficiently large. This saves half a logarithm over the RH cubical
bound for arbitrary weights |a_u|<=1 on a SINGLE thin family. For
U>=Y^eta we obtain O_eta(sqrt(k) Y L^(5/2)) through k<=L, and
  Pr( |S(floor(UY/u))| > z Y L^(5/2) ) <= C_eta exp(-c_eta z^2)
for z>=0, using Markov optimized over k and the trivial cubical
bound above its range. No uniform pointwise saving is concluded.
The constant-weight first moment in BlueSignedDilations is much
smaller when signs are not taken.

## Fourier shells

Take t=exp(-1/Y), r and P from BlueSignedDilations section 3.
For R=UY/u, N=floor(R), and e(x)=exp(2 pi i x), we have
 S(N) exp(-N/Y)
   = int_{-1/2}^{1/2} P(alpha)^2 e(R alpha)/(1-t e(-alpha)) d alpha
       +O(Y L).
Indeed coefficient extraction with N instead of R is exact since
r=1 for n<=Y. The phase replacement costs O(|alpha|) against a
denominator of modulus comparable to 1/Y+|alpha|; hence the error
by Parseval and sum_{n<=2Y} Lambda(n)^2 << Y L. In particular no
smoothness assumption on the original integer center is needed.

The portion Y|alpha|<1 costs O(Y); on the paired shell
2^m <= Y|alpha| < 2^(m+1), m=0,...,floor(log_2 Y), the total
variation of the complex density P^2/(1-t e(-alpha)) is
<= C0 Y(m+1)^2 by the RH window estimate in BlueSignedDilations
section 3, i.e. the integral of its modulus, not a derivative.
Intersect shells with |alpha|<=1/2. Divide all shell contributions
by the same C2 Y L^2, C2 large. They are real numbers x_m(u)
in [-1,1] by conjugate symmetry. More precisely each has the form
  x_m(u)=int e(U y/u) d nu_m(y),
where the total variation norm of nu_m is <=1 and its support
lies in 2^m<=|y|<=2^(m+1), by y=Y alpha.

Split the m into even and odd classes. In either class for every
nonempty set A of DISTINCT indices with largest m we have
  |E prod_{a in A} x_a(u)| <= C3 [exp(-c3 D) + 2^(-m)].             (2)
Indeed the sum b of the chosen y's has magnitude in
[2^m/3,3*2^m] because the smaller absolute frequencies sum to
at most 2^(m+1)/3. Apply Y. Suzuki, arXiv:1811.02556 Lemma 3,
https://arxiv.org/pdf/1811.02556 to the reciprocal sum with
Q=U|b|, conjugating if needed; the normalized bound is
O(exp(-gamma (log U)^3/(log Q)^2)+U/Q). Here log Q<=L+log U+O(1);
if Q<4 the second term of (2) covers the trivial estimate.
Integrate against the product measures.

## Multilinearization without repeated frequencies

For fixed u sample independent signs Z_m with means x_m(u).
Conditional Jensen bounds (sum x_m)^(2k) by the conditional mean
of (sum Z_m)^(2k). In the latter expansion the product for a tuple
reduces EXACTLY to prod_{a in A} x_a, where A is the set of indices
occurring an odd number of times. Thus (2) is used only with
distinct indices, even when original frequencies repeat.

Write M<=C4 L for the number of indices in the class. Empty A
costs at most (2k M)^k by pairing positions. The exponential
part of (2) for nonempty A costs <=C3 M^(2k) exp(-c3 D).
To sum the second part, put r=|A|. Mark one position for each odd
index, in increasing index order, at cost at most (2k)^r. Pair
the remaining positions with equal labels at cost at most
(2k M)^(k-r/2). Summing over possible sets A costs only
   sum_{m>=r-1} binom(m,r-1) 2^(-m) = 2
after including 2^(-max A); here we even allow indices of both
parities in counting the sets. The marked-position count may
overcount, which is harmless. Since r<=2k and k<=L, summing
  2 (2k)^r (2k M)^(k-r/2)
over nonzero even r costs at most (C5 k L)^k. Taking roots, adding
the two classes by Minkowski, restoring the normalization and
using exp(N/Y)<=e proves (1). If U>=Y^eta then D>>_eta L and
sqrt(L/k) exp(-c D/k) is bounded, proving the stated version.

