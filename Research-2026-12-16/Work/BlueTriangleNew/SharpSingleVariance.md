
# Single-centre variance without any equidistribution assumption

Paper reduction for T times an arithmetic polynomial. In the notation
of SharpTranslateFourth suppose A^2<=N<=A^3, K=A/H between 1 and
A^.6, X=4 K R<=A^(2-eta) for some fixed eta>0 and R>=1. Write
 L=log(2A), U=sum_{r<=R} |b_r|^2, B(chi)=sum_{r<=R} b_r chi(r).
Assume sum tau(r)|b_r|^2<=L^C U for fixed C, and that the ordinary
prime sieve controls B and its additive twists:
  sum_{p~A} log p sum_{a=1}^{p-1}|G(a/p+beta)|^2 << A^2 U,
  G(alpha)=sum b_r e(r alpha).                                     (1)
For (1) and its variant b_r -> (r/R)b_r it suffices, for example,
that sum tau(r)|b_r|^2<<U, by SharpSparsePrimeSieve section 4:
the proof is additive before passing to multiplicative characters.
One can use a common mass upper bound in place of U throughout.

## 1. Positive sampling

Poisson gives T/sqrt(H) up to a unit and bounded scalars as a
k polynomial. Split the two signs by Cauchy, and separate p/A
by Fourier expansion with rapid tails, using a compact extension.
For each resulting bounded smooth v_k supported on K/2<=k<=4K
we need, by the Gauss conversion, to bound
 A^(-2) sum_{p~A} log p sum_{a=1}^{p-1} |F_p(a/p)|^2,
 F_p(alpha)=K^(-1/2) sum_k v_k e(k N/p) G(k alpha).               (2)
Here a reversal of N is allowed. For the exact reduction it is
enough that |v_k|<=1, as the Fourier coefficients can be normalized
by their summable decay. A Fourier series only in p/A preserves
smoothness in k/K if needed. A bound O(U) for (2) gives
             integral |T B|^2 dmu << A H U.
We do NOT insert a=0 in (2).

Let W be nonnegative smooth supported on [-1,1], >=1 on
[-1/2,1/2], and w_X its periodization at width 1/X with factor X.
By the local one-dimensional Sobolev inequality |F_p(a/p)|^2
is at most a constant times the integral against w_X(alpha-a/p)
of |F_p|^2+|F_p'|^2/X^2. The second polynomial divided by 2 pi i
has exactly the same form with v_k -> k v_k/(4K), b_r -> r b_r/R.
It thus suffices to treat the first term for both inputs. Put
 D_p(alpha)=sum_{a=1}^{p-1} w_X(alpha-a/p),
 E={alpha: distance to some such a/p <=1/X}.
These are actual nonzero samples, so E has the exact rational
holes: for (c,d)=1, d<A, any alpha in E satisfies
        ||alpha-c/d|| >= 1/(2A d)-1/X.
No derivative of a major-arc indicator will be taken.

## 2. Exact L2 dispersion

Put m_p=(p-1) integral W. For every integer j,
 V_j(alpha)=sum_{p~A} log p e(j N/p) (D_p(alpha)-m_p),
             integral |V_j|^2 << X A^2 L.                         (3)
Indeed the constant Fourier coefficient vanishes. The coefficient
at nonzero n is
  What(n/X) sum_p log p e(j N/p) (p 1_{p|n}-1).
For |n|<A^2 there is at most one prime divisor in the range.
The -1 term costs O(A^2 X) by Chebyshev and rapid decay. The
divisor term costs at most
  O(sum_p (p log p)^2 X/p)=O(A^2 L X),
since the sum of (1+|n|/X)^(-2) over nonzero multiples of p is
O(X/p). For |n|>=A^2 use arbitrary rapid decay and the trivial
O(A^2) coefficient bound before What; the fixed margin eta
makes this negligible. This proof does not count primes in
short intervals of {N/p}.

## 3. Constant mode and the k diagonal

Define
 S_j(alpha)=K^(-1) sum_{k-k'=j} v_k conj(v_k') G(k alpha) conj(G(k' alpha)).
Before separating j the sum of the m_p terms over E is nonnegative,
so extend it to the whole circle. There the k=k' terms cost
O(A^2 U). The other terms have exact support kr=k'r' after
integration, so SharpTranslateFourth (2) by partial summation
saves a fixed power in A from the p sum with j!=0. In fact
 |N j|/A is between A and 4 A^2.6;
the normalization m_p/A is of bounded variation. The remaining
absolute sum is <=
 sum_n (K^(-1/2) sum_{kr=n} |b_r|)^2
   <= K^(-1) sum_{k,r} tau(k) tau(r)|b_r|^2 << L^(C+1) U,
so the saving suffices.

The j=0 portion of the centered terms is bounded above by the
positive contribution with D_p in place of D_p-m_p. For each k
write alpha=a/p+beta, permute residues by multiplication by k
(which is smaller than p), and apply (1) with twist k beta.
The integrated result is O(A^2 U). This works also for the
derivative inputs. Thus no fourth-power bound on a single
G(k alpha) is required.

## 4. Exact remaining requirement

For all or part of the off-diagonal contribution the normalized
variance term is
          A^(-2) sum_{j!=0} integral_E V_j(alpha) S_j(alpha) dalpha.
By (3) and Cauchy this costs at most
    C sqrt(K X L)/A * (sum_{j!=0} integral_E |S_j|^2)^(1/2).       (4)
In particular a sufficient threshold for the part retained is
       sum_{j!=0} integral_E |S_j|^2 << A^2 U^2/(K X L).
This is a sufficient condition, not asserted for the full S_j.
There are two exact ways to remove some pairs first.

* One may discard a symmetric family of pairs of uniformly bounded
degree at each alpha, even if it depends on alpha. Their contribution
to the centered expression costs O(A^2 U) before normalization
by 2|x y|<=|x|^2+|y|^2 and the two diagonal bounds in section 3.
* If a family is estimated directly with D_p before subtraction,
its m_p part must also be controlled to use (4) on the rest.
One sufficient arrangement is an alpha-dependent partition of
the k's into disjoint groups and removal of all pairs within
the same group. For an UPPER bound, their total m_p contribution
including the diagonal is nonnegative. The remaining m_p part is
therefore bounded ABOVE by the full m_p bound, with no extra
Fourier or derivative costs. Alternatively one can bound the
removed m_p off-diagonal below by minus the diagonal if its
matrix completed with the diagonal is positive semidefinite.

This reduction does not prove the remaining fourth-order estimate.
It preserves the actual phases at the prescribed centre throughout.

