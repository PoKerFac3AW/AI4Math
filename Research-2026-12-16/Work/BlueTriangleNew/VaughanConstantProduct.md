# Fixed-center signed correction on a constant-product family

Paper result under ordinary RH. Let L=log K, K^delta<=H<=sqrt K,
M=K/H and 0<=J<=log(sqrt(K)/H). Fix Y=H exp(J). Choose an
interval S of length comparable to L and a fixed U0 such that
  U0>=K^delta0, exp(s)/U0>=K^delta0, exp(s)<=H K^(-xi)   (s in S)
for fixed positive delta0,xi. Use normalized Lebesgue measure ds/|S|.
For each s keep the SAME linearly averaged Mobius cutoff of
VaughanVisibleBand with U1=exp(s) and V=Y exp(-s). In particular
the maximum allowed product stays Y for every s. Denote the two
terms of the exact decomposition by I_s and T_s.

At this fixed center, for any measurable weight |w|<=1 we have
  E(average_s w(s) I_s) << K (1+J)^3/L^2.                              (1)
For the actual symmetric signed product, with separate smooth
profiles allowed via the corresponding two mixed terms,
  average_s |B(f,f)-B(T_s,T_s)| << K (1+J)^(3/2).                     (2)
Thus for J<=L^(2/3) one can work at cost O(K L) with the average
of the original squares, the square of the averaged tail, or at
least half of the individual s choices (enlarge the constant).
There is no averaging over K, over the frequency scale, or over the
phases of the zeros. The conclusion does not hold by this argument
simultaneously for every cutoff. It does not bound the tail square.

## 1. Sparse dependence on s

As in VaughanVisibleBand the logarithm and constant terms are
negligible and all higher powers r=p^a, a>=2, cost O(K^(1-c))
in squared norm uniformly, also after weighted averaging by Jensen.
Keep the visible prime coefficients C_b(s), b>=H/3. For these
  C_b(s)=sum_{p|b,p<=V} log(p)/p F_{b/p}(s).
Whenever a prime p contributes, p>=H/(3 exp(s))>=K^xi/3, so each
fixed b admits a bounded number of possible p over the entire family.
For each one,
  log(b/p)<=s<=log(Y/p).
This interval has length log(Y/b)<=J+log 3. Thus C_b(s) vanishes
off a set of normalized measure O((1+J)/L), uniformly in b.
Cauchy on this support yields
 |average_s w(s) C_b(s)|^2 << (1+J)/L average_s |C_b(s)|^2.
Sum with weight b and apply VaughanVisibleBand section 1 at each s.
The resulting bound for the weighted sum is O((1+J)^3/L^2).
Since Y<=sqrt K the identical rational Gram estimate applies
after averaging: its centers Ka/b and profiles do not depend on s.
This proves (1).

## 2. Keeping the signed products

Choose w(s) to rotate B(f,I_s) to the nonnegative real axis, zero
when the product is zero. Fubini and the bilinearity of B give
 average_s |B(f,I_s)| = B(f,average_s w(s) I_s)
                     << sqrt(E(f)) sqrt(K) (1+J)^(3/2)/L
                     << K (1+J)^(3/2)
using E(f)<<K L^2 under RH. Use the other input profile as necessary.
The term average_s |B(I_s,I_s)| costs O(K(1+J)^2/L) by the
unaveraged estimate in VaughanVisibleBand. It is within the stated
bound since J=O(L). The exact signed expansion gives (2). Markov
gives the individual assertion. With w=1 the same argument and (1)
work for B(average T_s,average T_s), since (1+J)^3/L^2 is also
O((1+J)^(3/2)). The two choices of averaged square are distinct;
no identity between them is required.

A finite implementation is possible: take equally spaced s in S
with spacing comparable to 1, and normalized counting measure.
Each interval above contains O(1+J) grid points out of order L;
all inequalities are unchanged. With J<=sqrt L the earlier result
already gave the budget for every choice. For larger J this is a
genuine use of the variation in the Mobius and Lambda cutoffs.
These are analytic estimates; no Lean verification is asserted.
