# A fixed-centre obstruction on actual two-prime support

This is a counterexample to an envelope-only proof strategy, NOT
to the frozen theorem. It uses ordinary RH only for one-variable
prime errors. No freedom of signs is needed: the modification is
just a real 0/1 mask on each prime variable. The mask on the long
prime can have asymptotic density 1/2 inside the tested intervals.
It is common to every shell and every column.

Let K be large, L=log K. Fix a nonzero nonnegative smooth b supported
in a small interval about 1/2 inside (.4,.6), symmetric about 1/2.
Take a smooth weight phi on [1,2], not identically zero. On positive
frequency shells use
 S_j(m)=sum_n b(n/K) C_j(n) e(mn/K),
 E_M(S)=integral_[M,2M] |S|^2 dm/M,
 B_M(S,T)=integral_[M,2M] phi(m/M)e(-m) S(m) T(m) dm/M,
e(v)=exp(2 pi i v). A phase below can ensure a positive real part,
so reflection to the negative side with the conjugate multiplier
works as well, including for a purely imaginary nonzero weight.

Take all doubled Y_j within [K^.09,K^.10], and doubled frequencies
M within [K^.11,K^.12]. Both lists have size comparable to L.
There are common sets of primes Q,P such that
 C_j(n)=sum_{yp=n, Y_j<=y<2Y_j, y in Q, p in P} log p
satisfies simultaneously at these actual positive shells
 E_M(sum_j u_j S_j) << K L sum_j |u_j|^2        for every vector u,
 Re B_M(sum_j S_j,sum_j S_j) >> K L^2.                              (1)
Thus the signed sum over these shells is at least a constant
times K L^3. The same upper bound holds with fixed bounded shell
enlargements. In VaughanTrueFrame all the selected y have z(y)=1
and lie between the removed tails (choose U<=K^.01). Every pair has Y_j Y_k<=K^.5,
far outside the large-cofactor-product estimates. Also p>=c K^.90,
so no short-prime cut up to sqrt(M) or sqrt(K) acts on these long
prime variables. This realizes the full remaining logarithmic loss
at ONE fixed centre, inside a specific balanced sector. It does
not localize the loss of the genuine coefficients to this sector.

## 1. Separated prime supports and the common mask

Choose one prime q_j in [Y_j,1.05Y_j] by the prime number theorem.
Let Q consist of these primes. Put P_j=K/q_j. The intervals
I_j=[.4 P_j,.6 P_j] are disjoint, since neighboring q_j have ratio
at least 2/1.05. Thus on the support of b only p in I_j matters
for column j, and choosing P separately on I_j defines a single
ordinary arithmetic set. Fix v0 in (1,2) where phi(v0) is nonzero;
write m_M=v0 M and choose alpha with
                  exp(i 2 alpha) phi(v0)=|phi(v0)|.
Independently retain p in I_j with probability
  1/2 + 2 sum_M sqrt(K M)/P_j cos(2 pi m_M p/P_j-alpha).
This lies in (0,1) since P_j>>K^.90 and the sum of the amplitudes
is O(K^(-.34)). All weights after retention are unaltered log p.

Write F(t)=integral b(x)e(t x) dx. The one-variable RH prime number
estimate with partial summation gives, uniformly for |t|<=10 K^.12,
 sum_p log p b(p/P_j)e(t p/P_j)
     =P_j F(t)+O((1+|t|) sqrt(P_j) L^2).
Indeed remove the higher powers from the Chebyshev estimate,
then use the total variation bound for b(x)e(t x). For all modulated terms the error after multiplication by
their amplitudes is O(K^.235 L^2) in total, since P_j<=K^.91.
For the unmodulated 1/2 baseline instead use VaughanExtremeTail
section 3 at scale P_j with c_1=1: its normalized shell L2 norm
is O(sqrt(P_j) L). This also holds after discarding higher prime
powers, by the trivial bound O(sqrt(P_j) L) for their total mass.
Since F has rapid decay, on [M,2M] we obtain in normalized L2
             expectation S_j(m)
      = exp(i alpha) sqrt(K M) F(m-m_M)+O(K^.455 L^2).                (2)
Every other centre, including the conjugate ones and zero, is a
distance >>K^.11 from this interval. Here the phase sign follows
by expanding the cosine: its negative frequency term has coefficient
exp(i alpha)/2. For enlarged shells a bounded number of nearby
centres may remain; their combined normalized L2 norm is still
O(sqrt K) on any fixed enlargement bounded away from zero.

## 2. A single deterministic choice

For each m the variance is O(P_j L) by independence, bounded
weights, and the prime number theorem. Thus the expected normalized
energy of S_j minus its expectation is O(K^.91 L). By Markov and
a union bound over O(L^2) pairs, there is a single choice for
which every such energy is <=K^.94, also on any one fixed
enlargement. If desired the density assertion follows on the
same event with probability tending to one by Chebyshev applied
to prime counts in the O(L) disjoint intervals. No averaging of
the final assertion in K is being made.

Consequently every S_j is the same main term in (2) up to
O(K^.47) in normalized L2 norm. Its energy is O(K) by Plancherel.
Triangle and Cauchy give the first inequality in (1). On its
own the common main term contributes to B_M
 K exp(i 2 alpha) integral phi((t+m_M)/M) e(-t) F(t)^2 dt.
Symmetry makes e(-t) F(t)^2=|F(t)|^2. Replacing the multiplier
by phi(v0) costs O(K/M) by smoothness and rapid decay. The real
part is therefore K |phi(v0)| integral |b|^2 + O(K/M).
All errors from (2) and the deterministic choice cost O(K^.97)
per matrix entry by Cauchy. Summing over the square of the list
of columns proves (1).

## Scope

The masks are deliberately tuned to K. The genuine problem has no
such freedom and this example need not satisfy the exact unrestricted
Vaughan identities, full explicit-formula directions or a twisted
prime estimate at each chosen centre. In particular this does not
rule out using arithmetic of the full prime weights. It rules out
saving the missing log from the frame upper bound, the currently
covered product regions, prime support, positivity, and separability
alone, even with one common fixed mask and the true signed phase.
