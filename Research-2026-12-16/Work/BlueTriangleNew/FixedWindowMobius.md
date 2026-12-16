# Fixed-j physical short-window sieve past the square-root line

Paper-level estimate, independent of RH, PCC and GRH. The shifts here
are the ACTUAL integer psi windows in BlueShortBudget.short, with no
averaging in j, and not a surrogate distribution of the zeros.
This is an alternative to Central, not a proof of Central.

Let X=2^j >=4, L=log(2X), H=(XL)^(1/2). For h=2^m with 0<=m<j put

 R=R_h = H if h<=H, and (X h L)^(1/3) otherwise.
 V_R(n) = sum_{d|n, d<=R} mu(d) log(R/d),
 A_R = sum_{d<=R} mu(d) log(R/d)/d.
 Y_h(i) = sum_{i-h<n<=i} (V_R(n)-A_R).

Then, with an absolute constant,

 sum_h (Xh)^(-1) sum_{X<=i<2X} |Y_h(i)|^2 << L^2.             (1)

In particular (1) holds even though the cutoff passes sqrt X.
For the longest windows R can reach order X^(2/3) L^(1/3).

## 1. Exact reduction to a complementary Mobius transform

For n>1, sum_{d|n} mu(d) log(R/d) = Lambda(n), since the log R
term sums to zero. Every n occurring here exceeds X/2. Hence the
complementary centered window is EXACTLY

 Z_h(i) = -sum_{a<2X/R} sum_{d>R, i-h<a*d<=i} mu(d) log(d/R)
          - h(1-A_R).                                        (2)

No short-range coprimality, multiplicity, prime-power or endpoint
term has been suppressed. In particular A_R must not be replaced
by 1. The desired short-budget bound is equivalent to

 sum_{h>(j+1)^2} (Xh)^(-1) sum_{X<=i<2X} |Z_h(i)|^2 << L^2.   (3)

Indeed the original centered window is Y_h+Z_h, apply both directions
of |u+v|^2<=2|u|^2+2|v|^2, use (1) and the unconditional Lean theorem
BluePrimeWindow.small_cost. The remaining positive a are shorter than
2 sqrt(X/L) for every h, and shorter than 2 (X^2/(h L))^(1/3) for
h>H. Formula (3) suffices for the triangle via BlueUniformShort.triangle_log;
the converse from the triangle to (3) is NOT claimed.

## 2. An elementary bound on all rational amplitudes

Write e(t)=exp(2 pi i t). Finite divisor detection and collection
by reduced fractions give

 V_R(n)-A_R = sum_{2<=q<=R} b_q sum_{1<=a<q,(a,q)=1} e(an/q),
 b_q = mu(q)/q sum_{k<=R/q,(k,q)=1} mu(k)/k log(R/(qk)).

This expression includes nonsquarefree q with zero coefficient.
We have |b_q| << 1/phi(q), uniformly. To see this, for y>=1 the
identity sum_{k<=y} mu(k) floor(y/k)=1 gives
|sum_{k<=y} mu(k)/k|<=2. The harmonic convolution
sum_{k<=y} mu(k) H_{floor(y/k)}/k=1, together with
H_{floor(t)}=log t+EulerGamma+O(1/t), now gives
|sum_{k<=y} mu(k) log(y/k)/k| << 1.
Removing primes dividing q multiplies this bound by at most
sum_{r: p|r=>p|q} 1/r=q/phi(q), by the exact identity
mu(k) 1_{(k,q)=1}=sum_{r|k: p|r=>p|q} mu(k/r).

Also sum_{q<=Q} (q/phi(q))^2 << Q. Expand the square as the
squarefree divisor sum with local factor (p/(p-1))^2-1=O(1/p);
the average is bounded by the convergent product of 1+O(1/p^2).

## 3. Fixed X additive large sieve and the dyadic budget

For any selection of reduced fractions with denominators <=Q,
and any coefficients c_alpha, the energy on X<=i<2X of
sum c_alpha e(i alpha) is << (X+Q^2) sum |c_alpha|^2.
For completeness, in the dual direction take
P(t)=sum_{X<=i<2X} u_i e(it). On disjoint circle arcs of length
1/Q^2 about the fractions, each |P(alpha)|^2 is at most the local
average of |P|^2 plus the integral there of 2|P P'|. Sum, use
Cauchy and orthogonality to bound the derivative norm by 4 pi X
times that of P. Finite matrix duality proves the stated inequality.

Write D_h(alpha)=sum_{0<=r<h} e(-r alpha). Then |D_h(a/q)| is
at most min(h,q/min(a,q-a)). Consequently

 sum_h |D_h(a/q)|^2/h << q/min(a,q-a)

by two geometric series. For h<=H the coefficients b_q are the SAME
for every h. Apply the large sieve first to q<=sqrt X, then separately
to the intervals Q/2<q<=Q above sqrt X (clipped to q<=H).
The normalized squared norm in the direct sum over h and i is,
on the first part,

 << sum_{q<=sqrt X} q log(2q)/phi(q)^2 << L^2,

by section 2 and dyadic summation. On each later interval it is

 << (1+Q^2/X) L << (Q^2/X) L.

Add the NORMS of these later intervals, not their squared norms.
Their sum is << H sqrt(L/X)=L by the geometric progression, so
there is no loglog loss.

For h>H apply the same sieve to ALL q<=R_h for one h at a time,
now using sum_{a=1}^{q-1}|D_h(a/q)|^2 << q^2. The normalized cost is

 << (1+R_h^2/X) R_h/h << R_h^3/(Xh)=L.

There are O(L) such h, proving (1).

What remains: cancellation in (2), including the compensating mean.
Bounding the two pieces separately by absolute values is not justified.
No estimate of (3) or new zero correlation conjecture is assumed here.
