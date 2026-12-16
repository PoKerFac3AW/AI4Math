# Bilateral Mellin on the reflected EE block: the stationary volume

This is a test of a specific proposed estimate (separate absolute
negative half-moments after real stationary phase), not an impossibility
result for cancellation of the actual arithmetic factors. Paper only.
Notation as in DeltaFirstMixed.md section 4. After writing B=bu,C=cv,
take b=c=1, and, in the expansion of (u,v)=1, the term k=1. In a fixed
interior patch B/N near .60 and C/N near .40, when theta>=.9, the L L
part of E E with a=1 uses s=1,t=2. Its log weights are nonzero there;
the condition (uv,2)=1 belongs to the multiplicative coefficients.
The other density factors have separate Euler weights after imposing
coprimality. We are not asserting that all these pieces add positively.

## An actual discrete kernel, with all three Haar translations

Let h=2^j, T=N/h, T -> infinity, T<=sqrt N. Use the actual averaged
endpoints Y provided all Y<=N/3, a condition only needed to exhibit
this interior patch. Choose smooth nonnegative compact cutoffs f,g
inside (.58,.62),(.38,.42) respectively, positive near .60,.40; they
may include the corresponding log weights. Fix 1/2<=sigma<=.55. Set
 F_t(B)=f(B/N) B^(sigma-1+it),  G_s(C)=g(C/N) C^(sigma-1+is)
for positive arguments and zero otherwise. For Haar signs eta, set
 D_h F(i)=sum_{0<=d<2h} eta(d) F(i-d).
Consider
 K(t,s)=sum_{l=0}^2 w_l/(12h) sum_{Y<i<N-lh-Y}
                 D_h F_t(i) D_h G_s(N-lh-i),    w=(11,8,2).
For all large N the support removes the endpoint dependence exactly.
There is a fixed rectangle R about (.60,.40) in the positive quadrant
such that uniformly for (t/T,s/T) in R,
 |K(t,s)| is comparable to h N^(2sigma-1) T^(-1/2).                   (1)
In particular the absolute two-dimensional integral over TR is of
order h N^(2sigma-1) T^(3/2). At sigma=1/2 this is N sqrt(T).

Proof. Put x=i/N, t=T p, s=T q and retain the phases
 exp(iT Phi(x)), Phi(x)=p log x+q log(1-x),
and the constant phase N^(i(t+s)). After dividing by
h N^(2sigma-1+i(t+s)), the result is the mesh-1/N Riemann sum
of exp(iT Phi) times an amplitude supported in a fixed interior interval.
Uniformly in C^2, this amplitude equals
 f(x)g(1-x) [x(1-x)]^(sigma-1)
 H(p/x) H(q/(1-x)) P(exp(-i q/(1-x))) + O(1/T+1/h),
 H(z)=integral_0^1 exp(-izv)dv - integral_1^2 exp(-izv)dv,
 P(z)=(11+8z+2z^2)/12.
Indeed Taylor expansion of T p log(1-d/(Nx)) gives -p(d/h)/x
with error O(1/T), also after two x derivatives; similarly the
other side uses l+d'/h. The two one-dimensional signed Riemann
sums have error O(1/h). The total normalized discrete-to-integral
error is O(T/N) using the first derivative, which is o(T^(-1/2))
in the stated range. The limiting amplitude may replace the true
one at cost O(1/T+1/h)=o(T^(-1/2)).

The unique stationary point is x0=p/(p+q), with negative second
derivative of magnitude bounded above and below on this patch.
There both H arguments are p+q, near 1 and not a multiple of 2 pi.
Also |P(z)|>=1/12 on the unit circle. Shrink R so both cutoffs
are bounded below at (x0,1-x0). One-dimensional stationary phase
now gives the nonzero leading term
 exp(i T Phi(x0)-i pi/4) amplitude(x0) sqrt(2pi/(T |Phi''(x0)|))
with O(1/T) error uniformly by compactness. This proves (1).
The calculation includes the real Haar signs, but the Mellin kernel
is complex. Taking separate absolute values discards its phase.

## Consequence and exact limitation

Even if the separate L1 reciprocal-zeta averages on the two ranges
were bounded by absolute constants, applying them to |K| would
yield O(N sqrt(T)) at the critical size, not O(N log N) per shell.
The same obstruction is present if the two positive weights are
identically 1, so this is not solely a lack of sufficiently sharp
published negative moments. Cutting the stationary location into
sqrt(T) boxes does not fix the volume: the eligible ratio strip in
each box has area of order T^(3/2), and their union still covers a
fixed two-dimensional rectangle. The signed leading phase contains
 t log(t/(t+s))+s log(s/(t+s)), with mixed derivative -1/(t+s).
Using its genuine cancellation would require a bilinear estimate,
not the two separate absolute first moments. We do not deduce a
lower bound for the arithmetic bilinear sum, or a Chowla assertion.

For the published input see Bui-Florea-Heycock,
https://arxiv.org/pdf/2610.27591 , Theorems 1.1 to 1.3. Their small
shift estimate for 0<k<1/2 is a moment of order 2k, not order two.
For k=1 their stated sharp upper bound is available for shifts at
least C/(sqrt(log T) log log T); this is larger than the shift
1/log N required to avoid a growing N^(2sigma-1) factor here.

