# All-scale and all-frequency strengthening: two genuinely large divisors
Paper proof, under RH; for the **completed unrestricted** top square.
This strengthens the frequency-local result of ResonantSmallDivisors.md.
Only estimate (B) in section 1 of that note is needed, not (C) or (D).
The inversion argument below follows the single-sequence method of
FullSquareMellin.md section B, supplied here for this new polynomial.

Let 1<=V<=N be real. In physical space decompose, exactly on 1<=n<=N,
  P(n)=D0(n)+A_V(n)+B_V(n),
  D0(n)=I/zeta(2) prod_{p|n} 1/(p+1),
  A_V(n)=sum_{u|n,u<=V} mu(u) E(N/u;u),
  B_V(n)=sum_{u|n,V<u<=N} mu(u) E(N/u;u).
In particular A_N=A_V+B_V. This is inclusion-exclusion on the
density part of L, with E defined as in ResonantSmallDivisors.md.
For all integers 1<=h<=N/2 and every fixed eps>0 the following bounds hold:
  sum_{2h<i<=N}|H_h A_V(i)|^2 <<_eps h V N^eps,             (1)
  sum_{2h<i<=N}|H_h D0(i)|^2  <<_eps h N^eps.               (2)
Here H_h f(i)=sum_{0<=d<h}(f(i-d)-f(i-h-d)).
The second bound is immediate: the sum of |D0| through N is O_eps(N^eps)
by the Euler product in section 3 of ResonantSmallDivisors; the Haar
vector of each unit atom has Euclidean norm at most sqrt(2h). In
all uses of eps we may choose the initial exponents arbitrarily small.

## Mellin proof of (1)
Extend A_V to every positive integer by the displayed divisor formula.
Its Dirichlet series is zeta(z) J_V(z) with the polynomial
  J_V(z)=sum_{u<=V} mu(u) E(N/u;u) u^{-z}.
For sigma=1/2+c, c>0 small fixed, estimate (B) by partial summation
on dyadic intervals gives, at |t|<=N^8,
  |J_V(sigma+it)| <<_eps N^eps sqrt(V/N).
Indeed each block U0 contributes at most N^{-1/2+eps} U0^{1-sigma},
with the same estimate for u=1. Thus for F(z)=zeta(z)J_V(z),
  |F(sigma+it)|^2 <<_{c,eps} (V/N) N^eps,   |t|<=N^8,      (3)
using RH. At larger height the elementary bound for J_V by O(sqrt(V))
and the same RH estimate on zeta give
  |F(sigma+it)|^2 <<_{c,eps} V (1+|t|)^eps.                (4)
No high-moment estimate at a moving distance to the critical line
is used. Constants here can depend on fixed c.

Write Z=N+1, T=Z/h and S(x)=sum_{n<=x} A_V(n)-J_V(1)x.
By Perron inversion for Re z>1, followed by a contour shift to sigma,
  S(x) = (1/(2 pi)) integral_R F(sigma+it) x^{sigma+it}/(sigma+it) dt
a.e. in x>0. To justify the formula, test against a smooth compactly
supported function of x>0. Its Mellin transform decays rapidly,
so the move crosses just the simple zeta pole with the stated linear
residue (or no pole if the residue vanishes). Equations (3),(4) give
an L^2 inverse for S(x)/x^sigma against dx/x, proving the a.e.
identity. Values at integers are not needed.

Let S_hi and S_lo be the parts |t|>T and |t|<=T. By Plancherel,
  integral_0^Z |S_hi(x)|^2 dx
     << Z^{2sigma+1} integral_{|t|>T} |F(sigma+it)|^2/t^2 dt
     <<_{c,eps} Z^{2sigma+1} (V/N) N^eps / T.
Taking the internal eps<1/2, the portion |t|>N^8 contributes O(V N^{-8+8eps}) inside the integral
and is absorbed since T<=N+1. The derivative of the low part obeys
  integral_0^Z |S_lo'(x)|^2 dx
     << Z^{2sigma-1} integral_{|t|<=T} |F(sigma+it)|^2 dt
     <<_{c,eps} Z^{2sigma-1} (V/N) N^eps T.
The use of Z^{2sigma-1} here requires sigma>=1/2, as chosen.

On 2h<=x<=Z use Delta_h^2 S(x)=S(x)-2S(x-h)+S(x-2h).
Translation and the triangle inequality cost at most 16 times the
squared norm of S_hi; for S_lo the integral of the squared second
difference costs at most 4h^2 times the squared derivative norm by
Cauchy-Schwarz and translation. The residue J_V(1)x cancels exactly.
For i<=x<i+1 the resulting summatory difference equals H_h A_V(i).
This proves (1) with loss N^{2c+eps}, hence with any prescribed
epsilon loss by taking c and eps sufficiently small.

## Transfer with every clip, both mixed terms and every shift
Let C_Y(f,g;M)=sum_{Y<i<M-Y} H_h f(i) H_h g(M-i) where Y>=2h and
M<=N. By (1),(2) the clipped Euclidean norm of P-B_V is at most
O_eps(sqrt(h V) N^eps); those of P and B_V are at most
O_eps(sqrt(h N) N^eps) by also taking V=N in (1). Reflection merely
permutes the indices on this range. Hence by the exact identity
  C_Y(P,P;M)-C_Y(B_V,B_V;M)
    = C_Y(P-B_V,P;M)+C_Y(B_V,P-B_V;M)
and Cauchy-Schwarz the difference is
  O_eps(h sqrt(N V) N^eps).                               (5)
This includes boundary rows without a cutoff replacement, for each
M=N,N-h,N-2h. The actual common Y average has mass one. Multiplying
by 11,8,2 and dividing by 12h, then summing over O(log N) dyadic
layers, costs O_eps(sqrt(N V) N^eps), absorbing the logarithm.
In particular for fixed 0<delta<1, V=N^{1-delta}, that last bound is
  O_delta(N^{1-delta/4}).
Thus after the comparisons for the completed square the remaining
sequence on both sides may be taken to be
  B_V(n)=sum_{b u=n, b<N^delta, u>N^{1-delta}} mu(u)
    [sum_{N/(2u)<s<=U/u,(s,u)=1} mu(s)^2 log(N/(us))/s
                                          - I rho(u)].
Here s<N^delta as well. The cutoff u>N^{1-delta} must be retained
in addition to the short cofactor restriction. No coprimality
between the two sides is imposed or inferred. This does not show
that the remaining large-divisor square has the required bound,
and the constants do not permit taking delta to zero with N.
