# Complete top square: exact kernel and removal of two frequency bands
Paper argument. In this note the square is **all** N/2 < q,r <= U
including equal and noncoprime denominators after comparison costs.
This must not be applied as a separable formula to the coprime
masked square. Nor does it address the other denominator ranges.

Take lambda=1+log N, largest dyadic scale H=2^{L-1}, X=2H+1,
X<=Y<=2X, X lambda^2 <=N, and 2Y+6H-2<N (automatic asymptotically).
Each Y is a common clipping endpoint for the entire dyadic sum;
one may average the resulting statements over the actual shifts of Y.
The top amplitude in physical space at 1<=B<=N is
  P(B)=sum_{N/2<q<=U} mu(q) log(N/q) c_q(B)/q
      =sum_{u|B} mu(u) L(N/u;u).
Here theta=U/N lies in (1/2,1], and
  L(y;w)=sum_{y/2<s<=theta y,(s,w)=1} mu(s)^2 log(y/s)/s.
This follows from c_q(B)=sum_{u|q,u|B} u mu(q/u) and q=us.
Use the squarefree discrepancy estimate proved in DeltaFirstMerged,
section 5, with I=integral_{1/2}^theta log(1/x) dx/x,
rho(w)=zeta(2)^{-1} prod_{p|w} p/(p+1), R0(w)=prod_{p|w}(1+p^{-1/2}).
The density I rho(u) in L contributes exactly
  I/zeta(2) prod_{p|B} 1/(p+1),
while the discrepancy contributes in absolute value at most
  const * sqrt(B/N) R0(B) prod_{p|B} (1-p^{-1/2})^{-1}.
The latter multiplicative majorant after removing sqrt(B/N) has
bounded second moment on average: expand its square over squarefree
divisors with nonnegative local increments O(p^{-1/2}), then count
multiples. In particular, uniformly for all Z<=N,
  sum_{B<=Z} |P(B)|^2 << Z,    sum_{B<=Z}|P(B)| << Z.         (1)

## Exact clipped representation
Use z=e(t), |t|<=1/2. Let sign_h(d)=1 for 0<=d<h and -1 for h<=d<2h,
zero otherwise. Write
  D_h(z)=sum_d sign_h(d) z^d=(1-z^h)^2/(1-z),
  F(z)=sum_{Y<B<=N} P(B) z^B,
  R_h(z)=sum_{1<=B<=Y} P(B) z^B sum_{Y+1-B<=d<2h} sign_h(d) z^d.
The actual clipped Haar output has generating polynomial D_h F+R_h
through index N, since precisely B+d>Y survives and Y>=2h. Therefore
the complete square equals the coefficient at z^N of
  sum_{h dyadic<=H} S_h(z) [D_h(z) F(z)+R_h(z)]^2/(12h),
  S_h(z)=11+8z^h+2z^{2h}.
The R_h^2 terms have zero coefficient **before splitting frequencies**:
the raw support of R_h is <=Y+2h-1, and including S_h its squared
term has degree <=2Y+6h-2. Thus use 2Y+6H-2<N, which follows for
large N from the displayed lambda assumption. The exact expression
to estimate is the Fourier coefficient of
  K(z) F(z)^2 + 2 F(z) sum_{h dyadic<=H} S_h(z) D_h(z) R_h(z)/(12h).  (2)
This retains the one-sided corrections at the physical edges.

## Exact telescope and frequency cuts
Let G(x)=22-36x+18x^2-4x^3. Since
  (1-x)^4(11+8x+2x^2)=G(x)-G(x^2)/2,
  K(z)=sum_h S_h(z)D_h(z)^2/(12h)
      =[G(z)-G(z^{2H})/(2H)]/[12(1-z)^2].
The polynomial K has a double zero at 1, hence both the zeroth and
first signed moments of its coefficients vanish. Its support ends
at 6H-2. In particular on 2<=s<2H the coefficient is
1-11(s+1)/(12H). On the circle, |D_h|<<min(h^2 |t|,1/|t|);
summing the two geometric tails at h~1/|t| yields
  |K(e(t))| << min(H^3 |t|^2,1/|t|).
By Parseval and (1), ||F||_2<<sqrt(N), ||F||_infty<<N.
Likewise ||R_h||_2<<h sqrt(Y) by summing the 2h separately shifted
coefficient vectors, and ||R_h||_infty<<hY. All integrals below
are with normalized dt, with the Fourier coefficient phase e(-Nt).

For |t|>=lambda^{-2} the first term of (2) costs O(N lambda^2).
By Cauchy-Schwarz the second costs
  O( lambda^2 sum_h sqrt(N) h sqrt(Y)/h )
    << lambda^3 sqrt(NY) << N lambda^2
because Y<=2N/lambda^2 and there are O(lambda) layers.
For |t|<=eta=lambda/H^{3/2}, the first term again costs O(N lambda^2)
by Parseval. The second term is bounded using the infinity norms by
  O( N Y sum_h h^2 integral_{|t|<=eta}|t| dt )
    << N Y H^2 eta^2 << N lambda^2
since Y<=2(2H+1). If the two bands meet, simply use a disjoint split.
Thus for the full square even with the endpoint corrections it suffices
to estimate (2) in the intermediate band
  lambda/H^{3/2} < |t| < 1/lambda^2.
The argument is not an estimate of that remaining band. In particular
the zero moments at t=0 alone do not give square-root cancellation
near |t|~1/H. The removal of R_h^2 was a whole-coefficient identity;
no claim is made about the integrals of that isolated term on subarcs.
