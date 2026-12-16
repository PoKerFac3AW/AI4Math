# Resonant frequency band: reduction to genuinely large divisors under RH
Paper proof for the **completed, unrestricted** top square. Use the
notation of CompleteTopRH4H.md, especially (2) there. This reduction
precedes the frequency cut. It does not treat coprimality masks.

## Statement
Let 0<delta<1/8 be fixed and V=N^{1-8delta}. Define the large-divisor
sequence on 1<=B<=N by
  P_big(B)=sum_{u|B,u>V} mu(u) E(N/u;u),
  E(y;u)=L(y;u)-I rho(u).
At the expense of O_delta(N^{1-delta/2}) in the contribution on
  |t|<=N^delta/H,                                         (A)
one may use P_big on **both** sides of (2) after subtracting an
exactly annihilated constant from P *before* Fourier analysis.
This includes the natural scale |t|~1/H with the real endpoint
corrections. Every surviving B=b u now has b<N^{8delta}. The other
frequencies are not eliminated by this reduction. All analytic
bounds in this note assume RH.

## 1. Two uniform Dirichlet polynomial estimates
Write eps for an arbitrarily small fixed positive number. All estimates
with N^eps may absorb fixed powers of log N and are uniform for
1<=U0<=N, U0<U1<=min(2U0,N), |tau|<=N^8. We claim
  |sum_{U0<u<=U1} mu(u) E(N/u;u) u^{-i tau}|
                  <<_eps U0 N^{-1/2+eps}.                 (B)
For u=1 the same one-point bound follows from the elementary
squarefree count. Here and below use the elementary truncated Perron
bound and RH subpower bounds justified in CompleteTopRH4H.md, taking
the fixed distance c>0 from critical lines and the growth exponent r
sufficiently small in terms of eps, with c<1/4.

To see (B), first replace L by the count with weight 1/s of
squarefree s coprime to u on N/2<su<=m, for an integer m<=N
at least floor(N/2). Its centered main term is
rho(u) log((m+1/2)/(floor(N/2)+1/2)). Indeed in the w variable use
  sum_{(s,u)=1} mu(s)^2/s^{1+w}
    = zeta(1+w)/zeta(2+2w) prod_{p|u}(1+p^{-1-w})^{-1}.
Use the two Perron endpoints m+1/2 and floor(N/2)+1/2, starting at
Re w=2 with height N^16. The product of zeta factors is regular
in Re w>=-1/2+c except for the pole at w=0. The difference of
endpoints divided by w is regular there, and the resulting residue
is exactly the centered main term above. At Re w=-1/2+c the zeta
quotient is <<N^{O(r)}, away from the pole. Keep the u sum inside
the integral. For each such w the needed estimate is
  sum_{U0<u<=U1} mu(u) u^{-i tau-w} prod_{p|u}(1+p^{-1-w})^{-1}
               << U0^{1/2+c-Re w} N^{O(r)} log N.
Indeed the Dirichlet series in z for mu(u) times the displayed
local product, without u^{-i tau-w}, is
  zeta(z)^{-1} prod_p (1-p^{-z}/(1+p^{-1-w}))/(1-p^{-z}).
The product is uniformly bounded for Re z>=1/2+c as the local
increments are O_c(p^{-1-2c}). Incorporate u^{-i(tau+Im w)} by
translating the argument of the entire series. Take each real cutoff U0,U1 at its floor plus 1/2.
Perron from 2 to
1/2+c with height N^24, no pole, yields the stated estimate after
partial summation against u^{-Re w}. Truncation errors are negligible:
the absolute coefficient series at 2 is bounded uniformly in w by
the convergent product with factors 1+p^{-2}/(1-p^{-1/2-c});
the height is a fixed power of N, so the translated zeta bounds
still cost N^{O(r)}.

On the horizontal outer contour the finite product at u is
O_c,eps(u^eps), by splitting off finitely many small primes. Even
summing over u trivially, the horizontal and truncation errors are
O(N^{-8}) by the chosen heights and small r (outer half-integer
cutoffs give log spacing >>1/N for integer su). On the new vertical
line the endpoints contribute O(N^{-1/2+c}) and the inner sum costs
O(U0 N^{O(r)} log N); integration against 1/|w| costs another log.
This proves (B) for the centered 1/s sum. Ordinary partial summation
against log(N/(su)) on the interval restores the desired weight.
For precision, for each real endpoint x in [N/2,U] the replacement
of floor(x)+1/2 and floor(N/2)+1/2 by x,N/2 changes the density
logarithm by O(1/N), costing O(U0/N) in total. The continuous main
term after weighting is exactly I rho(u). This completes (B).

A second estimate, for z=c+i tau and X0 a positive half-integer in
[1,2N+1], is
  |sum_{b<=X0} b^{-z} - X0^{1-z}/(1-z)|
                          <<_eps X0^{1/2} N^eps.           (C)
Apply Perron to zeta(z+w) with w initially on Re w=2, height N^16.
Moving to Re w=1/2+c crosses only w=1-z; the horizontal sides
are far from this pole. The residue gives the subtracted term
and the new integral gives (C) by RH, taking c,r small as above, absorbing X0^c into N^eps.

## 2. The centered hyperbola bound
Uniformly in integers 0<=m<=N, (B) and (C) imply
  |sum_{U0<u<=U1} mu(u) E(N/u;u)
                       (floor(m/u)-m/u)| <<_eps sqrt(U0) N^eps.    (D)
Put x=m+1/2, X0=ceil((N+1)/U0)+1/2. In particular x/u<X0.
The difference floor(m/u)-x/u equals
  (1/(2 pi i)) integral_{Re z=c} (x/u)^z
       [sum_{b<=X0} b^{-z} - X0^{1-z}/(1-z)] dz/z .
Use symmetric truncation at height N^8. For the discrete sum,
there is no equality x=bu, and log spacing is >>1/N, so the
total error even after summing u,b is O(N^{-3}). For the continuous
term the identity follows by Perron inversion of the indicator
integrated in b from 0 to X0, or by residues at z=0,1: with x/u<X0
the value is x/u from the pole at 1, closing to the right. Its
tails are absolutely O((x/u)^c X0^{1-c}/N^8).
After summing over u, use (B) with imaginary part Im z and partial
summation against u^{-c}, and use (C). Apart from N^eps the product
bound is
  U0 N^{-1/2} * sqrt(N/U0) = sqrt(U0).
The factor x^c and logarithmic cost are absorbed by choosing the
auxiliary exponents small enough. Replacing x by m in the continuous
term costs O(1) by boundedness of E. This proves (D).

## 3. Exact constant removal and the frequency comparison
We have the exact decomposition
  P(B)=P_big(B)+P_small(B)+c0,
  c0=sum_{u<=V} mu(u) E(N/u;u)/u,
  P_small(B)=I/zeta(2) prod_{p|B} 1/(p+1)
        +sum_{u<=V} mu(u) E(N/u;u) [1_{u|B}-1/u].
The first product has sum over B<=N of O_eps(N^eps): insert (N/B)^eps
and sum the convergent Euler product. Dyadic summation of (D) gives
uniform partial sums of P_small of size O_eps(sqrt(V) N^eps).
By (B) and partial summation, c0<<_eps N^{-1/2+eps}. Thus (3) of
CompleteTopRH gives uniform partial sums of P-c0 and P_big both
of size O_eps(sqrt(N) N^eps).

Crucially, replace P by P-c0 in the **whole** physical square first:
for i>Y>=2h every i-d is positive and both halves have length h.
The Haar output is therefore unchanged at each such i<=N. This
operation is not justified by a claim that c0 vanishes on a particular
subarc. Also |c0|=O(1), so the earlier high frequency bound still
applies to the modified sequence. Now form (2) with the modified
sequence; the same omitted R_h^2 terms have zero coefficient.

On (A), 1+N|t|<<N^delta (1+log N)^2 by the frozen choice of H.
Partial summation gives |F_small|<<sqrt(V) N^{delta+eps},
|F_big| and |F_modified| <<sqrt(N) N^{delta+eps}, and the analogous
bounds for R_h with an extra factor h. Use |K|<<H, |D_h|<=2h,
sum_h h<=2H. Expanding the difference of the two versions of (2),
each term has at least one small factor, so its integral over (A)
is bounded by
  O_eps(sqrt(N V) N^{3delta+eps}) = O_eps(N^{1-delta+eps}).
Choosing eps<delta/2 proves the assertion. In particular there is a
power saving in the contribution of small divisors at the actual
resonant scale, without claiming a logarithmic bound on the remaining
two large-divisor factors.
