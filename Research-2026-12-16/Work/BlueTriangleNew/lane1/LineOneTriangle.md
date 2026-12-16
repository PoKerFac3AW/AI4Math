# A deterministic Re=1 test that actually feeds the signed triangle

Paper implication under ordinary RH. Use LineOneExtractor.md,
MellinPairs.md and GammaResonances.md. The pointwise threshold in (1)
below is sufficient, not established here. In particular the already
proved unscaled prime nonalignment is not being counted as its proof.

Fix a smooth W equal to 1 on [-10,10], supported in [-11,11]. For each
large integer x put
 R_x(t) = sum_p (log p) p^(-1/2-it) W(log(p/x))
            - integral_0^infty y^(-1/2-it) W(log(y/x)) dy.
The subtraction of the polar integral is essential, even though the
prime weights are centered at large x. For the test of A(N) below,
K=ceil(exp(12) N), and every prime used is in (sqrt(K),K]. The only
scales used are x=N and x=ceil(N/2^j) for 0<=j<=2 log_2(log N).

A sufficient deterministic test for the frozen bound is
 |R_x(t)| << sqrt(log x)  for every large integer x and every
             1<=t<=2x/(log x)^2.                                    (1)
More precisely, define
 H(x)=1+integral_1^(2x/(log x)^2) |R_x(t)|^2 dt/t.
Writing L=log N, we prove for each large N
 |A(N)|/N << L^2 + sum_{0<=j<=2 log_2 L}
         2^(-j/2) sqrt(H(N) H(ceil(N/2^j))).                           (2)
This is a pointwise transfer to N. The integrated condition H(x)<<log^2 x
for **every x** also suffices but is not being assumed in (2).

## 1. Exact extraction from the magnitude, and the missing scale

Set D=log K, W_x(u)=D u exp(D u/2) W(Du-log x).
For large N its support lies in (1/2,1) for each scale above.
The left of LineOneExtractor (1), with W_x in place of W and L=D, is
  2 integral_R D/(2 pi) W_x_hat(Dv) log |zeta(1+i(t-v))| dv.
It equals the prime term of R_x plus the higher powers p^m with the
same log p coefficient. The powers cost O(1) uniformly: squares by
Chebyshev, m>=3 by O(x^(-1/6) log x) since there are O(log x)
possible exponents. Subtract the displayed polar integral, and (3)
of LineOneExtractor yields
 R_x(t) = -sum_gamma exp(i(gamma-t) log x) W_hat(t-gamma) + O(1).       (3)
Here W_hat(v)=integral W(w) exp(-ivw) dw. Indeed multiplying the
Re=1 test by u' exp(u'/2), u'=log y, cancels both 1/u' and
exp(-u'/2) in the zero term. The remaining trivial correction is
O(x^(-3/2)). The ordinates in (3) include both signs with multiplicity.
The unit count gives |R_x(t)|<<log(2+|t|) at **every** t, hence (1)
for log(2+|t|)<=sqrt(log x). On the rest this misses a square root of
a logarithm at polynomial heights. The usual harmonic prime sum with
fixed smooth weight W(log(p/x)) instead of the compensated multiplier
has a much smaller zero response and does not imply (1).
The hypothesis (1) can equivalently be asked of the displayed line
integral minus the polar term, since its difference from R_x is O(1).

## 2. One fixed filter controls a whole sharp ordinate block

Let T>=1 be dyadic and J_T(w)=sum_{T<=gamma<2T} exp(i gamma(log x+w)).
Then
 integral_{|w|<=10} |J_T(w)|^2 dw
      << integral_T^(2T) |R_x(t)|^2 dt + T + log^2(2T).                (4)
Indeed Fourier transform W J_T and use Plancherel. The transform
sum_{T<=gamma<2T} exp(i gamma log x) W_hat(t-gamma)
differs from the all-zero sum multiplied by 1_[T,2T)(t) by a function
of squared norm O(log^2(2T)). To check this directly, inside the interval
sum the omitted terms, and outside sum the included terms. For either
sum the distance |t-gamma| is at least d=dist(t,{T,2T}). Since
|W_hat(v)|<<_a (1+|v|)^(-a), the unit counts give a bound
C log(2T)(1+d)^(-2) with a=6, absorbing log(2+d) into the decay.
Its squared integral is O(log^2(2T)), including the endpoints.
Now use (3), since multiplication by exp(i t log x) has modulus 1.
This establishes (4) without any statistical independence or spacing
assumption, and uses exactly the same W at every T.

## 3. Transfer to the real signed double sum

Write
 Q*(x,T) = 1 + (1/T) integral_T^(2T) |R_x(t)|^2 dt.
In GammaResonances §1, take C=5. Localizing the input to |w|<=9 is
legitimate by the nonstationary tail there, and (4) bounds its squared
norm by O(T Q*(x,T)). The demodulated gamma multiplier has bounded L^2
operator norm, hence (A) there holds with Q* in place of Q for this C.
For MellinPairs (R) write U=T/2^j, x_j=ceil(N/2^j). Since
|log(x_j/U)-log(N/T)|<=1, the width-4 interval of its second multiplier
fits both width-5 intervals. The proof of GammaResonances (B) gives
 |B(T,U;N)| << 2^(-j/2) sqrt(Q*(N,T) Q*(x_j,U)) + O(T^(-3)).
If T<=N/L^2, then U<=x_j/(log x_j)^2. Summing the dyadic terms
Q*(x,T) through x/(log x)^2 costs O(log x+H(x)), not just O(H(x)),
due to the 1 per block. Consequently Cauchy for each j gives (2):
use sqrt((L+a)(L+b))<=L+sqrt(La)+sqrt(Lb)+sqrt(ab) and absorb the
cross terms via H(x)<<log^3 x from (3), so each costs O(L^2) before
the summable 2^(-j/2). The implied constants are independent of j,N.
In particular (1) gives H(x)<<log^2 x and the desired sharp pointwise
bound. Neither (1) nor this improvement for H follows from (3) alone.

## 4. A necessary spike if the triangle is unbounded in the target units

If |A(N)|>=B N L^2 with sufficiently large B, (2) forces some listed
x with H(x)>>B L^2, hence some 1<=t<=2x/(log x)^2 with
 |R_x(t)| >> sqrt(B L),   log(2+t)>>sqrt(B L).
By (3) the same is true for the line integral after polar subtraction.
This is a scale-specific necessary consequence, not an assertion that
an isolated high value implies a triangle peak. All p occurring in
the prime-only test exceed sqrt(K), because x>=N/L^2 and the window
has fixed width in log coordinates. Higher powers above were charged
as errors, not counted as prime observations.
