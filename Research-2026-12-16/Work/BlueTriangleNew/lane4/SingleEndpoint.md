# A single one-sided exponential endpoint for the whole odd Goldbach residual

Paper result, ordinary RH. The symbol exp always denotes the real
exponential here, and e=exp(1). The oscillatory notation is e(t)=exp(2 pi i t).
This is an equivalence up to a controlled remainder, not a bound for
the unresolved one-sided endpoint.

## 1. The sharpest simple formulation (H=N)

For integers m>=1 put f(m)=Lambda(m)-1, Lambda(1)=0, Psi(0)=0,
 R(m)=sum_{a+b=m; a,b>=1} Lambda(a)Lambda(b),
 L(m)=2 Psi(m-1)-(m-1),  D(m)=R(m)-L(m)=sum_{a+b=m} f(a)f(b),
 Z(m)=R(m)-(2 Psi(m)-m)=D(m)-(2 Lambda(m)-1).
Thus R(1)=L(1)=D(1)=0, Z(1)=1. Sums below are over positive m only.
An m=0 endpoint at H=N has tent weight zero and is omitted. Let
 tri(N)=sum_{m<=N}D(m),  lambda=1+log N, N>=2 an integer.

For integer 1<=H<=N define the EXACT exponential tents
 A_H^-(N) = sum_{N-H<=m<=N} exp(-m/N)(1-|m-N|/H) Z(m),
 A_H^+(N) = sum_{N<m<=N+H} exp(-m/N)(1-|m-N|/H) Z(m).
The center belongs to the left side only. The denominator of the
exponential is N, never H. The main conclusion at H=N is
 tri(N) = e A_N^-(N)+O(N)
        = -e A_N^+(N)+O(N)
        = (e/2)(A_N^-(N)-A_N^+(N))+O(N).                              (1)
In particular the missing theorem is just
 |sum_{1<=m<=N} exp(-m/N) (m/N) [R(m)-2 Psi(m)+m]| << N lambda^2.      (2)
This is the exact center y=0 and H=N of Languasco-Zaccagnini
https://arxiv.org/pdf/1606.00869 , Theorem 2, formula (2), with
one fewer logarithm than the published upper bound. Their formula
(3) proves e(A_H^-+A_H^+)=O(N log^2(2N/H)), in particular O(N)
at H=N. The two inequalities are different: the known sum controls
the symmetric combination, not the difference in (1).

Here is a short physical proof of the left identity, independent of
the Fourier reduction. Put E(j)=Psi(j)-j for integers j>=0. For real
x>=0 let U(x)=sum_{m<=x}(x-m)D(m). For j>=1 integral,
 U(j)=sum_{r=0}^{j-1} E(r) E(j-1-r).
Indeed for each ordered pair a,b the count of a<=r<=j-1-b is
max(j-a-b,0). By Cauchy, |U(j)|<=sum_{r<j} E(r)^2 << j^2 using
Goldston-Yang https://arxiv.org/pdf/1601.06902 , Lemma 6 (6.3)
(Cramer's mean square; integrate over each [r,r+1) and allow the
bounded fractional part). Linear interpolation gives U(x)<<x^2
also for real x, with U=0 on [0,1]. For 0<=t<=1 put
 g(t)=1-t exp(1-t), so g(1)=g'(1)=0 and g''(t)=(2-t)exp(1-t).
Taylor's exact integral remainder yields
 sum_{m<=N} g(m/N)D(m)
   = N^(-2) integral_0^N g''(x/N) U(x) dx = O(N).                     (3)
The replacement of D by Z in the remaining weighted sum costs
O(N) by Chebyshev. This gives tri=e A_N^-+O(N); the full tent bound
gives the other identities. In particular it is the double endpoint
zero of the DIFFERENCE weight in (3), not of the one-sided tent,
that permits (3). It does not prove (2).

## 2. Two asymmetric widths, down to the actual lower-frequency cutoff

For every integer 1<=H<=N we also have
 tri(N)=e A_H^-(N)+O(N log^3(2N/H))
       =-e A_H^+(N)+O(N log^3(2N/H)).                                  (4)
To prove the first assertion it suffices to work with D, since the
replacement error is O(N). Let r=N-m and for r>=0 set
 w(r)=chi(r/N)[1-exp(r/N)(1-r/H)_+],
where chi is smooth, equal to 1 on [0,1], vanishing beyond 2.
Set w(r)=0 for r<0. This extension at negative m adds no convolution
coefficient. At r=0 the two weights agree exactly, so w(0)=0. The
function has sup norm and total variation O(1), and its derivative
has total variation O(1/H): on (0,H) the second derivative is
O(1/(NH)), the two slope jumps at 0,H are O(1/H), and the remaining
cutoff contributes O(1/N). Hence for |alpha|<=1/2,
 |sum_{r in Z} w(r)e(r alpha)| << min(N,1/|alpha|,1/(H alpha^2)).       (5)
At alpha=0 only the N bound is meant. The two difference bounds
follow by summation by parts once and twice: the first discrete
difference is the integral of the derivative on a unit interval,
and the sum of absolute second differences is bounded by its total
variation. This step would fail for the individual half-tent jump.

For x in [N,2N] put S_x(alpha)=sum_{n<=x} f(n)e(n alpha). The
difference of interest equals
 integral_{-1/2}^{1/2} e(-N alpha) S_x(alpha)^2
                           sum_r w(r)e(r alpha) d alpha,
for every such x. Indeed r=N-a-b and all contributing a,b<=N.
Average over x, without averaging the target center N. By
Goldston-Yang Lemmas 4-6 (5.2),(6.3)-(6.5), for 1/N<=delta<=1/2,
 avg_x integral_{|alpha|<=delta} |S_x(alpha)|^2 d alpha
                         << N delta log^2(2N delta).                   (6)
Use h=1/(2 delta) in their Lemma 4, enlarge J(x-h,h) to J(2N,h),
and absorb constants in the log since 2N delta>=2. On |alpha|<=1/N,
(5),(6) cost O(N). Dyadic blocks |alpha|~delta from 1/N to 1/H
cost O(N log^2(2N delta)) each, totaling O(N log^3(2N/H)).
Above 1/H their cost is O(N log^2(2N delta)/(H delta)), totaling
O(N log^2(2N/H)) geometrically. Empty ranges are omitted and the
last block is truncated at 1/2. This proves (4) by the full tent
bound for the second assertion.

Consequently, writing T=exp((log N)^(2/3)), any two independent widths
 c N/T <= H_-,H_+ <= N (fixed c>0) satisfy
 tri(N)=(e/2)(A_{H_-}^-(N)-A_{H_+}^+(N))+O_c(N lambda^2).              (7)
This includes widths near N/T, N/4, and N. For widths >=cN the error
in (7) is O_c(N). In particular e(A_{H_-}^-+A_{H_+}^+) is controlled
at the same error even when the widths differ. No inference from a
symmetric interval to either half separately has been made.

## 3. Exact relation to the whole mid-band test

With W and the singular series S(m) of lane2/SeriesResidual.md,
that note's (1) and (7) give
 sum_{1<=m<=2N, m even} W(m)[R(m)-S(m)L(m)]
   = (e/2)(A_{H_-}^-(N)-A_{H_+}^+(N)) + O_c(N lambda^2).               (8)
The same equivalence holds if the right side uses e A_N^- alone.
There is no factor equal to the number of frequency shells here.

One may alternatively put R-S L in the two endpoint tents and sum
only over even m. On all m the change from Z to D costs O(N), then
from D to R-S L costs O(N lambda) by partial summation using
sum_{m<=X}(S(m)-1)=O(log(2X)), total variation O(N) of L through
2N, and bounded total variation of the weights including the jump.
Odd m have S(m)=0 and total R(m) through 2N of order at most N lambda:
one even summand is a power of two, and Chebyshev bounds the other
sum by O(N). Finally if one insists on an odd tent acting on the exponentially weighted sequence for
equal widths, omit the center from BOTH halves. This costs at most
|Z(N)|/2 after normalization in (7), which is O(N lambda) since
R(N)<=log(N) Psi(N). This endpoint convention is harmless for (8)
but was not silently adopted in the sharper O(N) identity (1).

## 4. Published versus missing

The sharper symmetric bound in Languasco-Zaccagnini Thm 2(3) is
used exactly once, not for a partial interval. Its Thm 2(2) gives
O(N lambda^2 log(2H)) for the half window. Goldston-Yang Thm 2
estimates the complementary Cesaro shape 1-m/N, which vanishes at
N; (3) explains exactly why such control does not also settle (2).
Chirre-Hagen https://arxiv.org/pdf/2512.23534 Theorem 1 ensures the
existence of a Goldbach number within an interval of length
123 log^2 x under RH, not a bound on the signed log-weighted
discrepancy. No pair-correlation conjecture or GRH input is used.


