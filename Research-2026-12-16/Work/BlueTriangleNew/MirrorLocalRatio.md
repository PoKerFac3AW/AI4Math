# A localized zero-count estimate and a 2/3 cutoff with one small logarithm

Paper refinement of SharpMirrorMovingRatio (SMR) and SharpMirrorFullRatio
(SFR), under ordinary RH. Work with their EXACT smooth global arithmetic
choice and no separate hard denominator cuts. Write L=ceil(log(2X)),
l=log L. For each desired fixed C0 and sufficiently large fixed A,
the contribution from the smooth common-factor bins
                    G >= exp(A L^(2/3) l^(1/3))
is O_{C0}(X/L^C0). No small-G claim. The key is an exponential moment
of S(t+y)-S(t) localized to y, rather than a uniform large-deviation
result with a (log log X)^2 starting threshold.

## 1. A short zero-count moment with absolute constants

Use the signed count N, smooth main M and S0=N-M from SMR. For t uniform
in [H,2H], H>=L^30, H<=X^12, |y|<=L^5, put
  D_y(t)=S0(t+y)-S0(t),   m_y=log(2+|y| log H).
For every integer k>=1 one has
         ||D_y||_(2k) <= C (k+sqrt(k m_y)).                     (1)
More importantly the large values satisfy
  Pr(|D_y|>V) <= C exp(-c V log(V/m_y)),       V>=C m_y.        (2)
The latter follows from (1) by taking k=floor(c1 V) only if the
deterministic O(k) error is subtracted BEFORE Markov. We supply that
detail below; the displayed norm alone would not suffice.

By a translation or reversal take the interval of length y0=|y| from
zero to y0 in relative coordinates, translating its origin by t or t+y.
Put Delta=c2 log H/k for sufficiently small absolute c2. For Delta<1,
the crude |D_y|<<log H suffices for (1). Otherwise construct two entire
bandlimited majorant/minorant functions by convolving the interval
indicator with Delta K(Delta x), where K is nonnegative Schwartz of
integral one with smooth Fourier support [-1,1] (take a normalized
square), and adding or subtracting
       C [E(Delta x)+E(Delta(x-y0))],
 E(x)=sinc(x)^4+sinc(x-1/2)^4,  sinc(x)=sin(pi x)/(pi x).
Indeed E(x) is comparable to (1+|x|)^(-4); the convolution error is
bounded by Schwartz tails at the two endpoints. The integrals are
y0+O(1/Delta), the Fourier support is [-2Delta,2Delta] and the Fourier
bounds at xi!=0 are
          O(min(y0,1/|xi|)+1/Delta).
The functions are real on the real line and decay at least as the
fourth inverse power at infinity in each fixed strip, for each fixed
set of parameters.

Apply the Guinand-Weil explicit formula, e.g. Carneiro--Chirre,
https://arxiv.org/pdf/1702.04099 Lemma 4, to both translated functions.
The pole terms cost O(1): the evaluation points have horizontal
distance comparable to H, and the Schwartz and sinc bounds on a
horizontal shift of size 1/2 cost at most exp(C Delta) times fixed
polynomials in 1+Delta and the inverse fourth power of the real
distance, with c2 sufficiently small. The gamma integral differs from
M(t+y)-M(t) with the appropriate sign by O(1+log H/Delta). Indeed
on [H/2,3H] the gamma density is log(v/(2 pi))/(2 pi)+O(1/H),
the approximation error has L1 norm O(1/Delta), and the outside
tails are integrable with room by H>=L^30 and y0<=L^5. Endpoint
conventions do not affect integration over t.

Thus |D_y| is at most an absolute O(k) plus a constant times
the magnitudes of two prime-square sums described below and two prime sums P(t)=sum_{p<=exp(4 pi Delta)}
 a_p p^(-it)/sqrt p, where
 |a_p| << min(y0 log p,1)+(log p)/Delta,
 sum_p |a_p|²/p << m_y.
Indeed prime powers of exponent >=3 are absolutely bounded. Keep
exponent two as separate polynomials sum_{p<=exp(2 pi Delta)}
b_p p^(-2it) with |b_p|<<1/p by the Fourier bound. Then the sum
of the squared coefficients is O(1), and after raising to the k-th
power their length is still <=exp(4 pi Delta k)<=sqrt H; uniqueness
of prime products and the same mean-value inequality give 2k moments
at most C^k k!. The harmonic estimates follow by splitting
at log p=1/y0 and summing over doubled log p ranges, using
sum_{p<=x} log p << x. This also covers y0=0 by a limit.
Our choice of c2 ensures exp(4 pi Delta k)<=sqrt H, so the elementary
mean-value theorem for P^k and uniqueness of products give
  E |P|^(2k) << k! (C m_y)^k.
This proves (1). For (2), values V>C3 log H are impossible; choose
k=floor(c1 V) with c1 so small that Delta>=1 and the k contribution
is <V/4, then take V>=C m_y sufficiently large.
Apply Markov only to the prime and prime-square sums, obtaining
  O((C k m_y/V²)^k),
which proves (2). Integrating the tail, for any R>=0 we obtain
   E exp(R |D_y|) <= exp(C (1+R) exp(C R) m_y).                  (3)
For example split the integral at C m_y exp(C'(1+R)); the rest has
exponential decay for C' sufficiently large.

## 2. Weighted Jensen on the ratio

Retain SMR notation v, b, h=(1+|v|)^(1-b)/L, eta=v/L, sigma=1/2+h.
Take b sufficiently small once; SFR's Gevrey exponent remains 1+b/4.
Let M0=1+|v|, a0=M0/L. For J from SMR section 2 put
      w(y)=1+log(1+|y|/a0),
      A0=int_{|y|<=L^5} |J'(y)| w(y) dy.
One has A0<=C(1+b log M0). In fact on |y|<=2a0 this is SMR (4),
and outside this range |J'|<<a0/y² by the mean value theorem applied
to x/(h²+x²). Also m_y<=C(1+log M0) w(y) since log H<=12 L.

Use SMR (5). If A0=0 the estimate is immediate. Otherwise apply
Jensen with probability |J'|w/A0 and exponent R_y=2A0/w(y).
In (3) the harmless 1+R factor would not itself absorb w(y).
For R<=1 first use Holder with exponent 1/R in (3) at R=1, giving
the sharpened bound exp(C R m_y). Hence for every R>=0 we may use
exp(C R exp(C R) m_y). This yields
 E |zeta(sigma+it)/zeta(sigma+i(t+eta))|²
   <= exp(C+C A0 exp(C A0)(1+log M0))
   <= exp(O(1+M0^(1/3)))                                      (4)
by taking b small enough. Constants are absolute on the stated
height ranges. This is a microscopic estimate with NO l^2 loss.

## 3. Use in the full operator

At |t|<=2L^30 keep the crude SMR bound exp(O(l²)) on the squared
ratio. For every Z>=exp(l³), Z<=X^11 this is negligible in comparison
with Z, so adding the doubled integrals (4), reflecting negative
heights as in SMR, gives
 int_{-Z}^Z |ratio|² << Z exp(O(1+M0^(1/3))).
Use SFR sections 1-4 as written. In the high physical range T>=exp(l³)
its (6) can now omit l^24 completely, including the outer rectangles
with enlarged Z; the initial heights are at most X^10 as in that note.
In the lower T range the old exp(O(l^24)) estimate still suffices.

For the high range apply Suzuki's reciprocal-sum bound exactly as in
SFR section 7, with the new threshold on G. For each short progression
the length scale M>=G^.45 and log(Q M)<<L, Q comparable to T, so the
relative cost before log factors is
    O(exp(-c A³ l)+exp(-l³))
for an absolute c>0, by Suzuki Lemma 3. The large progression errors
and large l0 terms are smaller than every fixed log power. Since
the Euler products, smooth variations, both B transforms, y,t
integrations and dyadic counts outside (4) cost at most fixed log
powers after integrating v (SFR section 6), choose A large enough to
pay all of them and C0. For T<exp(l³), the smooth Poisson argument
of SFR section 5 still applies as M>>T² and the lower support is
unchanged. Its error absorbs even the old exp(O(l^24)) bound.
This proves the stated cutoff for the identical full square of SFR.

