# A log-free bilinear average of the actual inclusive triangle

Paper theorem under ordinary RH. Not a bound for a prescribed
single N. This concerns a sparse multiplicative family of actual
integer centers, not a free parameter inside the zero-pair kernel.

Put S(N)=sum_{a,b>=1, a+b<=N}(Lambda(a)-1)(Lambda(b)-1).
Let Y=X/(UV)>=3, L=log(2Y), U,V>=1 and
  U >= exp(C L^(2/3) (log L)^(1/3))
with C sufficiently large. For arbitrary complex weights bounded
by one on U<u<=2U and V<v<=2V, we have
  |sum_{u,v} a_u b_v S(floor(X/(uv)))|/(UV)
        << Y [1+L^3/sqrt(V)].                                  (1)
Thus V>=L^6 suffices for O(Y), uniformly with arbitrary separable
signs. Equivalently the inner weighted v-average has absolute
first moment O(Y) in u (choose the outer signs afterwards).
If the long-side weights a_u are identically one the O(Y)
bound holds even for a single fixed v, without averaging v.
Only Y, not X, enters the required side lengths. All constants
are independent of U,V. Bounded Y follows trivially.

## 1. The uncapped reciprocal phase

Write R=X/(uv), e(x)=exp(2 pi i x), and let Avg denote normalized
summation with denominator UV, not a count of the nonzero weights.
For 1<=T=Y|beta|<=2Y L^20 we claim
 |Avg a_u b_v exp(R/Y) e(beta R)|
     << V^(-1/2)+L^-10+sqrt(log(2T)/T).                          (2)
The smooth exponential can be expanded in powers of (U/u)(V/v)
with absolute coefficient sum exp(1), giving new bounded weights.

Apply Cauchy in u and open the square in v. The diagonal costs
O(1/V) before taking a square root. For j=|v-v'|>=1 the phase
in u is +/-Q/u where Q comparable to U T j/V. Drop pairs with
T j/V<10 by the trivial bound, costing O(1/T). On the others
Suzuki, https://arxiv.org/pdf/1811.02556 Lemma 3 (p.7), gives
the normalized estimate
  << exp(-c(log U)^3/(log Q)^2)+V/(T j) << L^-24+V/(T j).
Indeed log Q <= log U+O(L), so the assumed U suffices even
when U grows arbitrarily large. The harmonic contribution sums
to O(log(2T)/T) since the lower limit on j is at least V/T
up to an absolute factor. This proves (2). With a_u=1 and
fixed v apply the same lemma directly (partial summation for
exp(R/Y)), getting O(L^-24+1/T) for normalized u-summation.

## 2. Rounding, including the jumps at integers

For |alpha|<=1/2 let
  H(alpha)=Avg a_u b_v exp(floor(R)/Y) e(alpha floor(R)).
We will use
  |H(alpha)| << V^(-1/2)+L^-8+sqrt(log(2+T)/(1+T)),
  T=Y|alpha|,                                                    (3)
with an extra h log(2L)/sqrt(V) rounding term as in (4),
and no V term needed for the single-v version just stated.

Factor out exp(R/Y)e(alpha R). The remaining periodic function
F(x)=exp(-{x}/Y)e(-alpha {x}) has jump at most O(h) and derivative
on (0,1) of size O(h), h=1/Y+|alpha|. Convolve on the circle with
a smooth probability bump of radius delta=L^-10. Outside distance
delta from the integers the error is O(h delta); everywhere it
is O(h). For fixed v the exceptional fraction in u is O(delta):
majorize by a smooth periodic bump of width 4 delta, whose Fourier
coefficients are O_k(delta (1+delta |j|)^(-k)). Its constant term
is O(delta); for 1<=|j|<=L^20 use the direct unweighted u estimate
at beta=j (without any exp multiplier), and bound the tail with
k=4. This argument includes exact integers regardless of which
one-sided value is prescribed. So the averaged smoothing error
is O(h delta).

The smoothed F has constant coefficient bounded by one, and
other coefficients O_k(h(1+delta |j|)^(-k)/|j|) by variation.
The tail beyond L^20 costs O(h L^-20). For j nonzero in range,
apply (2) with beta=j+alpha, so T' >= Y/2. Their aggregate is
  O(h log(2L)[V^(-1/2)+L^-10+sqrt(L/Y)]).
Consequently the bound including rounding is
  |H(alpha)| << (1+h log(2L))/sqrt(V)+L^-8
                          +sqrt(log(2+T)/(1+T)).               (4)
This follows already from the direct estimate; no matching or
additional Diophantine hypothesis is needed. For single v and
a_u=1 both V terms vanish. The factor h is crucial below.

## 3. Return to the unsmoothed, inclusive physical sum

Take t=exp(-1/Y), and let r(n) equal one for positive n<=Y,
decrease linearly to zero by 2Y, and vanish thereafter. Define
  P(alpha)=sum_{n>=1} (Lambda(n)-1) t^n r(n) e(-n alpha).
Since floor(R)<=Y, exact coefficient extraction gives
  Avg a_u b_v S(floor(R))
   = int_{-1/2}^{1/2} H(alpha) P(alpha)^2/(1-t e(-alpha)) d alpha.
This uses the true square and both endpoints. The denominator
has modulus comparable to h. On |alpha|<=1/Y and each doubled
shell T<=Y|alpha|<=2T, T>=1, the integral of |P|^2/h is
  << Y (1+log(2T))^2
(with T=1 for the first block). Indeed use interval length
m=max(1,floor(Y/(8T))), so the Dirichlet kernel has modulus
at least a fixed multiple of m on the shell. Apply Parseval
and the RH window estimate (2) of BlueMirrorAssembly section 1
with scale Y and taper r(n)t^n, then divide by m. The same
argument applies on the first block. Total cost is O(Y L^3).
The square-root decay in (4) is summable against those block
bounds giving O(Y). The extra h log(2L) term costs only
  O(log(2L)/sqrt(V)) int |P|^2 << Y L log(2L)/sqrt(V)
by Parseval and the second moment of Lambda. This proves (1).

