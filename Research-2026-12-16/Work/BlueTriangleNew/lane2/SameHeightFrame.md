# A simultaneous high-pass bound at every single height

Paper result under ordinary RH, not GRH. No averaging in height t is
used. Write L=log K, l=log L, K sufficiently large, |t|≤K^A for a
fixed A. Let w be smooth with compact support inside [a,b]⊂(0,∞).
Use scales X with aX>√K and bX≤K. Define
 R_X(t)=∑_p (log p) p^{−1/2−it} w(p/X)
                          −∫₀^∞ y^{−1/2−it} w(y/X)dy.
In particular the primes in this definition are ORIGINAL primes
strictly above √K. The auxiliary thresholds P in AllPowerCoprime are
not substituted here. We may take a,b fixed inside (0,1) for the
smooth dilation packet.

For every interval I of log-scales of length W, writing X=exp u,
 ∑_{j∈ℤ} sup_{u∈I∩[j,j+1], X admissible} |R_X(t)|²
                  ≪_{A,w} L² (1+W/l).                                    (1)
Empty suprema are zero. The same estimate holds for the exact filtered
magnitude of ζ below. Thus even if t is selected adversarially as a
function of K, the sum of squares on every admissible dyadic scale at
that SAME t is O(L³/log L), versus O(L³) from the individual bound.
On any interval of log-scales of length log L, at most O(1/c²)
unit bins can contain a response exceeding cL. Constants may depend
on the fixed data. There is no claim of a saving over O(L) for one
preselected scale X=K.

## 1. Magnitude recovery and the zero representation

Use Ĝ(h)=∫ G(v)exp(−ihv)dv. For
 G_X(v)=v exp(v/2) w(exp(v)/X),
replace the prime sum in R_X by
 (1/π)∫ Ĝ_X(h) log|ζ(1+i(t−h))| dh.
This gives exactly the full von Mangoldt sum at exponent −1/2−it,
by the positive-log projection of ZetaOneAdditive (1). To see this
first take 1+ε, expand the cosine series and select only +log n in
the inversion. At ε↓0 the logarithmic singularity at zero is locally
integrable and the tails are dominated as in that note. Subtracting
the elementary integral gives the line-only quantity Z_X(t). The
excluded prime powers cost O(1) uniformly since those up to bX
have total Mangoldt mass O(√X). They can equally be subtracted exactly.

The ordinary smooth explicit formula yields
 Z_X(t)=−∑_γ exp(i(γ−t)u) f(γ−t)+O(X^{−2}),
 f(v)=∫₀^∞ w(y)y^{−1+iv}dy,                                               (2)
where 1/2+iγ are the true zeros, repeated by multiplicity. Indeed the
pole is exactly the subtracted integral, trivial zeros give O(X^{-5/2})
or less by absolute summation on y≈X, and the compact test makes the
sum absolutely convergent. The error after replacing Z by R is O(1).
The function f is Schwartz by integration by parts in log y.

## 2. Short-interval zero count, with a proof

For any |T|≤K^{A+2}, the number of ordinates within 1/l of T is
O_A(L/l). We supply the argument to distinguish this pointwise bound
from a mean spacing conjecture. Set c=l/20 and
 F(s)=[sinh(c(s−1/2−iT))/(c(s−1/2−iT))]^4.
On the critical line this is a nonnegative fourth power of sinc,
bounded below by a positive constant for |γ−T|≤1/l. Integrate
F(s)ζ'(s)/ζ(s) on Re s=2 and −1, taking the difference of the upward
integrals with normalization 1/(2πi). The residues give
 ∑_γ F(1/2+iγ)−F(1).
The limit is justified by the fourth-power decay on vertical lines:
choose horizontal heights separated by ≫1/log(2+|Im s|) from the
ordinates by the unit count, so the logarithmic derivative there
is O(log²(2+|Im s|)) by the usual local partial fraction formula.
The pole term costs O(exp(2c)). The right line costs O(exp(6c))
by absolute convergence. On the left use the asymmetric functional
equation
 ζ'/ζ(s)=log(2π)+(π/2)cot(πs/2)−Γ'/Γ(1−s)−ζ'/ζ(1−s).
The last term costs O(exp(6c)), again by absolute convergence.
Move only the other three terms to Re s=1/2, crossing the simple
cotangent pole at zero at cost O(exp(2c)). On the new line these
three factors together are O(log(2+|Im s|)) by Stirling. Their integral
against sinc to the fourth power is O_A(L/c). These bounds use
|F(σ+iv)|≪exp(4c|σ−1/2|)(1+c|v−T|)^{-4} in the fixed strip.
Since exp(6c)=L^{.3}, positivity proves the asserted local count.

## 3. Uniform simultaneous frame bound

Enlarge I by one at either end to cover all unit bins that meet it.
Use only zeros |γ−t|≤K in (2); the omitted terms and their first
u derivatives are O(K^{-3}) uniformly by Schwartz decay and the
standard unit zero count. Write P(u) for the remaining trigonometric
sum. For j=0,1 its coefficient sequence has squared norm
 ∑_{|γ−t|≤K} |(γ−t)^j f(γ−t)|² ≪ L
by the same unit count and the fixed decay, with no factor W.
Majorize the enlarged interval by a nonnegative smooth cutoff of
width R=W+4 and fixed scaled shape. Its Fourier kernel is bounded
by C R(1+R|γ−γ'|)^{-2}. For each fixed γ, the sum in γ' of this
bound is
 ≪ R (L/l) ∑_{n≥0}(1+Rn/l)^{-2} ≪ L (1+R/l).
This follows by partitioning each side of γ into intervals of width
1/l, using §2. The absolute row bound times the squared coefficient
norm controls the integral of |P^{(j)}|² by O(L²(1+W/l)). Finally
on each unit bin sup |P|²≪∫(|P|²+|P'|²), by one-dimensional Sobolev.
Sum the bins. The O(1) errors in passing to the actual primes or to
the line filter cost O(1+L) since all admissible u lie in an interval
of length O(L). This proves (1).

## 4. Exact weighted use on the compatible part of the dilation data

Let X=K/d for integers d≥2 restricted to the admissible range. If
nonnegative weights m_d satisfy ∑_{log d∈[v,v+1]} m_d≤C/L uniformly,
then for every such height t
 ∑_d m_d |R_{K/d}(t)|² ≪ C L²/log L.                                     (3)
Indeed assign each d to one unit bin for log X and use (1) with W≤L.
In particular one may take m_d=|a_d|²/d for the actual smoothed flat
Selberg choice in DilationFullDiagonal (2), with the constants there.
The smooth additive packet instead of R itself is obtained by Mellin
synthesis: multiply the measure inside R by y^{1/2} e(m y/X) on the
support of the chosen w, using a compact auxiliary cutoff equal to
one there, and apply Fourier inversion in log y. The individual
heights in (3) are common to all these scales; (3) is not a bound on
the off-diagonal double sum after this synthesis. In particular if
the bridge involves original sizes X≤√K/a or new cofactor primes
below √K, those inputs are not represented by this large-prime-only
formula. The already known height-averaged equal-dilation result is
stronger for its own integral; the new estimate is the deterministic
simultaneous statement at each individual height.
