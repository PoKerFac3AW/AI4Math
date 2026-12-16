# Balanced prime transition: large and polylogarithmic common divisors

Paper estimate under ordinary RH. This addresses the actual prime
sum, not the local prediction. It is for a smooth FREQUENCY shell.
It does not finish the smaller common divisors or unbalanced boxes.

Fix beta,delta>0 and K^(.5+beta)<=M<=K^(1-delta). In AllPowerCoprime
use P=K/(C M K^nu), 0<nu<delta/4. Insert two independent smooth
prime masks supported on c sqrt K <= p,p' <= C' sqrt K, with fixed
positive c,C' and uniformly smooth in p/sqrt K. Thus omega(p/P)=1
there for large K and the cofactor 1 cannot occur. Define
 T_i(g,m)=sum_{j>=1,p prime} (log p) w_i(p/sqrt K)
                 b(gjp/K)e0(mgjp/K),   e0(x)=exp(2 pi i x).
Use h(m)=phi(m/M)/M, smooth on 1<=|m|/M<=2. Let L=log(2K).
For G<=K^min(.01,delta/2) and any subinterval I of [G,2G], one has
 |sum_{g in I} mu(g) integral h(m)e0(-m) T_1(g,m) T_2(g,m) dm|
      << K L^3 G^(-2/5).                                                 (1)
For larger g, the complete dyadic blocks and partial blocks together
cost O(K^(1-c0)) by AllPowerCoprime §3 with the two inserted smooth
prime polynomials. Consequently the contribution from g>=L^5 is
O(K L), and that from g>=L^6 is O(K L^(.6)). The g are divisors in
Mobius inversion of the coprime condition, NOT exact gcds. The result
applies also to the unmasked product in each such common-divisor sum,
in the sense that no condition p!=p' has been imposed. The constants
may depend on the fixed masks and exponents.

## 1. Mellin and the bilinear kernel

Take m>0, with the negative half obtained by conjugating the profiles.
Use sigma=1/2+1/L. For positive t define
 A_i(t)=sum_p (log p) w_i(p/sqrt K) p^(-sigma+it).
On a fixed doubled range t comparable to M one has |A_i(t)|<<L.
Indeed the single-block RH explicit formula with scaled smooth mask
has pole term O_B(K^(1/4) M^-B) and nontrivial zeros of total size
 O(sum_gamma (1+|gamma+t|)^(-2)) << L.
The smooth log-coordinate integrals give the displayed decay. Trivial
terms are smaller and removal of higher powers costs O(1) by Chebyshev.

Repeat the Mellin shift and the two stationary expansions of
AllPowerCoprime §§2-3 with these A_i. There is no pointwise Lindelof
loss needed on this line: outside stationarity polynomial bounds suffice
since M is a fixed power of K, and below we use a second moment inside.
Use smooth auxiliary height cutoffs f_i(t/M) equal to one throughout
the stationary region with fixed margins. By the stationary symbol
argument of FarCofactor §2 and a Fourier series of the uniform smooth
symbol on a slightly enlarged box, it suffices to bound, apart from
K^(2 sigma) and an arbitrarily small power error, the integrals
 integral integral a_1(t) a_2(t') H_G(t+t') dt dt',
where
 a_i(t)=f_i(t/M) zeta(sigma-it) A_i(t) K^(-it)
          exp(i[-t log(t/(2 pi))+t]),
 H_G(r)=M^(-3/2) psi(r/M) exp(i[r log(r/(2 pi))-r])
                       sum_{g in I} mu(g) g^(-2 sigma+ir).
All height cutoffs are smooth compact inside the positive line; psi
equals one on the active scaled sums. The f_i may include Fourier
modes at fixed-box frequencies in t/M, so constants below may grow
polynomially in these mode indices; this is absorbed by the uniform
rapid decay of the separated coefficients. In particular one must not
use discontinuous height cutoffs in the localization below. The signs
here follow by writing the total phase before separation as
 -t log t - t' log t' + (t+t') log(t+t').
No conjugation occurs in the bilinear integral.

Take the angular transform Hhat(xi)=integral H(r)exp(-i xi r)dr,
and a_i^+(xi)=integral a_i(t)exp(i xi t)dt. Fourier inversion uses
the product Hhat_G(xi) a_1^+(xi) a_2^+(xi), up to 1/(2 pi).
We use only xi in a fixed neighborhood E of log(MG); on its complement
the usual nonstationary phase gives O_B(M^-B) in supremum for Hhat_G,
by choosing the neighborhood wide enough for all g in [G,2G].

## 2. A high reciprocal moment rather than a supremum

For k=10 we claim
 ||Hhat_G||_{L^(2k)(E)} <<_eps M^-1 G^(-1/2+eps).                        (2)
The stationary phase calculation of FarCofactor §4 gives
 Hhat_G(xi)=M^-1 sum_{g in I} mu(g)g^(-2 sigma)
        Phi(2 pi exp(xi)/(gM)) e0(-exp(xi)/g) + O(M^-2)
with a fixed smooth compact profile and uniform error. Majorize the
norm on E by a smooth nonnegative integration cutoff on a slightly
larger interval. In the expanded moment the difference of the two
sums of k reciprocals is either zero or has modulus at least (2G)^(-2k).
In the latter case the xi phase derivative has modulus at least
 c_k M G^(1-2k) >> K^.30
for these parameters, and its higher derivatives are of the same
size as the first derivative. The amplitudes have uniformly bounded
derivatives after extracting the g^(-2 sigma) weights. Integration
by parts to any fixed order therefore gives arbitrary savings even
after summing over tuples (the total absolute harmonic weight is
bounded for fixed k).

For exact equality, every prime dividing any denominator occurs to
its largest exponent in at least two of the 2k denominators, counted
with repetitions. Otherwise multiply by their least common multiple
and reduce modulo that prime. Hence the square of this lcm divides
the product of all denominators, and the lcm is <=(2G)^k. For each
possible lcm l there are at most tau(l)^(2k) tuples. This bounds the
count by O_{eps,k}(G^(k+eps)). After the weights and the 2k-th root,
and absorbing the stationary remainder, this proves (2).

## 3. Side input localization by the functional equation

We claim
 ||a_i^+||_2 << sqrt(M) L^(3/2),
 ||a_i^+||_{infinity(E)} << sqrt(MG) L.                                  (3)
Here and below the polynomial costs of the smooth mask seminorms are
understood. For clarity, a uniform elementary truncation for either
s=sigma-it or s=1-sigma+it on the support is
 zeta(s)=sum_{n<=N} n^(-s)+O(M^(-1/2)),
where N is a sufficiently large fixed multiple of M rounded up. To
see this use Euler summation: the pole tail N^(1-s)/(s-1) and the
endpoint term are O(M^-1/2). In the remaining integral of the periodic
sawtooth times s x^(-s-1), expand the sawtooth (or use bounded Fejer
means first). Each nonzero harmonic j has derivative
2 pi j-Im(s)/x of modulus >> |j| for x>=N; one integration by parts
costs O(|s| N^(-Re s-1)/|j|), summable against O(1/|j|).
All factors M^(1/L) are bounded. Against a fixed smooth majorant in
t/M the resulting polynomial has integrated square O(M L):
off-diagonal row weights after factoring M are
 O((1+M|log(n/n')|)^(-2)), with bounded row sums for n,n'<=N.
Together with |A_i|<<L and Plancherel this proves the first bound.

For the second, the functional equation gives on t comparable to M
 zeta(sigma-it) exp(i[-t log(t/(2 pi))+t])
  = exp(-i pi/4) (t/(2 pi))^(1/2-sigma)
        (1+O(1/t)) zeta(1-sigma+it).
This is Stirling on the indicated sign of t. The error after t
integration costs O(sqrt(M) L), using the truncation and the trivial
O(sqrt(M)) bound for its polynomial. The truncation error itself
costs the same. Integrating the remaining smooth t weight by parts,
and writing A=sqrt K, bounds the main expression by
 C_B M L sum_{p comparable to A} sum_{1<=n<=N}
   p^(-sigma)n^(sigma-1) (1+M|xi-log(K n/p)|)^(-B).                      (4)
Outside n comparable to Y=A M G/K the phase mismatch has a fixed
positive lower bound for sufficiently generous comparison constants,
hence the loss is negligible for B sufficiently large. In this range
Y>>K^beta and n/p << MG/K=o(1) by G<=K^min(.01,delta/2).
Ratios n/p with p prime and 1<=n<p are distinct for distinct pairs
and spaced by at least c/A^2. Their logarithms thus have spacing
at least c/(A Y)=c/(MG). Every interval of length 1/M contains
O(1+G) pairs, and the same estimate holds with the decaying weight
in (4) by summing translates. Since A Y=M G, the bound is
 O(M L G/sqrt(MG))=O(sqrt(MG)L).

## 4. Assembly

For k=10, take p0=4k/(2k-1). By interpolation (3) gives
 ||a_i^+||_{L^p0(E)} << sqrt M L^(3/2) G^(1/(4k)).
Use Holder with exponents 2k,p0,p0 and (2). The complement of E
is negligible by the first estimate in (3). Since K^(2 sigma)<<K,
the resulting cost is
 O_eps(K L^3 G^(-1/2+1/(2k)+eps)).
Taking eps=.05 proves (1) on the stated range, with the
summation over the separated Fourier modes harmless. At any fixed
power threshold for G the existing large-g argument costs a power
saving: here G<<sqrt K is already smaller than M, and the new
smooth prime polynomials satisfy AllPowerCoprime (4). Summing the
geometric bound (1) from G=L^5, or G=L^6, proves the claimed totals.
No averaging in K or independent random phases has been assumed.
