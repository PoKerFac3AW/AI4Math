# A fixed Fourier coefficient rather than a generic spectral sieve

Paper strengthening of VaughanSpectralTranslate. In its notation the
condition 24h+5t<1 for RS=K^(1+o(1)) may be replaced by
                 540h+181t<25.                                    (1)
In particular t=0 permits h<5/108, and the matching with t>h+beta
allows ALL entries YZ>=K^(1-eta) for delta<=h<=25/721-delta,
for sufficiently small positive grid and product exponents. We
also give the actual product dependence below. This does not imply
the full signed triangle estimate; it is not a Lean proof.

## 1. The fixed-index bound

Use the proof of Pascadi https://arxiv.org/pdf/2611.34917
Corollary 4.5, pp. 35-36, for a single weight, changing only the
estimate on the Fourier coefficient at infinity of index M=|G|.
Write theta=7/64, q=rs, kappa=(q,M). For each spectral part
(regular or exceptional Maass, holomorphic, Eisenstein), on each
spectral interval the sum/integral of squared normalized coefficients
at M is at most
                (qM)^o(1) M^(2theta) kappa^(1-2theta)             (2)
times the corresponding mass at 1. The spectral weighting here must
be nonnegative and constant on each eigenspace/fiber, as in the
large sieve step. Either Maass sign can be treated using reflection.

Indeed use Assing, Blomer and Li, https://arxiv.org/pdf/2005.13915
(3.3), together with the holomorphic and continuous versions in the
proof of Lemma 3.2, pp. 10-11. We use their oldform decomposition,
NOT Lemma 3.2 with its coprimality assumption. Work at infinity.
In Pascadi's section 2.2 normalization an isometric dilate f(dz) of
a newform f has coefficient zero unless d divides M, and then
sqrt(d) rho_f(M/d). This follows immediately from the square-root
imaginary-part factor in the Fourier expansion; in the holomorphic
normalization d^(k/2) gives the same result upon dividing the raw
coefficient by M^((k-1)/2). Coefficients at infinity of a primitive
newform are its first coefficient times the usual normalized Hecke
eigenvalues, bounded by tau(n)n^theta (Kim-Sarnak for Maass;
at ramified places for trivial character the local factor is
1 or Steinberg with normalized absolute eigenvalue p^(-1/2)).
Holomorphic forms and primitive Eisenstein series admit the divisor
bound as in the cited proof; for Eisenstein this also follows by
the two-character convolution with unitary archimedean twists.
The oldform basis elements are sums of these dilates d|g with
coefficients <<q^o(1), and g|q. Thus each of their coefficients at
M is at most (qM)^o(1) M^theta kappa^(1/2-theta) times the absolute
first coefficient of the primitive vector normalized at the full
level. There are at most tau(q) such vectors per primitive form;
the undilated normalized vector is itself the g=1 member. Sum
squares in each orthogonal oldspace. The same argument works
fiberwise with the normalized continuous basis of ABL pp. 10-11;
a common normalization of each primitive vector cancels. This proves
(2), in particular without discarding bad prime powers of M.

In VaughanSpectralTranslate (5), s=s0,r=b r0, q=r s, C=A. For a
doubled nonzero Fourier index length J such that
              J<<q,        M J << r s^2 A^2,
the sum inside Pascadi (4.6), with one weight, is therefore at most
 K^o(1) s sqrt(r J) kappa^(1/2-theta) (r s^2 A^2/J)^theta.           (3)
For precision: in the proof of (4.6) keep the Bessel argument
sqrt(M J)/(s sqrt(r) A) unchanged. On the regular spectrum replace
the large sieve at M by (2) and the large sieve at index 1: its
square-root factor after extracting the square root of (2) is
O(K^o(1)), since spectral cutoffs are of size one up to rapidly
decaying tails and 1/q<=1. The J factor is also bounded after the
sqrt(J) extraction by J<<q. For exceptional forms take out the
whole Bessel loss (1+r s^2 A^2/(M J))^theta. Use (2) and Pascadi
Lemma 2.9 at index 1 with X=1, and the ordinary large sieve at J.
The power M^theta is absorbed exactly. The proof also gives at
most polynomial additional losses in 1+J/q+M J/(r s^2 A^2) if
these sizes are exceeded, by the displayed regular-spectrum bound
on p. 36 and the same exceptional argument. The Bessel transform
and Fourier separation are unchanged. This use of oldforms does
not assume Selberg's eigenvalue conjecture or Ramanujan.

## 2. Include repeated amplifiers in the spectral bound

Use all pairs g_i!=g_i' from VaughanSpectralTranslate sections 2-3,
including repeated amplifiers. Always use lcms
 r0=lcm(l1,l1'), s=lcm(l2,l2'), b=lcm(|d|,|d'|),
 r=b r0, G=r0 s (g_i-g_i'), M=|G|, T0=Z/(DB).
The progression and (5) remain exact for the lcms: in particular
the translated phase denominator l1 b s divides q. Here
             M << A^2 r0 s/T0,    J0=T0 b s << q,
up to the same rapidly decaying smooth tails, since r0>=Z and
T0<=Z. Thus M J0<< r s^2 A^2. The zero Fourier mode now costs
O(A K^o(1)/b), using (G,s)<=s and the divisor bound as before.
Multiply (3) by A/(T0 b s) and sum J up to J0 with Schwartz decay
above it as in the previous proof. The cost per pair is
 K^o(1) A^(1+2theta) (r0 s)^(1/2+theta)
                        T0^(-1/2-theta) kappa^(1/2-theta).         (4)

As before d=d0 j, d'=d0 j', P=l1 c1-l2 c2, P'=l1' c1'-l2' c2'.
If u of the two amplifier positions are repeated (u=0,1,2), then
       r0 s << Z^(4-u),
       kappa << Z^u d0 (j,P') (j',P).
Indeed each nonrepeated amplifier is coprime to G by the original
exclusions; all amplifiers exceed |d|,|d'|. On reducing G/d0
modulo j or j', all extra factors from the lcms are units there.
The previous divisor averaging works for exponent 1/2-theta<1,
so dividing by D^2 the average of kappa^(1/2-theta) is at most
K^o(1) Z^(u(1/2-theta)). This costs less than the gain from the
shorter lcms in (4). We need not assume any frequency savings from
repeated primes or the number of pairs in which they occur.

## 3. Exponents

Insert (4) into VaughanSpectralTranslate (4), obtaining at most
 K^o(1) A^(-1/2+theta) D Y^2 Z^(1+2theta)
 << K^o(1) A^(-1/2+theta) Y^2 Z^(2+2theta)/B.
The equal-quotient contribution and first equal-amplifier step
are as before. With Z=Y B K^tau it suffices to have
            270 log_K Y+78 log_K B < 25 log_K A
with fixed margin. In the limit log_K Y=h, log_K B=t and
log_K A=(1-t)/2 this gives (1).

More generally at R S=K^(1+rho), rho>=0, the exponent test in
the spectral part becomes
              540h+515rho+181t<25.
Here log_K Y tends to h+rho, log_K A=(1+rho-t)/2. For the
balanced branch t<=h+beta these inequalities keep R,S of size
at least K^.45 and the other joint-index requirements have ample
margin: max|ku| Z=o(N), |k|,|u|=o(Z), Z^2=o(A), kN<<AX up to
the original Schwartz tails. Higher powers in the two prime
variables cost a power saving by the count in VaughanCRTTranslate
section 1, since even O(K^(2rho+t+o(1))) losses fit the
K^(-.225) gain for small beta and grid exponent. This last
extension concerns the balanced branch only. For the stated
ALL-entry result use rho<=eta sufficiently small and the original
unbalanced branch unchanged.
