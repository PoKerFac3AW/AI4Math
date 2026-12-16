# From the separated prime residual to reflected short-window dispersion

Paper bridge under ordinary RH. Use lane1/SeparatedPrimeResidual.md and
SeparatedCoprimeTransfer.md, with d<=D1<K^.071, K^.09<e<=D2<K^.211,
and the stated weights a_d,c_e (indices start at d,e>=2). Fix one
smooth cyclic shell h(m)=M^(-1) H0(m/M) supported on M<=|m|<=2M,
K^.001<=M<=K^.02. Let W=K/M and write exp2(u)=exp(2 pi i u).
Here W is the spatial shift scale, not the width of a Mellin variable.
The genuine arithmetic kernel is
  A(v)=integral H0(t) exp2(tv) dt,   v=(dp+eq-K)/W.
Its mean vanishes. All estimates are for each K, not an average in K.

## 1. Where a residue-class dispersion estimate actually lands

The support of b forces p comparable to K/d and q comparable to K/e,
so p,q are larger than both moduli for large K. For fixed r the equation
dp+eq=r requires p=d^(-1)r mod e and q=e^(-1)r mod d when (d,e)=1.
Hence the relevant residue pair runs once over the product of the two
unit groups as r runs through units mod de. In physical coordinates the
windows have lengths W/d and W/e, and cover W/(de)>=K^.698 periods
at the stated upper bounds. The relevant range
K^.98<=W<=K^.999 does NOT satisfy the short-shift hypothesis
W<=K^(1/6) of LongPairLocal. The arithmetic density in §2 of that note
does transfer: its g=1 specialization is exactly S_de. It is the
separate argument in SeparatedPrimeResidual §3, not the error estimate
in LongPairLocal, that makes the entire weighted local term negligible.

More importantly, fix m before applying the two residue decompositions.
Let U_i be the sum over p=i mod e with weights
log p b(dp/K) exp2(mdp/K), and V_j similarly for q=j mod d.
Write U_i=Ubar+U_i^0 with Ubar the average over unit classes and
sum_i U_i^0=0; likewise V. Then exactly
   sum_{i,j} U_i V_j = phi(e) phi(d) Ubar Vbar.
All three terms containing a zero-mean discrepancy vanish, including
the product U_i^0 V_j^0. No smallness of any individual discrepancy
is needed. The factor exp2(-m) and integration against h preserve this
identity. This is why standard AP dispersion around the full prime
average, even stronger than the conclusion of Maynard
https://arxiv.org/pdf/2006.06572 Corollary 1.2 on its stated moduli,
does not by itself bound this particular principal-principal product:
it controls the complementary residue directions. This is not a
negative assertion about all possible uses of dispersion inside a
Vaughan or other identity.

## 2. A concrete signed dispersion test with the actual bandwidth

For clarity take real b and the actual imaginary odd H0, so the inverse
window A is real odd. Finite complex linear combinations work by
bilinearity. In Fourier convention fhat(t)=integral f(u)exp2(-tu)du,
choose a fixed real even smooth function phi with phihat compactly
supported off zero and equal to 1 on 1<=|t|<=2. Set
   psihat(t)=H0(-t).
Then psi is real odd, and both windows are Schwartz of integral zero.
Write
  P(x)=sum_d a_d sum_p log p b(dp/K) phi((x-dp)/W),
  Q(x)=sum_e c_e sum_q log q b(eq/K) psi((x-eq)/W).
No factor 1/W is included. These are genuine localized prime residuals;
the continuum contribution weighted by b is rapidly small on the Fourier
support because that support misses zero at frequencies comparable to M.
One may also keep these prime sums exactly as written. By convolution
   (1/W) integral P(x) Q(K-x) dx
       = sum_{d,e} a_d c_e sum_{p,q} log p log q b(dp/K)b(eq/K)
                         A((dp+eq-K)/W).                                  (1)
Indeed the inner integral is (phi*psi)((K-dp-eq)/W), and Fourier
inversion gives exactly A with the indicated sign.

The lack of a coprimality condition on (1) is intentional. For the
original centered S_m packets, every nontrivial divisor j|d satisfies
j<=D1 and the sum over e with j|e is negligible by the right-hand
multiple identity in SeparatedCoprimeTransfer. This holds at each
m in the support of h. By inclusion-exclusion the unrestricted and
coprime centered packets agree to arbitrary power precision. Replacing
the packets by prime sums on either side of this equality costs
O(K^.97) for the entire pair sum by the absolute replacement estimate
in SeparatedPrimeResidual §2; it does not require summing a new error
over the divisors. Thus (1) is B(K,K)+O(K^.99), or equivalently the
weighted coprime discrepancy in SeparatedPrimeResidual (1) up to that
error, using its uniform arithmetic local subtraction.

In the language of reflected dispersion, define
  V_+ = integral |P(x)+Q(K-x)|^2 dx,
  V_- = integral |P(x)-Q(K-x)|^2 dx.
The actual signed shell is (V_+-V_-)/(4W)+O(K^.99).
This gives a direct sufficient estimate
  |V_+-V_-| << K W log K                                                    (2)
uniformly per dyadic shell, or more weakly it suffices to control the
signed sum of (V_+-V_-)/W over all these shells by O(K log^2 K).
There is no need to bound V_+ and V_- separately to claim this reduction.
Neither (2) nor its weaker summed version is proved here.

To see the scale of the gap, for a shell with a fixed gap to the ends
of the admissible band one can take phihat supported on a slightly
wider admissible band. At the two end shells one can instead use the
same elementary Poisson proof of the multiple identities with bounds
m between M/2 and 3M: the available polynomial margins and D1/(2R)
and D2/(2R2 D1) >=4V allow this; take phihat supported in
.75<=|t|<=1.25 times the outer endpoints (i.e. .75<=|t|<=2.5).
Then Plancherel and both unrestricted multiple identities give
   integral (|P|^2+|Q|^2) dx << K W log^2 K.
In detail the multiplier is W phihat(W alpha) or W psihat(W alpha);
upon putting m=-K alpha, each side is bounded by a constant times
(W^2/K) integral_{|m|~M} |S_m(K)|^2 dm plus negligible and
prime-power replacement errors. The latter are harmless: uniformly
the change in either summed packet is at most
  C K^(1/4) sqrt M log K max(D1,D2)^(3/4) << K^.43
by SeparatedPrimeResidual §2. The smooth RH local-energy proof of
lane2/MicrolocalRH on X=K gives O(K M log^2 K) for the last integral
(the fixed compact envelope only simplifies that proof). Since
W^2 M=K W this yields the asserted cost. Thus taking separate
variances by Cauchy loses exactly one available logarithm compared
to (2). This identifies both the genuinely applicable method and the
averaged arithmetic datum it would still have to gain. The comparison
does not assume a pointwise two-prime asymptotic.

