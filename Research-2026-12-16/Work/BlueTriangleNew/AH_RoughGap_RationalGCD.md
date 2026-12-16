# RationalAtom: cancelling the actual large common factors of the near differences

Use AH_ArithmeticDual.RationalAtom, especially its (1), with its notation and
smooth f. The estimate uses RH and the high-zero separation for the uniform
bound on P_G only, **not** strong AH. It is on the positive height window w.
Put g=(D,D'), h=(N,N'). For p≠p' the exact gcd of the two sides of the near
difference pDN'−p'D'N is gh: the two reduced fractions have internal gcd one
and the primes exceed all four rational labels. Also (g,h)=1.

For an entrywise multiplier B(g,h) write Q[B] for the double sum of the
actual square E_w |Y_δ|², retaining the original height transform and signs.
For every fixed smooth compactly supported function Φ on the plane,

    limsup_T | Q[Φ(u_g,u_h)] − Φ(0,0) Q[1] | ≪_Φ δ.                 (1)

There is a hard version. Write n_{>b} for the full part of n on primes
larger than T^b. For fixed b>0 and arbitrary complex |F|≤1 even varying
with T,δ,

    limsup_T | Q[F(g_{>b},h_{>b})] − F(1,1) Q[1] | ≪_b δ.           (2)

Both statements hold unchanged when restricting to p≠p' and to the real
near differences in RationalAtom §3, for every fixed κ>0. In particular
strong AH would force ≥1 (in the iterated lower limit) on the terms for
which no prime >T^b divides the near difference **and both product sides**
(i.e. it cannot divide the common gcd). No assertion is made about primes
dividing just the difference. Neither (1) nor (2) deletes the microscopic
gcd by a hard cutoff at 1. They control signed scalar sums, not total
variation in arbitrary close pairs.

## 1. Positive divisibility squares and the moved centre

The divisor mask 1_{d|g,e|h} gives precisely the nonnegative square Q_{d,e}
of the restricted polynomial d|D, e|N. It vanishes unless d is squarefree
and (d,e)=1. Let θ<1/2 be as in RationalAtom and restrict d,e≤T^θ.
Write D=dA, N=eB and a=u_d, b'=u_e. Remove the common phase
(d/e)^(-it) and scalar μ(d)d/φ(d)/√(de). The remaining polynomial is the
frequency filter D_δ(u−c) of P_G R_a, with c=1−a+b' and

    R_a = − Σ_{A,B≤T^θ,(A,B)=1}
          μ(A) A f'(u_A+a) (A/B)^(-it) / (L φ(A) √(AB)).

For exact equality impose additionally (A,de)=1,(B,d)=1. No moving cutoff
A/B is necessary: G is a fixed positive distance from 1 and the filter
forces u_D−u_N>0 for sufficiently small δ. Hence eB<dA<T^θ automatically.
The same removal of the moving cutoff works with an additional fixed
smooth multiplier on u_D,u_N (allowing dependence on b' in R).

For a real t use a compact smooth height cutoff ψ(t/(2πT)) identically
one on a neighbourhood of supp w, supported inside (0,∞). Apply the
filter instead to ψ P_G R_a. The change on supp w is O_{δ,J}(T^−J)
for each J by Schwartz tail decay of the translation kernel, scaled by L,
and trivial polynomial bounds. The norm used below is dt/(2πT) on the
full real line. By rational spacing ≫T^−2θ and the high-window bound on
P_G, for j=0,1,

    ‖ψ P_G ∂_a^j R_a‖² ≪ 1,

uniformly for a in [0,θ], and the same bound for the exact restricted
polynomial. Indeed ∑_{A≤X} (A/φ(A))²/A ≪ log(2X) by expanding its
squarefree divisor sum, and ∑_{B≤X}1/B≪log(2X). The part removed by
the extra coprimalities has squared norm ≪ ∑_{r prime|de}1/r + o(1)
uniformly: for r|A bound (rA'/φ(rA'))² by 4(A'/φ(A'))², and for
r|B use the harmonic sum. The spacing errors decrease to arbitrary powers
by smooth integration on a proportional height majorant. Boundedness of
the filter on full-line L² therefore gives

    Q_{d,e} ≪ (d/φ(d))²/(de) ·
        [ ∫_{|u−1+a−b'|≤δ} H_T(u) du + ∑_{r|de, prime}1/r + o_δ(1) ],    (3)

with nonnegative H_T independent of d,e,δ and ∫ H_T ≪ 1. To see this use
the Fourier transform in units u (wave exp(−itLu)) normalized by
Plancherel in dt/(2πT). For H_T take the sum over j=0,1 of the integrals
in a of the absolute squares of the transforms of ψ P_G ∂_a^j R_a.
One-dimensional Sobolev evaluation in a dominates every required
transform, up to a fixed constant. A second smooth parameter uses the
same argument twice including the mixed derivative. Without the spectral
gain we always have Q_{d,e} ≪ (d/φ(d))²/(de) uniformly in the limsup.
This argument makes no spacing assumption for pA/B.

## 2. Averaging the shifted passbands, including close cancellations

For the multiplier g^(iξ/L) h^(iτ/L) use divisor coefficients
λ_ξ=μ * n^(iξ/L) and λ_τ, so for every prime power r^k, k≥1,

    |λ_ξ(r^k)| ≤ min(2, |ξ| u_r).

Use positive weights W_ξ(d)=|λ_ξ(d)|(d/φ(d))²/d for d≤T^θ, and similarly
for e (the extra φ factor is harmless). Their masses are ≪(2+|ξ|)^C,
by the Euler product, splitting the prime sum at u_r=1/(2+|ξ|) and using
Mertens' estimates on both sides. For fixed ξ the mass on nonsquarefree
numbers tends to zero by dominated convergence in ∑_r O(1/r²).
The weighted cost of ∑_{r|d}1/r also tends to zero by the same argument.

On d>1 the mass in any interval of u_d of length ℓ is
≪ (2+|ξ|)^{C+1}(ℓ+1/L)+o_ξ(1). Indeed omit the squareful part as above,
mark any prime r|d, put d=rm and sum over r first with weight at most
4|ξ|log r/(rL); use ∑_{r≤x} log r/r=log x+O(1) for primes and sum W_ξ(m).
Consequently the product weights off (d,e)=(1,1) have mass
≪poly(2+|ξ|+|τ|)δ + o_{ξ,τ}(1) in every strip
|u−1+u_d−u_e|≤δ. If d>1 hold e fixed, otherwise use e>1. This includes
the region where a−b' is arbitrarily small.

Sum (3) with these weights (counting its prefactor just once) and use
∫H_T≪1. This proves (1) on exponential tests after subtracting the
(1,1) divisor term. Fourier inversion gives the smooth assertion since
the unrefined bound and the Euler products provide polynomial domination,
uniform in T for fixed δ and with constants bounded as T→∞.

For (2) use double Möbius inversion on the >T^b parts. Its coefficients
are supported on d,e composed of these primes and bounded by
2^{ω(d)+ω(e)}. Replace each λ majorant at r^k by 2·1_{u_r>b}.
The mass is now O_b(1); the marked-prime estimate follows from
1_{u_r>b}≤u_r/b and the two vanishing error estimates are uniform.
This proves (2), including for discontinuous masks on the large primes.

Finally for both assertions, remove the common p by the diagonal
O(δ)+o(1) and smooth spacing of RationalAtom §3, valid for bounded
entrywise masks. Remove the far pairs by the same Fourier decay there.
The argument neither controls the remaining signed sum on genuinely
different primes nor proves or refutes AH. It distinguishes a common
factor of the two products from a large prime factor merely of their
difference.

