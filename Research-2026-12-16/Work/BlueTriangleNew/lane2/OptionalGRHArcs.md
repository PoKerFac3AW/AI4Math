# Optional Dirichlet GRH: pointwise nonzero arcs through X^(1/3)

Paper theorem. In this file ONLY, assume GRH for Dirichlet L-functions
(including ζ). This is stronger than ordinary RH and is not an unconditional
or RH-only solution. Let X be large, L=log X, η smooth on [0,∞), equal
to 1 on [0,1] and zero on [2,∞), E_X(t)=∑_{m≥1}(Λ(m)−1)η(m/(3X))e(mt).
Use circle measure, e(t)=exp(2πit) and |t| the distance to zero.

For any selection of integers 2≤q≤√X take real q≤P_q≤√X and assume
∑_q qP_q≤C X. Let A be the union over these q, (a,q)=1, of
  |t−a/q| ≤ P_q/(qX).
Then
  ∫_A |E_X(t)|²/|t| dt ≪_C X L².                                           (1)
Thus ALL these arcs contribute O_C(X L²) at every triangle center
even with any bounded mask of modulus ≤1. In particular one may take
P_q=P=X^{1/3} for all q≤P, or P_q=√X for all q≤X^{1/4}.
Unlike the existing RH near-rational estimate, this pays absolute energy
through the displayed endpoint and needs no rotation or sign condition.
The arc at zero is excluded.

## 1. Two primitive estimates with the principal pole subtracted

Write W(β)=∫₀^∞ η(x/(3X))e(βx)dx. For each character χ mod q with
primitive inducer χ* put
  R_χ(β)=∑_{m≥1}Λ(m)χ(m)η(m/(3X))e(βm)−1_{χ principal}W(β).
For 1≤U≤√X/q uniformly
  ∫_{|β|≤U/X}|R_χ(β)|²dβ ≪ U L²,                                          (2)
  |R_χ(β)|≪ √(X(1+X|β|)) L  for |β|≤U/X.                                  (3)
Here and below missing prime powers at primes dividing q have total
weight O(L²); their contributions to both bounds are harmless.

For detail, follow the Mellin shift of MicrolocalRH §2 on smooth
blocks x≈Y, with uniform profiles on [1/2,2], Y dyadic, 8<Y≤12X.
Bounded initial scales, including the short missing part of W, cost O(1).
For χ* the pole has been subtracted and the trivial zeros contribute O(1)
per block, including a possible zero at 0. This follows by Mellin
inversion of −L'/L and shifting left, taking limits away from the
trivial zeros; the negative integral powers of x on x>4 sum absolutely.
The remaining terms up to sign are
  I_γ(β)=√Y Y^{iγ} ∫ g(y)y^{−1/2+iγ}e(βYy)dy
over the nontrivial zeros of χ* with multiplicity, using GRH. The
standard unit-interval zero count is O(log(2q(2+|γ|))). For example
apply the real-part partial fraction formula of the completed primitive
L-function at 2+iγ, using Stirling, absolute convergence at 2 and the
nonnegative contributions of all zeros (cf. HighSevenTwelfths §2).

Put B=UY/X. For |γ|>100(1+B), two integrations by parts in log y
bound the entire tail by O(√Y L/(1+B)), uniformly on the β interval.
For the rest, full-line Plancherel in β gives the squared integral
  ∫ |g(x/Y)|² |∑_{|γ|≤100(1+B)} x^{iγ}|² dx/x ≪ (1+B)L²:
majorize the fixed-length log interval by a smooth bump and sum its
kernel O((1+|γ−γ'|)^{-2}) by the unit count. For B<1 instead use
the pointwise bound O(√Y L) and integrate over length 2B/Y.
Including the tail the block therefore costs O(B L²) in (2). The
square roots sum geometrically, proving (2). For (3) redo the cutoff at
B'=Y|β|; for B'≥1 the second derivative of the phase in log y has
modulus ≍B', so each remaining integral is O(√(Y/B')) by the second
derivative test. For B'<1 use the trivial bound per integral. This gives
O(√(Y(1+B')) L) in both cases, and (3) follows by summing in Y.

## 2. A full numerator sum before the singular weight

On t=a/q+β in A expand the additive phase on the units:
  E_X(t)=μ(q)W(β)/φ(q)+∑_{χ mod q} c_χ χ(a) R_χ(β) + O(L²+1/|t|),
where we use the matching Gauss coefficients (conjugations may be
exchanged consistently), |c_χ|≤√q/φ(q). The bound follows by inducing
the Gauss sum from its primitive conductor f, giving modulus
|μ(q/f)χ*(q/f)|√f before division by φ(q), and the principal coefficient
is μ(q)/φ(q). The error includes nonunit prime powers and the entire
unweighted smooth geometric sum. Put U=P_q/q. Because |β|≤1/(q√X),
for 1≤a<q we have 1/|t|≪q/min(a,q−a). In particular its maximum is
O(q) and its sum over a is O(q log(2q)).

By character orthogonality at fixed q and (2),
  ∑_{a∈(ℤ/q)×}∫_{|β|≤U/X} |∑_χ c_χ χ(a) R_χ(β)|²dβ
    = φ(q)∑_χ |c_χ|²∫_{|β|≤U/X}|R_χ(β)|²dβ ≪ qU L².
After inserting the maximal weight the cost is O(qP_q L²), as required.
It is important to sum over a before charging the weight. The error
term above is O(√X L) uniformly; its squared integral summed over
a is also O(qU L²). Overlaps of arcs cause no problem for an upper
bound by a sum of nonnegative integrals.

For the pole use ∫_ℝ |W|²≪X and the summed weight. It costs
  ≪ X∑_{q≤√X} q log(2q)/φ(q)² ≪ X L².
Indeed (q/φ(q))²=∑_{d|q}g(d) where g is multiplicative supported on
squarefree integers with g(p)=(1−1/p)^{−2}−1=O(1/p); ∑g(d)/d is finite.
This proves (1). The pole contribution alone is thus affordable even
on all the Dirichlet arcs with P_q=√X.

## 3. Ordinary RMS on the larger band up to the square-root boundary

Let b_X be a common multiplier bounded by one and supported on
U₀/X≤|t|≤1/2, U₀≥√X. Define H_X(n)=∫ b_X(t)E_X(t)² e(−nt)/(1−e(t))dt.
Then
  ∑_{n∈ℤ}|H_X(n)|² ≪ X^{7/2} L⁴/U₀ + X³ L²(log L)².                     (4)
In particular for a box of ≍X integers the RMS is O(X L²) at U₀=√X,
and O(X L^{3/2}) at U₀=√X L. This is not pointwise.

For |t|>1/√X Dirichlet approximation gives a reduced a/q with q≤√X,
|β|≤1/(q√X), and necessarily q≥2, q≥1/(2|t|). By (3) the Gauss sum
of the remainders costs O(√(qX(1+X|β|))L)≪X^{3/4}L. The pole costs
O(X/φ(q))≪X|t| log L by Mertens' bound, and the other errors are smaller.
Hence |E_X(t)|≪X^{3/4}L+X|t| log L. On V/X≤|t|≤2V/X, the total squared
energy is O(V L²) by MicrolocalRH (3), or global Parseval for V≥X/8.
Applying the preceding supremum to the other two factors of |E_X|⁴
and multiplying by O((X/V)²) gives
O(X^{7/2} L⁴/V + X² V L²(log L)²).
Sum disjoint shells from V=U₀ and use Parseval in n to obtain (4).

For |t|<1/√X the same approximation can be the fraction zero; (3)
then has the former √(X(1+X|t|)) L scale. No one-log improvement for
the weighted Mellin energy of ZetaOneAdditive (6) follows from this
argument. The unresolved signed complement also includes larger
denominators beyond (1); the optional GRH results do not prove the
original RH-only statement.
