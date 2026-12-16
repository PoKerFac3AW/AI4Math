# Off-diagonal dilation is elliptic at each active pair of zeros

Paper theorem under RH for the balanced packet of lane1/ExactWeightDilation
and lane1/EqualDilationContraction. It uses the actual Selberg coefficients
in those notes. This gives a constraint on possible proofs, not a bound
for the remaining signed correlation.

## 1. An individual-zero identity before forming the bilinear sum

Keep K^δ≤|m|≤V, R V²≤K^{1−δ}, D=8RV. Take b supported in [β,1−β]
for fixed 0<β<1/2, e(x)=exp(2πix). Let
 J={ρ=1/2+iγ: ζ(ρ)=0, πβ K^δ≤|γ|≤4πV}
with multiplicity. For any such ρ, each r≤R, and any fixed A>0,
 ∑_{r|d} χ(d/D) d^{−ρ} ≪_A K^{−A}.                                      (1)
Here χ is the exact smooth cutoff of ExactWeightDilation. This is
stronger than just (1) of that note at a given packet: no cancellation
between distinct zeros is needed.

Indeed put Y=D/r≥8V. For Re z>1 Poisson summation gives
 ζ(z)−∑_{j≥1} χ(j/Y) j^{−z}
   =Y^{1−z} ∑_{k∈ℤ} ∫₀^∞ (1−χ(v)) v^{−z} e(−kYv) dv.
At k=0 integrate by parts to continue as
 (1−z)^{−1} ∫ χ'(v) v^{1−z} dv.
At z=ρ this is O_B((1+|γ|)^{−B}) by compact smoothness in log v.
For k≠0 the integrals continue to Re z>0 by integration by parts,
locally normally summable in k after at least two integrations.
At z=ρ use phase −2πkYv−γ log v. On v≥1/2 its derivative has modulus
at least π|k|Y, since |γ|≤4πV. The j-th derivative of the reciprocal
phase derivative is O_j((|k|Y)^{−1}v^{−j}) there. Thus B≥2 integrations
yield O_B((|k|Y)^{−B}), with no endpoint terms. The continued identity,
ζ(ρ)=0, and the polynomial bounds on Y now prove (1) after multiplying
by r^{−ρ}. Only the growth of the two height endpoints was needed.

With λ_1=1 and polynomially bounded λ_r as there, take
 a_d=χ(d/D) ∑_{r|d,r≤R} λ_r. Then, individually for ρ∈J,
 L(ρ):=∑_{2≤d≤D} a_d d^{−ρ}=−1+O_A(K^{−A}).                              (2)

## 2. The exact mixed operator on the active zero table

Put I_m(ρ)=∫ b(v)e(mv)v^{ρ−1}dv, and
 H(ρ,ρ')=∫ h(m)e(−m) I_m(ρ)I_m(ρ')dm,
with h of polynomial L¹ norm as in ExactWeightDilation. Then
 ∑_{2≤d,e≤D,d≠e} a_d a_e B(K/d,K/e)
   = ∑_{ρ,ρ'∈J} K^{ρ+ρ'} H(ρ,ρ') [1−M(γ+γ')] + O_A(K^{−A}),               (3)
 M(u)=∑_{2≤d≤D} a_d² d^{−1−iu}.
There is no conjugation. This holds also if one sign of m is used
alone. The two zeros needed on that sign of m have the same sign
of ordinate, opposite to m, up to a rapid error.

For completeness the compact prime explicit formula gives uniformly
for 1≤d≤D, X=K/d,
 S_m(X)=−∑_{ρ∈J} X^ρ I_m(ρ)+O_A(K^{−A}).
Indeed X≥K^δ V/8. For the Λ sum shift the Mellin integral for −ζ'/ζ
past the pole and nontrivial zeros and to the left of any fixed number
of trivial zeros, ending on a fixed negative odd line Re z=−B.
The pole cancels the unweighted Poisson zero harmonic. Nonzero
harmonics in the unweighted sum cost O_j(X^{1−j}) since |m|=o(X).
Each fixed trivial zero costs O_j(X^{−2}|m|^{−j}) by v-integration.
On the negative line −ζ'/ζ is O_B(log(2+|Im z|)) by the functional
equation, and I_m there has weighted L¹ norm O_B((1+V)log(2+V)):
use a trivial estimate up to 4πV, then rapid nonstationary decay.
Thus choose B sufficiently large for the line error. The contour
shift uses the standard heights away from zeros as in MicrolocalRH;
the Mellin test decays rapidly for each fixed K. Outside J repeated
integration in log v yields O_j((|m|+|γ|)^{−j}) because the derivative
is 2πmv+γ. The same applies to the wrong sign. Unit zero counts and
the polynomial number and size of terms make the omitted error rapid.

Insert the explicit formulas in the mixed form. The coefficient at a
pair is L(ρ)L(ρ') minus the equal-dilation sum M(γ+γ'); (2) proves (3).

## 3. Exact meaning for the Selberg minimizer

For the specific λ_r of EqualDilationContraction and the parameters
there, ∑_{d≥2} a_d²/d<.99. Hence
 Re(1−M(u))>.01,    |1−M(u)|≤1.99
for EVERY real u. In particular there is no small mixed multiplier
even at the genuine total heights. More strongly, this is invertible
on signed sums with a freely translated common carrier: if
 Z(y)=∑_{ρ,ρ'∈J} K^{ρ+ρ'} H(ρ,ρ') exp(i(γ+γ')y),
and Z_mix(y) inserts the factor 1−M, then
 Z_mix=(I−C)Z,        C f(y)=∑_{d≥2} (a_d²/d) f(y−log d).
For the real or imaginary part separately the inverse on bounded
functions is ∑_{j≥0} C^j with norm ≤100. This is not a bound at a
single carrier from data at that carrier alone.

Finally (1)–(3) still hold at the zero-table level after multiplying
the contribution of each zero by a fixed unit phase, the same at
all dilations (impose conjugate phases for real inputs). No claim
is made that these rotated data are prime coefficients. This explains
why the exact dilation constraint can reject a spatial perturbation
of primes while still imposing no restriction on an adversarial
rephasing of the actual zero expansion. A saving would have to use
the true joint phases in H and K^{i(γ+γ')}, or additional arithmetic
information, not a supposed independence of d and e.
