# Finite common-factor carrier beyond the 5/6 cutoff on long physical shells

Paper argument under ordinary RH. In the actual continuous mirror of
BlueMirrorAssembly with either fixed or independently averaged cutoffs,
use smooth doubled partitions on first and second primitive numerators,
and dyadic ranges g~G,u~U,v~V,a~Y1,a'~Y2, as in SharpMirrorOperator
(SMO). Set L=ceil(log(2X)), T=X Y1/(G U), so Y2 is comparable to
Y1 V/U on the support. Fix rho>0 and any required log saving H0.
In the range
    U,V <= T^(1-rho),
    log G >= A L^(2/3) (log L)^(1/3),
    T>=X^rho,                                                   (1)
the aggregate contribution is O_{rho,H0}(X/L^H0) for sufficiently
large fixed A=A(rho,H0). The proof allows arbitrary fixed monomial
cuts on denominators (including lcm and ordering), but uses smooth
numerator profiles, not a sharp internal selection of numerators.
The gain over MirrorFiveSixths is localized: no claim for larger
U,V or tiny T. No reciprocal zeta moment is needed for (1).

## 1. A weighted upper bound with arbitrary bounded coefficients

If P(w)=sum_{n~N} c_n n^(i w), |c_n|<=1, N<=Z^(1-rho/2), Z large,
then, uniformly in real b with |b|<=2Z,
  int_{|w|<=Z} |P(w)|² |zeta(1/2+i(w+b))|² dw
                 <<_rho Z N log(2Z)^C_rho.                       (2)
Assume N>=1/2; signs of either height may be reversed. The assertion
only requires a fixed log power, not the optimal exponent.

Here are details. For a sum S(w)=sum_{p<=x} a_p p^(i w)/sqrt p,
|a_p|<=1, and integer k>=log log(3Z) with 2N x^k<=Z, the elementary
mean-value theorem applied to P S^k yields
 int_{|w|<=Z}|P|² |S|^(2k) dw << Z N (C k log log(3Z))^k.           (3)
In fact if r_k(m)=k!/prod_p v_p(m)! for m a product of k such
primes, zero otherwise, the coefficient square sum is at most
 C N sum_{m,n} r_k(m) r_k(n) gcd(m,n)/(mn).
For products matched by i m=j n the number of pairs i,j~N is
at most 2N gcd(m,n)/max(m,n), and max(m,n)>=sqrt(mn).
For R=sqrt(k/log log(3Z))>=1 the double sum is bounded by
 (k!)² R^(-2k) prod_{p<=x} sum_{i,j>=0} R^(i+j)/(i! j! p^max(i,j)).
For p<=R² use exp(2R/sqrt p), costing exp(O(R²)) in total.
For p>R² separate total degree one and use max(i,j)>=(i+j)/2 for
the other terms. This gives 1+O((R+R²)/p), and the product costs
exp(O(k)). This proves (3).

For log|zeta|>=V>=C_rho log log(3Z), use Soundararajan's RH
Proposition, https://arxiv.org/pdf/math/0612106 , with lambda=1,
x=Z^(C0/V) for a sufficiently large fixed C0. The classical
polynomial growth bound guarantees V<=C log Z; increase C0 so x>=2.
If |w+b|<sqrt x one can instead bound |zeta| by polynomial growth
there, but this alone is NOT sufficient for the weighted tails.
To avoid this problem apply the following dyadic variant: on each
range W<=|w+b|<=2W, W>=4, choose x=W^(C0/V). The local polynomial
bound gives V<=C log W, so x>=2 and x<=W² for the stated V;
the fixed bounded heights cost nothing. The proposition gives
 |S(w)|>=V/2
after discarding the prime powers at cost O(log log(3Z)), since
the pole-free height is W and the error is O(log(2W)/log x).
The shift b is absorbed in the coefficients of the prime sum.
Take k=floor(c_rho V) with c_rho positive sufficiently small that
2N x^k<=Z, enlarging the lower constant on V afterwards. Then (3)
and Markov bound the |P|²-weighted measure by
 Z N (C k log log(3Z)/V²)^k << Z N exp(-4V)
on each height bin, on increasing C_rho again. The extra O(log Z)
bins are harmless. Sum the upper tails in steps of one; below the
threshold use the ordinary mean square. This proves (2).
The proof permits fixed twists of ANY size inside c_n.

## 2. Keep the denominators finite instead of shifting their lines

Use the centered numerator measures of BlueMirrorHardShift (BHS)
section 1 on both sides, before opening the arithmetic flags.
For T>=X^rho, the same subtraction negligibly changes the physical
expression: the continuous primitive main term is a multiple of
an integral whose Fourier frequencies n Y_i/q_i are >>T/L²;
integrate a fixed sufficiently large number of times. The omitted
K tails are harmless by BHS. All other cuts depend on denominators
only. Separate sharp monomials and log weights as in BHS section 3,
so the denominators acquire twists bounded by X^B for fixed B and
the total absolute cost is polylogarithmic. Here and below polynomial
gaps for sharp cuts are used only at integer denominators.

Keep u,v in their original finite doubled ranges. On log u, log v
take Fourier inversion of the SMO compact physical symbol at REAL
PART ZERO: no contour shift or reciprocal zeta factors. As in SMO
(3), for fixed y the denominator polynomials have frequencies
w1,w2 with the same effective w_i (up to sign) on their respective
numerators, and the kernel is the Fourier transform in x-c,
 c=log(g/G), with carrier e(T exp(-x)). The imaginary twists from
the sharp cuts may simply be retained on u,v in the coefficients
of their polynomials and on g as beta log(g/G). The pure one-variable
real powers from denominators are bounded on their doubled supports.
For precision, in the original amplitudes the factor from W K K,
d alpha and b_q b_q' is of scale X/(G V Y1); smooth normalized
factors of u/U,v/V,g/G may be left on the respective integer variables.
The change of variables x=log(gu/(GU A1)), y=T log(A2 u V/(A1 v U))
of SMO has Jacobian 1/T, with A_i=a_i/Y_i. It leaves the factors
 A1^(i w1), A2^(i w2), exp(-i w2 y/T),
and the common symbol independent of a,a' and g apart from x-c
and the g carrier as in SMO (5). The fixed compact envelopes in
x,y may be inserted before Fourier inversion since the original
finite supports imply them. With the Gevrey profiles of BHS, restrict
|w_i|<=Z=T L^C with a sufficiently large fixed C, by the repeated
integration argument there. Since the sums here are finite with
polynomially bounded total weight, the required inverse-power tails
are weaker than those in MirrorFordCutoff. The only high twists act
on the arithmetic variables, not on the physical symbol.

## 3. Arithmetic indices, the two norms, and the g kernel

After the two logarithmic harmonic indices m1,m2 are fixed, the
remaining coprimalities against those fixed integers stay on the
respective variables. In the other tests use inclusion-exclusion on
the edges
 (g,u), (g,v), (u,v), (a,u), (a,g), (a',v), (a',g).
Each selected prime enforces divisibility on both endpoints; denote
the five resulting squarefree lcms by l on g, d1,d2 on the numerators,
and j1,j2 on u,v. Centered numerator operations are linear on the
lcm flags, including the continuous part if d_i>Y_i. The total
absolute cost with weights
     l^(-3/4) (j1 j2 d1 d2)^(-1/2)
is at most L^C: each nonempty subset of edges at a prime p costs
at least p^(-1) in decay, with boundedly many such subsets.
No pointwise bound on tau(m1 m2) will be required.

For side i=1 put N=U/j1, B1=Y1/d1 (similarly V on the other side).
The denominator polynomial on multiples of j1 is up to a unit phase
a polynomial P of length parameter N with uniformly bounded coefficients.
Its partner is exactly the centered numerator in BHS (2),
  A_B1(w)=sum_n f(n/B1)(n/B1)^(i w)-B1 int f(z) z^(i w) dz.
The Mellin formula in BHS section 2 places it on the critical line
as sqrt(B1) times an integral of zeta(1/2+i(v-w)) with a rapidly
decreasing smooth Mellin weight in v. Thus (2) and Minkowski give
   ||P A_B1||_2 << sqrt(T U Y1/(j1 d1)) L^C_rho
on |w|<=Z. For |v|>2Z the polynomial growth bound and rapid weight
decay suffice since T>=X^rho; the factor sqrt(B1) is retained there.
The same estimate holds on the second side. No fourth moment of
P or sign cancellation in its coefficients is needed.

The finite g kernel is the one in SMO (5), with sigma=0. Its sup
is bounded by
    O(G l^(-3/4) tau(m1 m2) L^(-C1))
for any prescribed fixed C1 if A in (1) is chosen last. Indeed for
l>G^.1 use the trivial bound; otherwise expand squarefreeness and
exclude primes dividing l m1 m2 as in MirrorFordCutoff (8), retaining
tau(l)<=C l^.25. Progressions of step > (G/l)^.5 are paid trivially.
The others have length parameter M>>G^.45. Their phases are the
logarithmically twisted reciprocal sums of MirrorKaratsubaCut section 2:
for Q=max(T,|beta|) up to constant factors, log Q between c_rho L and
O_B(L), the proof there gives relative saving
 exp(-c_B (log M)^3/L²)
when log Q/log M>=1/2; the complementary second/third derivative
test saves a fixed power of T. Thus we save exp(-c_B' A³ log L)
before the bounded-variation polylog losses. The harmonic m1,m2 sums
including tau(m1 m2) cost only log powers.

Finally apply SMO's Plancherel bilinear pairing at fixed y and integrate
the O(L³) y range. The normalization, apart from polylogs, is exactly
  X/(G V Y1 T) * T sqrt(U V Y1 Y2) * G << X,
using Y2 comparable to Y1 V/U. Take C1 large enough to pay the finite
Euler, separation and dyadic costs and the desired saving. This proves
(1) for the true signed reflection. It does not dispose of denominators
above the indicated T threshold.

