# Arithmetic dual XV — the missing-sites inner quotient fixes the whole ratio spectrum

Conditional paper theorem under the strong AH of Stage95. No independent occupation or exact periodicity of the occupied set is assumed. This gives necessary conditions, not a contradiction.

Let Ξ(t)=ξ(1/2+it) with ξ the completed entire Riemann function, L=log T, and a>0 fixed. Use
    E_a(t)=Ξ(t+ia/L)/Ξ(t−ia/L),    c_a=exp(−a),     r_a=c_a².
Take t uniform on [AT,BT], 0<A<B fixed, or use an absolutely continuous fixed compact height density there. All real-height values are unimodular at large height. By Stirling uniformly on that interval
    E_a(t)=c_a ζ(1/2−a/L+it)/ζ(1/2+a/L+it) + O_{a,A,B}(1/L).
Indeed the completion quotient is (t/(2π))^(−a/L)(1+O_a(1/t)) up to the phase exp(−iπa/(2L)) and a relative error O_a(1/t); on the real axis use exact modulus one for the completed ratio. In what follows E always denotes the **completed** ratio.

For a,b>0 set d=a+b, C=exp(−d), R=exp(−2d), and
    H_ab(u)=C · (4ab/d) sinh(du)      (0<u<1).
In the frequency convention exp(−iuh), the limiting cross spectral measure of E_a,E_b at scale t+h/L is exactly
    C δ₀
    + Σ_{j≥1} C (1−r_a)(1−r_b) R^{j−1} δ_{2j}
    + Σ_{j≥0} R^j [ H_ab(u) du on 0<u<1
                      + H_ab(2−u) du on 1<u<2 ] translated by 2j.    (1)
In particular there are no atoms at odd integers. More information than (1) is available: the high open band (1,2) is the reflected **inverse arithmetic polynomial** in §4, with the same phase for every a. This is an actual signed model, not just a compatible density.

## 1. Stationary local limits

Pass to any joint stationary subsequential limit of the translated functions E_a(t+h/L) (any finite list of a), the locally finite configuration of scaled real zeros d_γ=L(γ−t), and the phase Φ_T(t+h/L) of Stage102 §2. We explain the compactness and phase convention.

The high real zeros are ≫1 apart in the scaled coordinate. The finitely many off-line exceptions are harmless at these heights. Logarithmic differentiation of the Hadamard product of Ξ gives, locally uniformly in real h,
    (d/dh) log E_a(t+h/L)
        = −2ia Σ_γ 1/((h−d_γ)²+a²) + o(1).                         (2)
The linear exponential terms cancel, and the sum of differences converges absolutely. Zeros at unscaled distance ≫T contribute o(1) by ordinary zero counting; at comparable heights the tail beyond scaled radius K costs O_a(1/K) by separation. This gives local equicontinuity, compactness and the limiting differential equation. Translation by fixed h/L preserves the limiting law by absolute continuity of the height density. One can use constant phases Φ_T(t) exp(−2ih) in this joint convergence: Stage102 (5) gives the needed asymptotic translation law in mean square for every fixed h. Indeed the error to the polynomial near frequency 2 is O(δ) in L²; on translation the new multiplier differs from exp(−2ih) by O_h(δ) on its support. For precision the latter bound follows by applying Stage102 (3),(4) to the difference test reflected around 2: its value at zero vanishes and its limiting second moment is the integral against |v| on the reflected small band. Alternatively use the empty-window argument below.

For the empty-window argument take a nonnegative Schwartz test k with compactly supported Fourier transform and positive integral. By Stage102 (3) and the ordinary short-frequency mean value for the explicit formula around 0, the smoothed count Σ_γ k(d_γ/K) has mean K∫k/(2π)+o(1) and variance O_k(1)+o(1) for each fixed sufficiently large K: the prime polynomial weights are O(K) supported at |u|≪1/K, with ∫₀^{O(1/K)} K²u du=O(1). This also follows directly from Stage102 (5) and the reflected zero packet, but the count uses only the usual density term. Separation bounds the contribution outside |d_γ|≤C_k K by less than half the mean when C_k is chosen sufficiently large. Thus the limiting probability of such an empty window is O(1/K²). For each fixed radius with a zero present all those zeros have exp(2id_γ)=Φ_T(t)+o(1) by the local half-gap condition. Therefore almost surely the limiting configuration is a **subset** of θ+πℤ, with Φ=exp(2iθ); the phase translates as Φ(h)=Φ exp(−2ih). In particular one may use the empty-window argument alone to obtain joint stationarity. No assertion of bounded maximal gap is needed.

By (2) the limiting function E_a(h) is the Blaschke product with factors (h−d_γ+ia)/(h−d_γ−ia) over the limiting set, up to one unimodular constant. Normalize each factor by its value at 0; convergence on compact subsets off the poles follows from Σ(1+|d_γ|)^(−2)<∞. It is bounded by 1 in the lower half-plane. The full lattice with the corresponding constant has product
    B_a(h)=(r_a−Φ(h))/(1−r_a Φ(h)),
as follows from its zeros and logarithmic derivative, or the sine product. Hence
    F_a=B_a/E_a
is an inner product over just the missing sites, again times a unimodular constant. Both functions here are boundary values of bounded analytic functions in the lower half-plane, so have spectrum in [0,∞). For clarity, this follows by integrating against an inverse test supported at negative frequencies and shifting down, where the test decays exponentially. All statements about frequency projections below are in the stationary L² space, equivalently by convolution with Schwartz tests followed by L² approximation. Multiplication by Φ translates the spectrum by +2, and is unitary; conjugation reverses frequencies.

## 2. Genuine short coefficients on the two sides

For any smooth compact frequency multiplier f supported below 1, let f[D]G(h)=∫K(v)G(h+v)dv where ∫K(v)exp(−iuv)dv=f(u). At h=0 the two short projections in the limit are the joint limits of
    P^±_{a,f}(t)=c_a Σ_n f(u_n) n^(−1/2−it) n^(±a/L)
                                          ∏_{p|n}(1−p^(∓2a/L)),    (3)
with + for E, − for F. This notation includes n=1 with empty product. The signs at primes are opposite.

Here is a justification including the inverse ratio. For E insert the real-line Stirling formula and apply the smooth test to the ζ quotient. For F work instead at h−iv with any fixed v>a. On this line 1/E_a is bounded uniformly in the limiting configuration: its product modulus is bounded by exp(C_{v,a} Σ(1+|h−d_γ|)^(−2)), uniformly by spacing. It is bounded throughout Im h≤−v, by comparing each denominator at depth w≥v with a Poisson kernel of width w and using spacing. Thus on this line the low projection of B_a/E_a is exactly that of r_a/E_a: all other terms in the geometric series for B_a start at 2, whereas the reciprocal now has nonnegative frequencies. The Fourier test on this line is f(u) exp(vu) to restore boundary values. The prelimit 1/E_a(t+(h−iv)/L) satisfies the same compact uniform bound for bounded h by the modulus product over zeros (or integrate (2) off the real axis at depth v, using the elementary modulus formula). Explicitly each real zero contributes the modulus ratio
    ((h−d_γ)²+(v+a)²)^(1/2) / ((h−d_γ)²+(v−a)²)^(1/2).
The finitely many exceptional conjugate factors give 1+o(1); the paired even product of Ξ has no linear factor. These bounds and product convergence extend to |h|≤T^.1 for the uniform bound, and on fixed compact sets for convergence to the same reciprocal, by meromorphic product continuation from the real axis. One may remove the finitely many low exceptional zeros and normalize the factors at zero in the scaled coordinate: their ratio after this normalization tends to one. Consequently the line tests pass to the local limit by first truncating |h| at a fixed large constant and then increasing the constant. Stirling on this line gives r_a/E_a equal up to o(1) to c_a times the inverse ζ ratio translated down by v. No boundary inverse Dirichlet series at real h is used.

For each ζ quotient perform the convolution integral first at |h|≤T^.1 and shift the path down so that the central real part is 1+(1+a)/L. The denominator is throughout to the right of 1/2 by at least a fixed positive multiple of 1/L, and no exceptional height is encountered. The quotient is polynomially bounded on the side segments by the explicit-formula argument of Ratio (S), with the lower offset 1 replaced by any fixed positive number, and the functional equation on the left of the line. The test kernel on this strip decays faster than any power in Re h at a cost at most a fixed power of T by compact support. Thus the two sides and the absolutely convergent bottom tails are negligible. Termwise inversion now gives precisely (3): the extra exp(vu) cancels the down-shift for the inverse. These arguments yield convergence jointly with the limiting fields after testing, and bounded tested values up to o(1) uniformly on the height interval. This step uses no independence of the two products.

## 3. Computing the known spectrum and removing endpoints

On frequencies below 1 the ordinary Dirichlet mean value applies to (3) since the support has a fixed gap to 1. The diagonal coefficient measures after removal of c_a c_b have Laplace transform for real s>a+b
    ∏_p [1+4 sinh(a u_p)sinh(b u_p) e^(−s u_p)
                                   /(p(1−p^(−1−(s∓(a+b))/L)))].
Indeed a prime power of exponent k contributes the two first-order prime factors times exp(±(a+b)(k−1)u_p). Higher powers and the quadratic logarithm errors disappear by dominated convergence, and prime harmonic convergence gives the limit
    exp ∫₀^∞ 4 sinh(au)sinh(bu)e^(−su) du/u
       = (s²−(a−b)²)/(s²−(a+b)²).
For the tails use the prime harmonic bound on fixed log bands, and near zero the O(u²) numerator. The coefficient products for either same-sign choice are nonnegative measures, so the Laplace limit determines local weak convergence (tilt by any fixed s>a+b). It yields the mass C at 0 and density H_ab on (0,1) for both E and F. Their invariant projections are the constant c_a, not random: the mean is c_a by the n=1 coefficient and its squared modulus exhausts the zero mass.

The boundary identity
    E_a − r_a Φ E_a = r_a conjugate(F_a) − Φ conjugate(F_a)           (4)
now fixes the open frequencies 1<u<2 as −Φ times the conjugated F_a projection on 0<u<1 (with reflected test). At 2 the projected value is −c_a(1−r_a) Φ. Above 2 the right side has no spectrum, so each next block is the preceding one multiplied by r_a Φ; this also propagates the even atoms. For a=b the short open mass equals (1−r_a)²/2. Hence the entire accounted-for mass is
    c_a² + [ c_a²(1−r_a)² + (1−r_a)² ]/(1−r_a²) = 1.
No odd endpoint or other residual spectral component is possible. This is a squared-norm subtraction in the same realization, not a difference of two independently bounded norms. Polarization or (4) gives (1) for a,b on that same realization. Uniqueness of (1) removes all subsequence choices for the cross measures.

## 4. A corrected square and the shifted cross check

For smooth f supported in (1,2) put f*(u)=conjugate(f(2−u)). In the original finite-height notation the conclusion includes
    lim E_t | f[D]E_a(t) + Φ_T(t) conjugate(P^−_{a,f*}(t)) |² = 0.    (5)
Here translations in f[D] are by h/L in t. This follows by joint convergence above; both tested factors are uniformly bounded up to o(1) at proportional heights. The |·|² is taken before any separation of the common phase. One may linearly combine (5) for different a, with complex coefficients. The primitive reciprocal coefficients in (3), rather than a second direct quotient, are essential. An independent positive lower bound in (5) would contradict strong AH.

For a>b>0 the completed functions also satisfy the exact algebraic identity
    E_a(t+ib/L) conjugate(E_b(t−ia/L))=E_{a−b}(t).
Averaging gives ∫ exp(−(a−b)u) dμ_ab(u)=exp(−(a−b)), where μ_ab is (1): to see the spectral shift one may continue the two translates inside their zero-free strips. More simply this scalar check follows by integrating (1) directly, using the geometric factor 1/(1−exp(−4a)). It is consistent, not a contradiction. The model (5) is not yet an independent estimate of the unsigned or signed remainder of the original four-prime test.
