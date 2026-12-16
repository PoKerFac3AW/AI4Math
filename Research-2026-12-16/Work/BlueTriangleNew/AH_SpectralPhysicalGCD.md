# Long physical gcd on the gated second axis

Use GateConductor §1 with actual prime p, C_hi or C_mid and fixed ε. Assume ordinary RH only; no simplicity, half-grid or Dirichlet GRH is needed. In the full physical positive-m comb insert any fixed smooth bounded W(log_T gcd(h,m)), vanishing on (−∞,δ] for fixed δ>0. Then the normalized sum is O_{A,δ,ε,W}(L^−A) for every fixed A. This estimate is for the whole physical gcd slice; it cannot be superposed without checking intersections with a selected character sector.

## 1. The correct gcd

Write h=Dt, m=Nt with (D,N)=1. The scale constraints of GateConductor give u_p>.69 and N/D≤2T^(−ε/2); in particular p∤h. With the original unrestricted Λ(d) (do not discard the nonunits here), the normalized sum before taking the real part is precisely

 (1/(TL³)) ∑_{D,N,p,d;(D,N)=1} B_D log p G_ε(u_p) Λ(d) log d C(u_d)
                   · e(Nd/(Dp)) w(Nd/(TDp))/(Dp),
 B_D=μ(D) ∑_{(t,D)=1} μ(t) f(u_D+u_t)W(u_t)/t.                       (1)

We may restrict N<D≤T^.30, insert a smooth lower p cutoff equal to one above .695 and vanishing below .69, and smoothly terminate C before 2.4 keeping it unchanged up to 2.35. These modifications are made on the support of w before stationary inversion.

Uniformly in D, B_D≪_A L^−A. Indeed removing D primes convolves μ(n)/n with the positive weights 1/r on integers supported only at primes dividing D. Their total mass D/φ(D) is polylogarithmic. The tail r>T^(δ/2) costs ≪exp(−δ√L/2) times ∏_{l|D prime}(1−l^(−1+1/√L))^−1, which is polylogarithmic by splitting at L²: below that point Mertens applies with l^(1/√L)≤2, above it only O(L) factors occur, each 1+O(L^−1.9). Even the trivial O(L) harmonic sum on the other label suffices in this tail. For smaller r the remaining μ(n)/n test vanishes for n≤T^(δ/2) and has bounded variation uniformly. The classical prime number theorem remainder for μ via partial summation gives the result.

## 2. Stationary inversion with one correction

Let X=Nd/(Dp), and use the phase of modulus one
 J(v)=exp(i[2πTv(1−log(Tv))+π/4]).
There is a fixed smooth compactly supported w₁ on (1,2) such that

 ∫ (w(v)+T^−1 w₁(v)) J(v) X^(2πiTv) dv
      = (√X/T) e(X) w(X/T) + O(T^−5/2)                               (2)

uniformly for 1/2≤X/T≤4, with arbitrary power decay outside this range. Indeed the phase divided by 2πT is v(1+log((X/T)/v)), with a unique critical point r=X/T, second derivative −1/r, and critical value r. Standard one-dimensional stationary phase through order one yields e(X)√(r/T)[w(r)+T^−1 P w(r)] where P is a fixed differential operator of order at most two smooth on r>0; the π/4 cancels the signature. For explicit construction use y=sgn(v−r)√(2[r−v(1+log(r/v))]), giving
 Pw(r)=−i/(4π√r) · ∂²_y [w(v(y))∂_y v(y)] at y=0.
Take w₁=−Pw and apply the same expansion to it. Off the critical region integrate by parts; for X/T outside [1/2,4] the first derivative is uniformly bounded away from zero on support. A single uncorrected stationary main term would not justify summing absolute errors here.

Pair (2) with the coefficients of the three polynomials
 U(v)=∑_{D,N;(D,N)=1,N<D≤T^.30} B_D (D/N)^(−2πiTv)/√(DN),
 P(v)=∑_p (log p/L) G_ε(u_p) p^(−1/2−2πiTv),
 V(v)=∑_d Λ(d) u_d C(u_d) d^(−1/2−2πiTv)/L,
using the smooth cutoffs just specified. The resulting integral of J U P conjugate(V) with corrected weight equals (1) up to O(T^−.7 L^C). Indeed √X/(T√(DNpd))=1/(TDp); for comparable X/T the error is O(T^−2) times this normalization without w. The d count is O(TDp/N), leaving O(T^−2 L^C ∑_{D,p,N}1/N)=O(T^−.7 L^C). Noncomparable terms have only polynomial counts. Thus the correction does not require a bound on an uncontrolled physical absolute sum.

## 3. Independent norm bound

Distinct reduced D/N have log gaps ≫T^−.60; by smooth integration by parts their normalized height mean square with a fixed smooth majorant is diagonal up to arbitrary powers, hence ≪_A L^−A by §1. The polynomial P has bounded mean square by length <T and the usual prime harmonic sum. On ordinary RH the explicit formula for V on a fixed positive compact log band gives V≪L: each unit length in height contains O(L) zeros counted with multiplicity and the inverse test is Schwartz on scaled distance L(γ−2πTv); gamma and polar terms are harmless. Cauchy yields the asserted estimate. In particular the same conclusion holds for the difference between the full comb and the part with a smooth physical gcd cutoff supported on u_t≤2δ and equal to one through δ.

## 4. Why this is not a claim about a single lift

In HighLift notation write a=(c,n), c=a c₀, n=a n₀ and u=at_lift. On nonzero character terms (n,q)=1, whence u=gcd(h,m), since (n₀,c₀)=1 and q=ps. In the complete lift at fixed u,q,c₀,n₀, factors a|u combine by
 ∑_{a|u} μ(u/a)/a = μ(u)φ(u)/u
for squarefree u, from the denominator cφ(c)φ(t_lift) and the μ(t_lift) numerator. The unit restrictions are unchanged since h=s c₀ u and the two a character phases cancel. With an extra condition involving c, or a gate on t_lift rather than u, this recombination need not hold. The analytic estimate above does not prove the same bound on an arbitrary conductor subfamily.
