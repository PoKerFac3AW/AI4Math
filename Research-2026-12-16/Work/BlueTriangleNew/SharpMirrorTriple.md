# Three Mellin lines for deep reflected overlaps

Paper estimate under ordinary RH. Use exactly the GLOBAL variant
in SharpMirrorSmoothGlobal section 1: independent cutoff averages
on the two sides, the same integer chi, W as there and a Gevrey-2
partition in g. Choose the auxiliary narrow cutoff theta also
Gevrey-2, one on |t|<=2^20 and supported on |t|<=2^21. This is
allowed by the uniform tail estimate; no order-dependent change
of the physical resolution is made. As before X=N, q=gu<q'=gv,
g~G, u~U, v~V, a~Y, P=GUV/X, T=XY/(GU), and L=ceil(log(2X)).
The g partition has support [G/2,2G], the others may be sharp
doubled intervals. For fixed delta>0 the large-large boxes with
         P>8,      (GU)^2>= X^(1+delta) V Y^3                     (1)
together cost O_delta(X^(1-eta)) for some eta>0. NO constraints
on G/U, U^3/X, GU^3/X or numerator cell are imposed. For example
G,U,V,Y exponents .37,.42,.51,.01 satisfy (1) for delta=.02,
and g<u, U^3>X, V<U^2 and a<P. These estimates are not a solution
of the whole mirror. No PCC or Dirichlet GRH is used.

## 1. Work with BOTH numerators

Keep both narrow kernels and fix the two numerators a,a' at
the outset. Use t=X(alpha-a/(gu)), |t|<<L^3, and put
    H=Xa/(gu),     H'=Xa'/(gv),     r=t+H-H'.
The two kernels are K(t/X) theta(t/L^3) and
K(r/X) theta(r/L^3). On the support H,H'>>L^8, |H-H'|<<L^3
and both H,H' are comparable to T. Hence a' is of order Y V/U.
The condition a<gu and its counterpart for a' are automatic
on the support because (t+H)/X<1/L^2. There is no wrap.
The lower constraints q,q'>Q follow from (1), q'>q, and the
hard D>X test follows from P>8. The upper limits are intrinsic
to B of SharpMirrorSmoothGlobal. The remaining sharp u,v and
u<v conditions do not involve g. They can be taken out as
O(log^C X) absolute mass of imaginary powers of u,v multiplying
fixed smooth doubled cutoffs: smooth the steps in log u, log v,
log(v/u) across gaps between adjacent possible rational values
(at least a negative power of X), and use integration by parts
once and twice as in MirrorDirectFirst. They can equivalently
be left in place until the g shift below.

Expand the two B weights with outer indices m1,m2 and harmonic
cost O(L^2). At fixed t,a,a',m1,m2 the amplitude apart from
arithmetic, dx integration (here d alpha=dt/X), and the two
outer harmonic weights has size at most
                X L^O(1)/(G V Y).
In fact K=O(X), W=O(GU/Y) and the two denominator factors
are 1/(gu gv). The arithmetic is exactly
   mu(g)^2 mu(u) mu(v) 1_{g,u,v pairwise coprime}
     1_{(g,a a' m1 m2)=(u,a m1)=(v,a' m2)=1}.                     (2)
In particular neither numerator primitivity has been opened.
Retain the first phase e(H); e(t) is constant in the inner sum.

## 2. Shift g before treating the other two variables

Use normalized Mellin variables for g/G,u/U,v/V. Initially use
only the g transform with u,v fixed. If u,v pass their own tests,
the Dirichlet series in g is zeta(s)/zeta(2s) times
     prod_{p|u v a a' m1 m2} (1+p^(-s))^(-1).
Move to sigma=1/2+epsilon. The only crossed residue is at s=1
with bounded arithmetic factor. The normalized real integral for
that residue is O_A(X^(-A)) for every fixed A, even pointwise
in the other parameters.

Indeed write x=g/G on the fixed compact partition support.
The oscillation e((a/Y)(U/u) T/x) has derivative comparable
to T, while on the support
    |(Xa/(G u)-Xa'/(G v))| << L^3.
If this bound fails the inner integral is zero. Otherwise every
positive order derivative in x of r is bounded by C^j j! L^3.
The scaled kernel K(r/X)/X has r derivatives bounded by C^j,
directly from its finite polynomial of degree <=2X. The sharp
tapers theta, both averaged logarithms, W and the g partition
have the bounds of SharpMirrorSmoothGlobal section 3. In
particular the amplitude apart from e(H), on its whole support,
has j-th x derivative at most
     X^O(1) (C L^3)^j,   0<=j<=L/4,
using the same composition bound as there (for theta compose
with r/L^3). Repeated integration by parts as in that section
gives X^O(1)(C L^4/T)^floor(L/4), negligible since T>>L^8.
There is no artificial g endpoint at a dyadic edge, at gu=Q,
or at the logarithm cutoffs. This is the reason for the global
averaging. The residue can now be discarded by trivial summation.

For the remaining integral use Mellin inversion on u,v initially
to the right of 1, then shift both lines to sigma. The full
Dirichlet series of (2) away from excluded primes has factors
       1+p^(-s)-p^(-z)-p^(-w)
for g,u,v respectively. Factor out
        zeta(s)/(zeta(z) zeta(w)).
The quotient converges absolutely for all three real parts
>=sigma, since its local factors are 1+O(p^(-1-2epsilon)).
At excluded primes only the corresponding individual terms are
removed in the numerator; no polynomial local factor needs to be
inverted. The resulting bound for these finitely many modifications
is exp(O(sum_{p|aa'm1m2} p^(-sigma)))=X^o(1).
The Euler product on the shifted g line agrees with the previous
one-variable continuation for Re z,Re w>1 by continuation from
Re s>1. There is no additional pole during the other shifts:
the reciprocal zeta factors are analytic there by RH, including
their zeros at 1. The usual Littlewood bounds on the fixed
sigma lines for zeta and its reciprocal give arbitrarily small
powers of the heights (ordinary RH). All Mellin integrals admit
these shifts by rapid decay for each fixed X. Sharp u,v cuts
can first be smoothed within the discrete gaps as above.

## 3. The narrow width costs NO power

We give the Mellin L1 bookkeeping explicitly. Divide the weight
by X/(G V Y). After extracting the elementary imaginary powers
for the sharp cuts (which use no g), make the invertible affine
change in the three log coordinates to
    x=log(gu/(GU)),  y=T log(a'u/(a v)),  z=log(g/G).
The x,z supports are bounded, and |y|<<L^3 on the support.
Note H=(a/Y) T exp(-x), H'=H exp(y/T). For every fixed order
all derivatives of H-H' in x,y,z are O_j(L^3). Consequently the
remaining normalized symbol, including the factors from the real
Mellin lines, has fixed order derivatives O_j(L^Cj) in these
coordinates, except for e(H), whose j-th x derivative costs T^j.
The shift by the different constants in the logarithms contributes
only unimodular phases. The Fourier L1 norm is invariant under
this affine change by its reciprocal Jacobians.

By Plancherel the Fourier transform in x,y,z has L2 norm
O(L^C) even after multiplying by
   (1+|xi_x|/T)^2 (1+|xi_y|)^2 (1+|xi_z|)^2.
Cauchy with the reciprocal weight gives Fourier L1 at most
O(L^C sqrt(T)). Higher fixed derivatives give the same estimate
with any fixed further powers of these normalized frequencies.
Thus original Mellin heights past a sufficiently large polynomial
of X can be neglected, including the imaginary translations from
the step profiles whose smoothing has fixed polynomial scale.
Equivalently one may absorb arbitrarily small powers of original
heights by X^epsilon and a fixed increase in derivative order.
This justifies the subpower RH losses in the preceding section.
The cost is sqrt(T) only once, not T for the width and not
sqrt(T) separately for each kernel.

## 4. Sum

The normalized g,u,v sum is thus at most
       X^o(1) sqrt(G U V T).
Here X^o(1) means any arbitrarily small power, choosing epsilon
first in relation to the desired margin. Multiply by X/(G V Y)
and count O(Y) first and O(Y V/U) second numerators. The total
in units of X, including all log costs, is
    X^o(1) Y sqrt(V T/(G U))
       = X^o(1) sqrt(X V Y^3/(G U)^2).
This saves a power by (1). The result concerns the genuine
signed physical mirror only; no positive square is inferred.


## 5. Simultaneous numerator means: replace (1) by G>T

A stronger result in the same global variant is
                 P>8,          G>=T X^delta.                      (3)
Here T=XY/(GU), not the displacement t. In fact
    (GU)^2/X=G U Y/T >= X^delta ,
so the hard lower q edge is still absent. Also
    Y1=Y,   Y2=Y V/U,      Y1,Y2 << T
because q,q'<=3X. We keep both numerator sums rather than
taking their absolute values individually. The result is a
bound by X^(1+o(1)) sqrt(T/G), in addition to the negligible
residue. If desired (1) follows since Y1 Y2 is bounded below.

First carry out the g shift with the original weights as in
section 2. In particular discard its residue before stripping off
any logarithms. On the three sigma lines, separate the u,v dyadic
cuts, u<v and the two B factors by Fourier powers in normalized
log g,u,v as before. The B factors depend only on g,u,v and
m1,m2 and are smooth. Restoring two fixed compact smooth envelopes
in u/U,v/V when first doing so is legitimate; more precisely
choose these extracted factors as compactly supported profiles in
log u/U, log v/V and the other linear forms with the extra cutoffs
equal to 1 everywhere needed. Keep the compact g partition. The
normalized amplitude 1/(gu gv) apart from its constant part may
be included in these profiles, since log g/G stays bounded.

Write A1=a/Y1,A2=a'/Y2. Make the change
     x=log(gu/(GU A1)),    y=T log(A2 (u/U)/(A1 (v/V))),
     z0=log(g/G).
Then u/U=A1 exp(x-z0), v/V=A2 exp(x-y/T-z0), and
     H=T exp(-x),     H'=T exp(-x+y/T).
Both A_i vary in fixed compact subintervals of (0,infinity).
Insert a fixed smooth compact x cutoff equal to 1 on the original
support for ALL such numerators, before expanding the u,v profiles.
If necessary also insert a smooth cutoff to |y|<=C L^3, equal to
one on the original support. These are allowed after the g shift
as identities on the original integrand. They supply a common
compact support when the individual u,v profiles are removed.
Formally, Mellin transforms of the original compact weights are
convolutions with Fourier transforms of those profiles on the
shifted lines, so no new contour shift is needed.

Let tau_g,tau_u,tau_v be the three imaginary parts, and absorb
one fixed Fourier translation from the stripped factors into
tilded frequencies tau'_i. The remaining transform is, up to
constant normalizations,
    A1^(sigma+i tau'_u) A2^(sigma+i tau'_v)
      T^(-1) Fhat(tau'_u+tau'_v, -tau'_v/T,
                                tau'_g-tau'_u-tau'_v),             (4)
where F is now independent of the numerators. This follows by
substitution above with log-volume Jacobian 1/T. The real part
of the shifted Mellin powers is incorporated in F except for
the displayed factors. F has exactly the derivative estimates
of section 3. Thus the transform after dropping both powers A_i
has weighted L2 norm in the THREE ORIGINAL imaginary variables
     << T^(-1/2) L^C ,
with any fixed polynomial weights in
        tau'_u/T,  tau'_v/T,  tau'_g-tau'_u-tau'_v.
This time we pair it with a mean square of the numerator sums.

We explain the dependence of (2) on the numerators. Outside
finitely many primes p<=100 the local polynomial at a prime
not yet excluded by a,a' has modulus bounded below by
1-3/sqrt(p), uniformly also when m1,m2 impose exclusions.
Normalize by this base factor. The new factor is exactly
  1+c10 1_{p|a}+c01 1_{p|a'}+c11 1_{p|a}1_{p|a'},
where all three coefficients are O(p^(-sigma)) by the four
possible local choices in (2). The exceptional small primes
are expanded directly, without division by any local polynomial;
their bounded cost includes the corresponding factored zetas.
Hence after the common X^o(1) RH bound at polynomial heights,
one may sum over squarefree d1|a, d2|a' with coefficient bound
         C^omega([d1,d2]) [d1,d2]^(-sigma),                       (5)
where brackets denote lcm. The coefficients may depend on all
three imaginary parts, but not on a,a' after imposing the
displayed divisibilities. Small primes can be included in (5)
by increasing the absolute constant outside it.

For a fixed d_i the corresponding numerator polynomial is
    S_i(t)=sum_{a_i in its interval, d_i|a_i}
                      (a_i/Y_i)^(sigma+i t).
The elementary integral sieve of SharpMirrorTwoPhases (or
expansion and the harmonic series) gives on any interval of
length M>=T
    int |S_i(t)|^2 dt << X^o(1) M Y_i/d_i ,
since the log frequencies are spaced >>d_i/Y_i and Y_i<<T.
Consequently the product S_1(tau'_u) S_2(tau'_v), with reciprocal
polynomial weights in the three indicated frequencies, has L2
norm at most
      X^o(1) T sqrt(Y1 Y2/(d1 d2)).
Indeed integrate in the third variable tau'_g-tau'_u-tau'_v
first, then use the two independent means on enlarged boxes
with rapidly decaying weights. The arithmetic coefficients are
bounded BEFORE this integration, using (5). The absolute sum
of (5) divided by sqrt(d1 d2) is bounded independently of X
for every fixed epsilon>0: its Euler factors are
  1+O(p^(-sigma-1/2)+p^(-sigma-1)).
This step would not follow by simply replacing the original
arithmetic at each numerator by its pointwise absolute bound.

Cauchy on (4) therefore costs in all
       X^o(1) sqrt(T Y1 Y2)
instead of sqrt(T) Y1 Y2. The same polynomial-height truncation
or weighted version as in section 3 applies. Restoring the other
factors as in section 4 gives
   sqrt(G U V T Y1 Y2)/(G V Y) = sqrt(T/G)
in units of X up to subpowers, as claimed. For instance exponents
G=.35,U=.42,V=.64,Y=.08 give T of exponent .31, so (3) applies
but (1) fails. This is a bound on complete numerator bins, not
on an arbitrary correlated subset of numerator pairs.

