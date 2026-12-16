
# A conductor sieve that keeps the second numerator's dual variable

Paper theorem for the ACTUAL continuous integral in BlueMirrorAssembly.
Let q=gu<q'=gv, (u,v)=1, and restrict to lcm=guv>X. Use doubled
boxes g~G,u~U,v~V and let L=ceil(log(2X)). For fixed rho>0 and
any H0>0, there exists B0(rho,H0) such that the full contribution
of boxes with
        GU<=X^(1-rho),          GU^3<=X/L^B0                      (1)
is O_{rho,H0}(X/L^H0). This covers the mixed first cell including
numerators 1<=a<u far BELOW GUV/X, without any lower bound on g.
It also works for the large-large integral on (1). The first
numerator is arbitrary: first-side cutoffs on q,g,u,a,alpha
are allowed. For each fixed first side the second denominator
can be restricted to an arbitrary interval, in particular by
lcm>X, q'>Q, q'>q. A fixed number of such intervals is harmless.
For mixed boxes GU<=sqrt(XL), one can take rho=.4.

The key is to retain the positive integer from the second Ramanujan
opening as a factor in the multiplicative large sieve. Estimating
it separately by its length would impose a substantially worse
cube condition. We do not require GRH or a conjectural estimate
for any individual large conductor.

## 1. Normalization and exact masks

Put P=GUV/X, J0=X/(GV)=U/P, so P>1/8 on nonempty boxes.
The case u=1 is excluded temporarily. On squarefree input g,u,v
are pairwise coprime where appropriate, in particular (g,uv)=1.
Set t=X(alpha-a/(gu)), |t|<<L^3. In the overlapping narrow
kernels 0<|av-a'u|<<P L^3; the inequality on the left follows
even for nonprimitive a' while (u,v)=1, (a,u)=1 and u>1.
Expand only the second primitive test as in MirrorBeyondProduct,
with s|g,f|v,sf|a'. The restriction f<<P L^3 may thus be made
BEFORE removing any cutoff. Write g=sc,v=fw. Restore the uncut
sum over a'=sf m, 0<=m<cw: tails cost a negative power of X by
BlueMirrorAssembly section 2, also at zero since alpha>L^8/X.
The same tail proof permits arbitrarily many fixed inverse powers
for sufficiently large X (the product of L short-box transforms
is smaller than any fixed power). The finite residue sum is
  c w sum_{ell>=1} chi(c w ell) exp(-c w ell/X)
                 e(-t c w ell/X) e(-a w ell/(su)).
Here chi is the taper, not a character.

Open the two b amplitudes as in MirrorBeyondProduct. The indices
m1,m2<=3X carry reciprocal weights with total cost O(L^2);
the gcd tests left on w are exactly (w,g f m2 u)=1. Its
arithmetic coefficient is mu(w) times this restriction. At fixed
g,s,f,m1,m2 and a~Y, first-side factors have absolute product
O(L^C/(Y s f)) including the Jacobian d alpha=dt/X, first kernel,
W(alpha), the two rational denominator factors and c w. Indeed
alpha is comparable to a/(gu) by (1), and the second factor
c w/(gv)=1/(sf). All first-side oscillations can be retained
or bounded absolutely. In particular no lower bound on Y is used.

Write
 h=(u,ell), u=h z, ell=h b y, b=(s,ell/h), s=b s0.
Then (y,s0 z)=1 and (a,s0 z)=1. The phase is
                         e(-a w y/(s0 z)).                        (2)
Here (b,z)=1, (z,h)=1 and (z,s)=1 by the original conditions.
Use scales
   Z=U/h,    W0=V/f,     T=s0 f J0/h,     w~W0.
By taper support y has size between constant multiples of T/L^2
and T. Split it into O(L) doubled intervals of length parameter
T1 in this range, so T1>=1/2 on nonempty ranges. In particular
 W0 >> X/(GU L^3) >> X^rho/L^3,
 W0 T1 >> s0 X/(G h L^2).                                        (3)
All constants here and below can absorb fixed rescalings.

The residual w,y weights have joint partial summation cost L^O(1)
on these rectangles. Indeed the taper and the two exponentials
other than (2) that depend on c w ell are functions of log w+log y
with derivative of polynomially bounded variation in L, by the
taper bounds and the two long boxes in MirrorBeyondTaper.
More explicitly the linearly interpolated taper has derivative
O(L^2/X) of variation O(L^4/X); composing with exp on the actual
product range costs only powers of L. The positive-part logarithm
for the second denominator is w-only and of bounded variation.
The partial summation proof in MirrorBeyondProduct section 3
therefore applies. Sharp v restrictions are w intervals, allowed
even to vary with z. We can take interval maxima in w,y with
the character sums below. Summing over a by its length costs Y,
canceling the first weight. For fixed g the desired natural scale
is V J0=X/G. Since
            W0 T/(s f V J0)=1/(h f b),                           (4)
after dividing by X/G it suffices to bound
  1/(h f b) sum_{z~Z} |sum_{w,y} mu(w) e(-a w y/(s0 z))
                    1_{(w,g f m2 h z)=1} 1_{(y,s0 z)=1}|
                         /(W0 T1),                                (5)
uniformly including the interval maxima and harmless polynomial
log factors. Restrictions on z carried along are harmless in
all positive bounds. We keep (w,z)=1; it is NOT removed by a
new divisor expansion.

## 2. The conductor accounting

Use the finite Gauss expansion of (2) on units mod s0 z. Write
 z=d z1, and let the primitive conductor be r=delta z1,
 delta|s0. This is unique by squarefreeness. On a dyadic range
d~D set R=delta Z/D, so r~R up to constants. Each character
contributes a Gauss factor bounded by
                 sqrt(r)/phi(s0 z) << L sqrt(R)/(s0 Z).
The numerator a only gives a unit multiplier. After extension
by the primitive character the remaining w restriction is
(w,g f m2 h d)=1, and the remaining y restriction is (y,s0 d)=1.
Both are independent of z1 at fixed d. One may use either
orientation of the character, the same for w and y.
The conductor-one case is included.

Take large fixed A0>0, determining the desired log saving.
For R<=L^(2A0) use the uniform Mobius bound in w
        <<_{A0,C} W0 L^(-C)                                       (6)
for arbitrary C, also after the indicated extra restriction.
For example apply Davenport's bound for additive twists of mu
(the one-step case of Green--Tao, https://arxiv.org/abs/0807.1736)
to the finite Fourier expansion of the periodic character,
losing only a polynomial in L. For coprimality to M=g f m2 h d,
use mu(n)1_{(n,M)=1}=sum_{j|n, p|j => p|M} mu(n/j).
Multiplicities here are unrestricted. The reciprocal mass of
these j is <=M/phi(M)<<L, and the tail j>sqrt(W0) has mass
<<W0^(-1/8) prod_{p|M}(1-p^(-3/4))^(-1)=X^(-rho/8+o(1)).
This is uniform for M<=X^O(1) by splitting at log X.
The remaining endpoints are on scale W0/j>>X^(rho/3).
There are O(R) primitive characters per z in this conductor
bin for fixed delta,D. The Gauss factor times Z and this count
loses only O(L R^(3/2)), so (6) suffices.

For R>L^(2A0) we use the ordinary primitive multiplicative
large sieve at moduli delta z1 with z1~Z/D:
 sum_{z1} sum_{psi primitive mod delta z1}
   |sum_{n~B} a_n psi(n)|^2 << (delta (Z/D)^2+B) sum |a_n|^2.       (7)
Indeed expand each primitive character by its Gauss sum and
apply character orthogonality at each modulus, as in the prime
sieve. The additive reduced fractions have spacing at least
a constant times 1/(delta (Z/D)^2) because delta is common.
This proof is valid for composite moduli as well.

## 3. Product decomposition without losing T1

On w~W0 expand mu by a finite Heath-Brown identity, with
M0=mu restricted to n<=X^(rho/8) (shrink rho below 1/2 if
necessary). Namely use the convolution sum
 sum_{j=1}^m (-1)^(j-1) binom(m,j) M0^(*j) * 1^(*(j-1))
for fixed m>16/rho. This follows by multiplying
epsilon-(epsilon-M0*1)^(*m) by mu. Dyadically split its factors
and keep y as one additional factor of length T1. The product
of all lengths is comparable up to fixed constants to W0 T1.
All fixed coprimality conditions distribute over their factors.

For the ordinary bilinear ranges, sharp interval restrictions
on w or y can be separated with total absolute cost L^O(1),
uniformly over both endpoints, before applying (7). For clarity
use the Fourier series of the characteristic interval of log w
on a circle of length O(L) covering the possible positive w.
Place its endpoints halfway between successive integers before
taking logs. Truncate at X^C modes: by the Dirichlet test the
error is O(L X^(-C+C1)) since all possible integers have size
<=X^C1 for a fixed C1 depending on m. Its coefficientwise
majorant is O(1/(1+|j|)) uniformly in the endpoints. The same
argument works for y. Increase C to make total errors negligible.
Thus interval maxima do not force character-dependent coefficients
inside (7). On a long free factor instead one may retain the
interval and apply partial character sums directly.

Set Bmin=Z L^(2A0). If no single factor is longer than a small
constant times W0 T1/Bmin, one can group into two products of
length B,C>=c Bmin. Indeed if a factor already reaches Bmin,
use it alone. Otherwise accumulate to cross Bmin, ending below
Bmin^2; the remainder is long enough because
 W0 T1 / Z^3 >> s0 h^2 X/(G U^3 L^2) >> L^(B0-2).
Nonempty z ranges have Z>=1/2, and B0 can be chosen >8A0+10.
The squared coefficient norms of the products are <<B L^C1
and <<C L^C1 by the fixed divisor-square estimates; here and
below fixed log exponents such as C1 do NOT depend on A0,B0.

For each fixed d and delta, (7) on both products and Cauchy
estimate the character sum of the product of absolute values.
Include the Gauss weight, sum over O(D) choices of d, and divide
by W0 T1. Apart from log powers and the prefactor 1/(h f b)
of (5), the bound is
  delta/(s0 sqrt(R)) (1+R/sqrt(delta B))(1+R/sqrt(delta C)).       (8)
The constant term is O(L^(-A0)); each linear term is bounded by
O(sqrt(Z/(D B))) or the corresponding expression with C. The
last term satisfies
 R^(3/2)/(s0 sqrt(B C)) << sqrt(s0 Z^3/(W0 T1))
                            << L^(1-B0/2).
In particular the extra length of y, not just the size of the
Mobius polynomial, is essential in this inequality.

## 4. One long factor

If the alternate case holds, the long factor has length
 B >> W0 T1/(Z L^(2A0)) >> s0 X/(GU L^(2A0+2)).
It cannot be y since W0>>Z L^(2A0) by (1),(3), nor can it
be a truncated Mobius slot since GU<=X^(1-rho). It is free.
All r here are >1. Polya--Vinogradov on the interval in that
factor (possibly after freezing all other factors), with the
extra coprimality removed by divisors, costs
 O(tau(g f m2 h d) sqrt(R) L).
Counting at most O(R^2/delta) characters for each d and summing
the Gauss weights as before gives instead of (8)
 << L^C1 [D^(-1) sum_{d~D} tau(g f m2 h d)] R^2/(s0 B).
Since R^2<=C s0^2 Z^2, this saves L^(B0-2A0-2) before divisor
and log factors.

## 5. Summation and endpoints

The divisor averages just used cost fixed log powers, not X^o(1).
Use submultiplicativity, D^(-1) sum_{d~D} tau(d)<<L,
sum tau(h)/h, sum tau(f)/f, sum tau(m2)/m2 << L^2 each,
and the fixed number of divisor choices s|g,b|s,delta|s0 charged
to tau(g)^3. Averaging over g~G with 1/G accounts even for the
extra tau(g) in section 4 by the fixed divisor moment bound.
All dyadic counts cost fixed log powers. Choose A0 sufficiently
large for H0 plus those losses, then B0 as above, and finally
C in (6). This proves the stated estimate when u>1.

For u=1 the dyadic U is 1 and guv=gv<=3X. Use the original
SignedLcmBV proof on the primitive indicators, with V>>X/G
and hence V>>X^rho. The fixed k count is polynomial in L and
the progression restriction and numerator support have the same
interval property; the extra restrictions solely on the first
side do not change it. This avoids erroneously cutting off the
nonprimitive term k=0. If one prefers to exclude u=1 from the
new argument, it is exactly that previously bounded strip.

For mixed q<=sqrt(XL), (1) leaves, up to fixed log factors,
only G U^3 near or above X on the first cell. In particular
G^2>=sqrt(X) L^(B0+2) suffices for the entire mixed cube
condition because G U^3 <=(XL)^(3/2)/G^2. This lowers the
large-g threshold for this one-sided problem from X^(1/3+eta)
to X^(1/4) times a fixed log power. No conclusion about smaller
g beyond the stated (1), or about the whole triangle, is implied.

