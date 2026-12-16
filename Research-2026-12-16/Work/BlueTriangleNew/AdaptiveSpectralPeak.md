# An adaptive spectral condition for actual large values
Paper lemma under RH; not a pointwise bound.

Let A(n)=sum_(a,b>=1,a+b<=n)(Lambda(a)-1)(Lambda(b)-1), with its boundary
included at full weight. Let X be large, lambda=1+log X. Fix the common
E_X(t)=sum_(m>=1)(Lambda(m)-1) eta(m/(3X)) e(mt),
with eta as in HighQuarterRMS. It equals the true generating coefficients
on all indices m<=3X. AdditiveSaddle gives the exact principal-value
presentation of A(n) for n<=3X; MicrolocalRH, after rescaling N to 3X, gives
integral_(|t|<=V/X)|E_X(t)|² dt << V log²(2V) for 1<=V<=X/4.
Parseval gives the whole circle energy O(X lambda).

For an integer lambda²<=R<=X/16 and U=X/R define the real hard low-pass
   L_R(y)= E_X(0)²/2
    + PV integral_(|t|<=1/R) e(-yt) E_X(t)²/(1-e(t)) dt.
It is real for real y by conjugation. This is not positive energy and
does not replace E_X² by |E_X|² in the quantity investigated. All norms
below are only auxiliary estimates.

## 1. Nearby signed values determine the low-pass value
For integer X<=n<=2X, the symmetric average of A(n+d), |d|<=R,
inserts the exact multiplier
   M_R(t)=sin((2R+1)pi t)/((2R+1)sin(pi t)).
The half term E_X(0)²/2 is unchanged. For |t|<=1/R we have
|M_R(t)-1| << (R t)² by termwise cosine cancellation. For
1/R<=|t|<=1/2 we have |M_R(t)| << 1/(R|t|). Consequently
   | L_R(n) - (2R+1)^(-1) sum_(|d|<=R) A(n+d) |
        << X log²(2U).                                               (1)
Here the difference at zero is an absolutely convergent integral.
For 1<=V<=X/4, on a dyadic shell |t|~V/X the absolute error is
   << X log²(2V) min((V/U)², U/V),
with at most a constant number of crossing shells. Sum below U by
the first geometric factor and above U by the second; the log²
weight gives O(X log²(2U)). On |t|<=1/X use |M_R-1| << R²t² and
the local energy at V=1. On |t|>1/4 use the full L² estimate and
1/R to get O(X lambda/R), also bounded as claimed. No exceptional
spectral sample or transition term has been discarded.

## 2. An exceptional value forces an adaptive low-frequency plateau
By TruePersistence, if |A(n)|>=B X lambda² with B larger than a fixed
constant, then there is a universal c>0 and, with rounded endpoints,
   R=min(floor(X/16), floor(ceil(lambda²) exp(cB))),
such that A(n+d) has the same sign and size >=(B/2)X lambda²
for every integer |d|<=R. In particular (1) gives
   sgn(A(n)) L_R(n) >= (B/2)X lambda² - C X log²(2U).
For B sufficiently large this is >=(B/4)X lambda². Thus a sufficiently
large peak cannot be explained solely by frequencies |t|>1/R.

Also differentiation of the finite integral (its t factor removes
the principal value) gives the uniform estimate
   |d L_R(y)/dy| << integral_(|t|<=1/R) |E_X(t)|² dt
                << U log²(2U).
If V=U straddles the edge of the stated fixed local bound, split at
X/4 and use global energy for the rest; in our range R>=lambda²
no such split is needed for large X. The attained low-pass value
therefore keeps the same sign and stays >=(B/8)X lambda² throughout
a real interval of radius
   c' B R (lambda/log(2U))²
about n, with a suitably small absolute c'. This yields a genuinely
sparser adaptive test grid for L_R, not a conclusion that A remains
large on this enlarged interval. The narrower A plateau and the
wider low-pass plateau are distinct statements.

## 3. Remaining estimate
One could now exclude peaks by bounding the signed low-pass L_R only
at the adaptive scales R tied to peak height and at the corresponding
grid centers. This is a necessary reduction, not itself an estimate
of L_R on that grid. In particular R can be merely polylogarithmic
when B is moderately large. In that case U=X/R is still large, and
previous low-frequency control U<=exp((log X)^(2/3)) does not apply.
Replacing the signed low-pass by the absolute sum again gives
O(X log³(2U)), which does not close the pointwise theorem.
## 4. Sparse adaptive grid: an equivalent target, not yet verified
For each positive dyadic integer j (j=1,2,4,...) write
   R_j=ceil(lambda²) 2^j,   D_j=ceil(lambda²) 4^j.
Retain the j with D_j<=X/16, and consider only integer grid points
m in D_j Z intersect [X/2,5X/2]. A single sufficient and necessary
test for the uniform target is
   sup_(allowed X,m) |L_(R_j)(m)| / (j X lambda²) -> 0  as j -> infinity.
Use the same E_X in each box. Formula (1) remains valid for these grid
points; their averaging windows still lie in (0,3X].

To see sufficiency, if unbounded heights B occur, choose j dyadic
with c0 B/2<j<=c0 B for a sufficiently small fixed c0. Rounding j
changes only constants. Since the known pointwise estimate gives
B=O(lambda), c0 can also be chosen so D_j<=X/16 for large X.
Choose the nearest grid point to the center of the original peak.
Its entire R_j averaging window stays inside the actual plateau:
D_j/2+R_j <= min(X/16,ceil(lambda²)exp(cB)) after reducing c0 and
taking large B (the crude B=O(lambda) leaves a fixed power margin).
Every summand in its average has the same sign and amplitude at least
(B/2)Xlambda². Equation (1) implies the grid-test ratio is bounded
below by a positive constant, a contradiction. This proof uses
actual peak persistence, not continuation of the low-pass function
outside the interval where it is controlled.

Conversely the uniform conjectured bound for A gives an O(Xlambda²)
bound for the average at every such grid point. By (1) it also bounds
L_(R_j)(m), and division by j proves the test. This equivalence reduces
both the grid density and the demanded precision at large j. No
estimate establishing that test is claimed.
