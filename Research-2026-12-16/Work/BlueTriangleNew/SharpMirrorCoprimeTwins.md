# Coprime real equal-slot packets at and beyond four sevenths

Paper estimate; original sharp X and the actual b_q of
BlueMirrorAssembly. This applies in particular to g=1 with
all determinant signs, all harmonic lifts and both denominators
at T^(4/7), and also up to a fixed margin from T^(3/5).
It is NOT for the entire coprime square. The required width
restrictions below are on true prime slots and a cofactor;
no smoothing in the cofactor or factorizability of its weight
is assumed. This is complementary to VaughanMirrorCoprime211.

Fix 2/7<=a<3/10 and a sufficiently small fixed eta>0. Use
X^.91<=T<=X on one smooth middle shell and write theta=2a.
Consider squarefree q=x p r where x<=T^.12, p and r are primes,
and all the following tests hold, with fixed implicit factors:
    r ~ T^a,    x p ~ T^a,
    max(.17,2theta-1+eta) <= log_T p <= 2-3theta-eta.           (1)
The primes are unique since x is smaller than either and p is
smaller than r by a fixed power. On this mask use the actual b_q
multiplied by arbitrary separate bounded coefficients of p and of
the PAIR (x,r). The doubled intervals for r and xp may depend
arbitrarily on x within the fixed comparabilities. In fact only
the p interval must retain interval or uniformly bounded variation
structure for fixed x,r; the r interval can be absorbed in the
arbitrary mask. Use independent such choices on the two sides.
Then
  |int W(alpha) e(X alpha)
           sum_{gcd(q,q')=1} Zq(alpha) Zq'(alpha) d alpha|
                            << X                                  (2)
on the shell, where the indicated masks are understood and W
includes the shell cut. Thus the whole collection of these shells
costs O(X log X), one logarithm below the triangle budget.
No power saving on a single shell is claimed.

For example at a=2/7 take ALL T^.01<=x<=T^.10, all primes
p in [T^a/x,2T^a/x] and r in [T^a,2T^a], independently with
sharp endpoints. At a=.299 take T^.098<=x<=T^.100 and the
same prime windows: p then has exponent between .199 and .201
up to o(1). Both denominator lengths are
T^.598. The product exceeds X by a power and both denominators
exceed sqrt(X log X); the original lcm test therefore holds
identically in (2).

## 1. Simultaneous energetic target

Write b'_q for one masked weight. For d>=1 use
 C_d(n)=sum_{d|q} b'_q c_q(n),
 P_d(alpha)=sum_n a_0(n) C_d(n) e(-n alpha),
where c_q is Ramanujan's sum and a_0 is the actual physical
taper chi(n) exp(-n/X) of BlueMirrorAssembly. We prove for a
smooth nonnegative shell majorant phi supported away from zero
  sum_d int phi(m/T) |P_d(m/X)|^2 dm/T << X.                   (3)
Indeed the K kernel cutoff can be restored with negligible
error by the original uniform tail, even after summing d:
sum_{d|q} is over q<=O(X^.6) and the original kernel error
per fraction is O(X^-9), with |b'_q| << 1/phi_E(q).
Here phi_E denotes Euler's totient. The original shell multiplier
after rescaling has bounded modulus. Insert
  1_{(q,q')=1}=sum_{d|q,d|q'} mu(d)
in the signed integral and apply Cauchy on (d,m). This proves
(2) from (3). In particular no Hermitian estimate was directly
applied to an arbitrary submatrix.

The combined elementary harmonic budget is
  sum_q tau(q)/phi_E(q) << 1                                    (4)
on (1). Indeed each of r and p costs O(1/log T) by Chebyshev
in doubled intervals, first fixing x,r for the p interval.
On squarefree x, sum_{x<=T^.12} tau(x)/phi_E(x) << log^2 T
by the Euler product with local factors 1+2/(p-1). We use (4)
for the two axes; the non-axis terms need signed cancellation.

## 2. Axes and freezing, including the sum over d

For clarity the physical diagonal already satisfies
  sum_d sum_{n<=3X, n>=1}|C_d(n)|^2 << X.
Apply the proof of VaughanMirrorAllCofactors section 2 with
P=p r and each mask separately subject to d|q. Explicitly expand
c_P(n)=sum_{s|P,s|n} s mu(P/s). At any n<=3X there are O(1)
choices of s as its prime factors exceed T^.17. At fixed s,
Cauchy in P/s with weights 1/(P/s) costs O(1) since all those
primes are in fixed positive exponent ranges. If
 B_{P,d}(n)=sum_{x:d|Px} b'_{P x} c_x(n),
we thus pay at most a constant times
 sum_{P,s|P} s^2(P/s) sum_{j<=3X/s}|B_{P,d}(s j)|^2.
Here c_x(s j)=c_x(j) by coprimality. The additive large sieve
at spacing >=T^(-.24) bounds the inner sum by
  O(X/s) sum_{x:d|Px} phi_E(x)|b'_{P x}|^2
because s<=P<<T^.6. Multiplication by the outside factor gives
X P; P/phi_E(P) and tau(P) are bounded. Sum now over d and
use (4), proving the assertion.

Use VaughanMirrorSquare (4) on each component with
  A_{h,d}=h sum_{h|q,d|q} mu(q/h)b'_q .
Each |A_{h,d}| and |C_d(n)| for 1<=|n|<=X^O(1) is X^o(1).
The per-component freezing and interpolation costs
O(X^o(1)(H^2+H)), H=X/T, remain power saving after summing
d<<T^.6 as H<=X^.09. Thus the entire l=0 line is O(X) by
the physical diagonal. For D=0 use the exact inversion
 sum_{v|h} A_{h,d}/h=b'_v 1_{d|v}
(sum over h) in section 2 of that note. The cost including its
intersection with l=0 is
 O(X) sum_v tau(v) sigma_1(v)|b'_v|^2 << X.                       (5)
For the last step use (4) with an additional factor
sigma_1(v)/phi_E(v): for p,r it is bounded and on the remaining
squarefree x the local majorant is
1+2(l+1)/(l-1)^2 at a prime l, still giving O(log^2 T).
No masked Mertens claim is used.

## 3. Keep the common divisor inside the off-axis arithmetic

In VaughanMirrorSquare (4) use h=g i, h'=g j, (i,j)=1.
Here g is internal and is NOT the original gcd of q and q'.
Let i~I, j~J and truncate as there:
   |l|<=X^s H/g,   |D|<=C X^s g I J/X,
   1<=|l D|<=U=C X^(2s) I J/T.
Take s positive sufficiently small in terms of the margins.
Rapid decay allows arbitrary power accuracy even after all d.
Open both A coefficients with q=g i m, q'=g j m'. The absolute
harmonic cost of m,m' is O(log^2 X) up to subpower by the bound
on b. The vital restriction is
       d|g i m, d|g j m'  ==> d|g m m'                            (6)
by (i,j)=1. Thus at FIXED g,m,m' the number of d is X^o(1),
not T^.6. Once fixed, each of the two divisibility tests is
one-sided. This ensures the power savings survive simultaneous
projection, rather than paying a separate power error for every d.

Separate the scaled smooth weights as in VaughanMirrorSquare
section 3, collecting the signs and divisors of |lD| at subpower
cost. The prefactor is O(X^(1+o(1))/(g I J m m')). The j weight
is arbitrary bounded up to X^o(1). On the first side set
f=log_T(g m). Whenever U>=1 one has
       f<=2theta-1+O(s)+o(1)
since I<<T^(theta-f), J<<T^theta. Hence p cannot divide g m,
by (1). Also r cannot divide g m. Thus g m divides x, and we
may write i=p w with x=(g m) w/r, where r is the unique large
prime of w of the prescribed size. This gives separate p,w
coefficients. In particular d|g m p w is automatic on the p
part for d with no p factor, and can in general be imposed by
classifying the obligatory primes of d between p and w at
divisor cost, disjointly since q is squarefree. Squarefreeness
of q itself imposes no p,w cross test by the disjoint sizes.
For b_q one must still preserve separation: open the defining
sum over n of mu(q n) log_+(3X/(q n))/(q n), keeping n fixed
at harmonic cost. Its coprimality splits over p and g m w.
The logarithm and interval for p at fixed w separate by ordinary
partial summation and truncated Perron on positive integers with
half-integer endpoints as in VaughanMirrorAllCofactors section 3.
Equivalently, any uniformly BV list of allowed p weights depending
on w is an l1-bounded combination of prefixes with w-dependent
endpoints. Perron makes the common p twist independent of w.
Dyadic restrictions on i=pw are treated identically.

For completeness apply the Deshouillers-Iwaniec estimate as
stated in Bettin, Chandee, Radziwill, Proposition 2, p.6,
https://arxiv.org/pdf/1411.7764 , with lengths J,W,U,V, rho=1,
V the dyadic size of p and W that of w. Divide by I J, VW~I.
As in VaughanMirrorAllCofactors section 4 the bound is
 X^(s+o(1)) T^(-1/2) times
 [ (J W)^(1/2) +
    ((U+V)^2 J W (J+V^2) + (U+V) U V^2 W^2)^(1/4) ].
By (1), U<<V, V^2<<T^theta, JW<<T^(1-eta),
  V^2 JW (J+V^2) << V T^(3theta) << T^(2-eta),
  U V^3 W^2 << X^(2s) V T^(4theta-1) << X^(2s) T^(1+theta).
Thus there is a fixed power saving. Sum over d by (6), over
g,m,m',n harmonically, and over the dyadic and absolutely
summable Fourier separations. This proves (3) and (2).

The genuine unused region includes x very small at the exact
four-sevenths edge, and masks for which losing a dyadic prime
condition spoils (4). Neither the condition on the chosen prime
nor the cost of summing over d can simply be dropped.

## 4. Either a whole moving prime exponent, or arbitrary bounded gcd weights

There are two separate extensions. Each costs O(X log X) on a
shell, hence O(X log^2 X) altogether, with the original center.

First, one may let r run freely across a fixed positive range of
exponents. More precisely take 4/7<=theta<3/5 and keep x<=T^.12,
  max(.17,2theta-1+eta) <= log_T p <= 2-3theta-eta,
  theta/2 <= log_T r <= .41,    T^.56 <= x p r << T^theta.
For fixed x,r let p be restricted to a single doubled interval
at an ARBITRARY location (and intersected with the displayed
bounds), with the same coefficient conventions as above. This
includes the entire fixed denominator packet
                 T^theta <= x p r <= 2 T^theta
on these exponent ranges by taking the p interval starting at
T^theta/(xr). The lower T^.56 bound implies q q'>X by a power
throughout T>=X^.91. The two large primes are still separated
by a fixed power. All arguments through section 3 hold without
change except that the r harmonic sum is O(1), so both (4) and
the arithmetic sum in (5) cost O(log X). In particular the d
sum is still simultaneous. If desired one can instead keep
r in a fixed doubled interval and allow the full range of p;
the p tests must then be a bounded number of intervals/BV
conditions for each x,r. In this variant too, coprimality is
imposed on the two full denominators.

Second, for the original TWO doubled slots of (1), one may
replace the coprimality indicator by ANY complex weight
  F(gcd(q,q')),       |F|<=1.
This is a result for the resulting uncut signed integral, not
a license to impose a joint q,q'-dependent lcm cutoff. One
may e.g. support F on gcd<=T^.02 to retain lcm>X by a power.
Indeed write F(n)=sum_{d|n} lambda(d), where lambda=mu*F
in Dirichlet convolution and |lambda(d)|<=tau(d). Use the
weighted version of (3), multiplying each term by tau(d).
Even the raw per-component cutoffs and interpolation errors
allow this subpower weight. In section 2 the price is
  sum_{d|q} tau(d)=3^omega(q)
on squarefree q, replacing 2^omega(q). The small cofactor
Euler product now costs O(log^3 T), while the two doubled
prime intervals save log^2 T. Thus both axes cost O(X log X).
For the non-axis terms (6) still costs only X^o(1) including
these extra weights. Cauchy as before proves the assertion.
The absolute value of the integral may in particular be
summed over exact gcd classes by choosing F after the classes
are integrated. This last assertion concerns fixed shell
multipliers, not individual determinant indices.

In both extensions the full l=0 physical diagonal is controlled
without replacing the arithmetic coefficient by any averaged
surrogate. The two separate extra logarithmic costs have NOT
been incurred simultaneously.

For the first extension a simultaneous bounded Mobius transform
|lambda(d)|<=1 is free. For instance require that no prime in an
arbitrary set divide the gcd: lambda(d)=mu(d) on integers composed
of primes from that set and zero otherwise. If the product of
all allowed common primes <=T^.01 the original lcm test is automatic.
One may instead prescribe any one exact gcd; its lambda(d) is
mu(d/g) on multiples of that gcd and zero otherwise.

