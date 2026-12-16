# The product gate: high charges through all small x long pairs below length T

Supplement to VaughanHarperAnyGcdWide and VaughanHarperFareyGate.
Ordinary RH. In the latter note replace (G) by
   2<=q<=T^(1-eps),       sqrt(X L)<q'<=T^(1-eps),              (P)
   q q' <= X T^(1/2-eps),
where eps>0 is fixed and each side is in an arbitrary interval.
The product cut is optional when implied by the endpoints.
Either side can be designated as the long side. All conclusions
with arbitrary logarithmic saving of FareyGate hold: with
J=log L, for any fixed A>0 set
    Dwide=exp(K J^2/log J),   y=L^C,
K,C sufficiently large depending on eps,A. For common-divisor
coordinates B_D and the exact-gcd integrals B[g], both formed
WITH all prescribed cuts, one has
  sum_{D>=Dwide or Pmax(D)>y} tau(D) |B_D|
       + sum_{g>=Dwide or Pmax(g)>y} |B[g]| << X L^-A.           (1)
Ordering is permitted throughout; hard lcm intervals are also
permitted on the exact-gcd sum (not needed on B_D). Thus the original
small/large cross q<=sqrt(X L)<q' is treated up to q'<=T^(1-eps)
on this signed tail: its product already satisfies (P) with
eps/2, since sqrt(L) T^(1-eps)/sqrt(X)<=T^(1/2-eps/2)
in nonempty shells. At T=X^t the balanced numerical upper
exponent in base T is 1/(2t)+1/4-eps/2 subject to length slack.
For instance at t=.8 the product threshold approaches .875 per
side. This is for the discarded charges only, not all pairs.

## The joint bound, not separate maxima

As in FareyGate take arbitrary coefficients of magnitude <=tau(D)
and work first on Pmax(D)>y. Double q~Q, q'~Q'. When the product
cut is active retain only bins with Q Q'<=X T^(1/2-eps).
Inside each such bin separate the remaining product cut by
half-integer Perron, along with any other cuts as in FareyGate
section 3. Thus only independent intervals with ordinary twists
need be treated and all log costs are paid in advance. An lcm cut on the exact-gcd sum incurs a twist in g absorbed
before inversion, as in FareyGate section 3.
The lower bound q'>sqrt(X L) gives T>X^(1/(2(1-eps))) and hence
T>X^(.5+eps/2). Consequently the VAS equal-denominator deletion
in FareyGate section 1 costs O(X^(1-eps/2+o(1))), still sufficient.

Retain the same Farey gate Q Q'>=X m P/L^5 for D=m p, p~P.
It implies
   m P<=T^(1/2-eps) L^5,  Q,Q'>=m P X^eps/L^5.
In particular q/D and q'/D exceed X^(eps/2) for large X and
all edge estimates there hold with a power depending on eps.
The projected second moments via VHW use length at most
3 T^(1-eps) and hence fixed slack; the errors from the extra
p|r terms, smoothing and interpolation in Wide remain negligible.
The r intervals exclude 1. For the original doubled q interval
the fixed-m supremum divided by sqrt(Y/m), Y=X/P, apart from
log powers, costs at most
    sqrt(mPX)/Q + Q/sqrt(mPX),
and similarly with Q' on the other side. Assume Q<=Q' by relabeling.
If Q^2>=mPX then both first terms are <=1; the product is
bounded by
   4 QQ'/(mPX) <= 4 T^(1/2-eps)/P.
Choose c in (1/2-eps,1/2) and k=floor(c log T/log(2P)).
Then k>=1 and k log P/log T>=c-x-o(1) with x=log P/log T.
Use the same Holder argument as in Wide section 3; the product
of the two relative suprema is raised to 1/(2k), so a fixed
power of P is saved after the sqrt(k/P) from the prime moment.
This argument alone does NOT work if Q^2<mPX: the cross term
Q'/Q could be too large.

## The sparse arm: square the carrier on the actual small arcs

Assume Q^2<mPX. At fixed m,P,Q,Q' and after the same smooth
separations of Wide section 2, use
   K(z)=sum_{P<=p<2P} a_p e(T z P/p),   |a_p|<=1,
   U(z)=sum_{m|r, r~R} beta_r mu(r)/phi(r)
                 sum_n a0(n/Y) c_r(n) e(-T z n/Y),
where R=Q/P, Y=X/P, |beta_r|<=1, the r comparabilities are
fixed and z belongs to a fixed compact interval. All derivative
bounds needed for a0 are log powers, including those for
the Fourier-separated physical taper. We claim
   int |K(z) U(z)|^2 dz
       << L^O_B(1) (Y/m) (P + P^2 X^(-c1))                     (2)
for fixed c1>0 depending only on eps. With the other side in
ordinary L2 at cost sqrt(Y/m) times log powers, Cauchy gives
relative saving P^(-1/2)+X^(-c1/2), sufficient after summing
2 tau(m)/m, doubled bins, and the Fourier coefficients.

Open the Ramanujan sums into reduced a/r on the entire real
line, allowing every integer translate. Smooth Poisson, or
summation by parts to fourth order against the nearest
translate, bounds the inner transform by a log power times
Y times the envelope
   W_{a,r}(z)=(1+|T z-Y a/r|)^(-4),
summed over translates. All reduced a/r here have spacing
at least a constant times m/R^2. Thus the scaled centers Y a/r
have spacing bounded below by a constant, since mY/R^2>1.
The envelope sum is bounded pointwise. Cauchy implies
 |U(z)|^2 << L^O_B(1) (Y/R)^2 sum_{r,a reduced} W_{a,r}(z).
ONLY NOW enlarge to all integer a, dropping coprimality from
this positive majorant.

Let A0=T R/Y=T Q/X >= m P T^eps/L^5. Change variables to
u=T z-Y a/r in each summand. For fixed u and r the admissible
a lie in an interval of length O(A0) centered at -u r/Y
up to O(A0). Bound the entire nonnegative sum over a using a
fixed smooth majorant of (a+u r/Y)/A0. The resulting sum is
of absolute squares of
    sum_p a_p e(u P/p) e(X a/(r p)).
After expanding in p,p', the smooth exponential sum over a
has modulus at most
   C_N A0 (1+A0 ||X (p'-p)/(r p p')||)^(-N)
for every fixed N, uniformly under the translation by u.
The diagonal thus costs O(A0 P R/m) after summing r.

Fix distinct p,p'. Take a sufficiently small fixed eta>0, e.g.
eta=eps/10. Unless
   ||X (p'-p)/(r p p')|| <= X^eta/A0,
arbitrary fixed power savings follow by choosing N large.
In the exceptional case there is an integer j with
   |j r - X(p'-p)/(p p')| << X^eta R/A0
                                       = X^eta X/(T P).
It cannot be zero: X/(4P^2) divided by X^eta X/(T P) is
T/(4 X^eta P), tending to infinity since P<=T^(1/2-eps)L^5.
All candidate integers j r are polynomially bounded and
nonzero. The elementary divisor bound therefore gives at most
   X^o(1) (1+X^eta X/(T P))
possible r, even ignoring m|r. Relative to R/m=Q/(mP)
this is O(X^(-c1)), since Q>=X mP/(T^(1-eps)L^5)
and T>=sqrt(X). Both parts are uniform in u. Thus the
off-diagonal sum is O(A0 P^2 (R/m) X^(-c1)).
Integrate in u with weight (1+|u|)^(-4) and include
the prefactor (Y/R)^2/T. Since
   (Y/R)^2 A0 (R/m)/T = Y/m,
this proves (2).

Finally the smooth-D part at D>=Dwide is bounded on the
whole band by Wide section 5, and the exact-gcd assertions
follow by the same inversion as in FareyGate. In particular
no arbitrary phase was passed through a prime sum without
retaining its separate p coefficient. The small-arc proof
allows arbitrary coefficients even in this new regime.
