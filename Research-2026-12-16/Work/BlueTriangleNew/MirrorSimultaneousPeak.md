# Joint zero and short prime-sum obstruction for a genuine peak

A paper necessity, not an exclusion. Neither RH nor GRH is needed.
Use the notation of MirrorTenPairs and ActualPrimeMajorArcs.
Suppose along a sequence X tending to infinity that the actual
tapered P of BlueMirrorAssembly satisfies
          |P(alpha)| >= X^(19/24-o(1))
at some reduced a/q with X^.472 <= max(q,qX|alpha-a/q|) <= 2 sqrt X.
Then q=X^(.5+o(1)), h=X(alpha-a/q)=X^o(1) in absolute upper bound,
and for some r|q with q/r=X^o(1) there are at least r^(2/3-o(1))
distinct primitive characters chi modulo r simultaneously satisfying:

1. |F_chi(h)|>=X^(17/24-o(1)), with F_chi in ActualPrimeMajorArcs;
   some zero rho of L(s,chi) has Re rho >=17/24-o(1)
   and |Im rho| <= r^o(1).
2. For any prescribed H=r^o(1), these same characters may be
   selected to satisfy, uniformly for 1<=y<=r^(1/5), |v|<=H,
         |sum_{n<=y} b(n) chi(n) n^(-iv)| <= sqrt(y) r^o(1)
   for b=Lambda, b=1, b=mu, or simultaneously for any prescribed
   r^o(1) coefficient lists with |b(n)|<=r^o(1). Lists can depend
   on X,q but cannot be individually adapted to chi.

## 1. Keep the character labels through the level selection

By partial summation and MirrorTenPairs we have q=X^(.5+o(1))
and 1+|h|=X^o(1). For q>1 the subtracted background is O(q)
by variation and the geometric series, since alpha is at
distance at least 1/(2q) from an integer. The alternative q=1
is excluded too: here the background is O(X^.528) by the given
lower bound on B, and the prime sum has a power saving by
MirrorTenPairs. Removing (n,q)>1 from the prime sum loses only
logarithmic powers, as does replacing induced characters in the
Lambda sum by primitive ones. The standard Gauss expansion with
coefficients at most q^(-1/2+o(1)) now gives a sum of magnitudes
over characters mod q of at least X^(25/24-o(1)). Use a single
dyadic magnitude level and a single inducing conductor r|q.
Call the resulting set of labels H0.

We spell out a subset version of the five-factor argument. For
any subset D of H0 contributing at least X^(25/24-o(1)) in
magnitude sum one may apply the Heath-Brown identity directly
to the smooth taper. To avoid a tall Perron shift, take the
identity at scale 4X with mu cutoff (4X)^(1/5), i.e. expand
-L'/L using the first five powers of the truncated inverse
times L as in the Heath-Brown identity. Indeed if M is the
truncated inverse, the coefficients of (1-ML)^5 vanish through
4X, and -(L'/L)(1-(1-ML)^5) is the required finite expansion.
Split each raw factor into dyadic integer intervals (including
the singleton 1), retaining only boxes whose products meet
[X/(2 log^2(2X)),3X], with a harmless constant enlargement.
There are log^O(1) boxes, product of lengths X^(1+o(1)).
Merge any pair of length product <=X^(1/4) until none remain,
as in MPR Lemma 3.3 for B=sqrt X. Longer single factors have
coefficients 1 or log n. In this step use induced characters
mod q, so the long factors carry no extra coprimality weight.
Use the primitive label only when applying CGL or large sieves.

Mellin inversion of the smooth A(x)e(-hx) in ActualPrimeMajorArcs
costs X^o(1) in L1, with its ordinates restricted to |t|<=X^o(1).
Indeed each fixed derivative is X^o(1), and for any fixed small
eta>0 one can truncate at X^eta with error O(X^-20) by enough
integrations by parts, then let eta tend to zero diagonally.
Thus for some one product F and common t inside this range
           sum_{chi in D} |F(it,chi)| >= X^(25/24-o(1)).
There is no sharp cutoff in this formula. The at-most-four
factor case of MPR Lemma 3.8 applies as in MirrorTenPairs:
for a fixed point t, bound via a unit interval integration
using the polynomial and its derivative. The latter only adds
a logarithmic coefficient on one factor; the same proof applies
to log^j n for j<=2 by the same Cauchy formula for derivatives
of L. Equivalently retain the bounded Mellin kernel and use
the integral bound of that lemma directly to exclude k<=4
before choosing t. Use the latter argument.

The rest of MirrorTenPairs sections 1-3 applies verbatim with
s=1/2, allowing singletons in time. Thus r=X^(.5+o(1)), and
at least X^(1/3-o(1)) labels in D have all five factors at levels
X^(l_i/2+1/24+o(1)), where l_i denote their limiting length
exponents. The estimates apply uniformly by subsequences.
In particular |H0|>=X^(1/3-o(1)). Also |H0|<=X^(1/3+o(1)):
if larger by a fixed power, one needs an extra check since
the levels of F could concentrate on only part of H0.

For this check sum the obtained inequalities before dropping
small blocks. In any one product at any one t in the truncation,
the sum of |F| over labels whose individual |F| is below
X^(17/24-eta) is <=X^(25/24-c(eta)) for every fixed eta>0,
by the same level argument: total saturation would require
individual magnitude X^(1/2+5/24+o(1)). This claim is used
only for products with k>=5. The full contribution of k<=4
already has a fixed saving after integration. For k>=5 the
sum over labels of the supremum in t of |F| is <=X^(25/24+o(1)):
use unit interval integration and the derivative, now merely
divisor bounded coefficients on each merged factor, as allowed
by the pair argument. Hence at most X^(1/3+eta+o(1)) labels
ever exceed the cutoff for any product with k>=5. Removing
these labels from H0 leaves a total magnitude with a fixed
power saving, by the preceding integrated bounds. Since H0 was
a dyadic level of the actual F_chi(h), this proves the stated
upper bound on |H0| upon sending eta to zero. Consequently its
individual |F_chi(h)| must be at least X^(17/24-o(1)).

Now take D=H0 and retain the resulting simultaneous five-factor
labels. They have the desired zero by the smooth explicit
formula in ActualPrimeMajorArcs: these are nonprincipal, the
pole is absent, contribution above a subpower height cutoff is
negligible by the same diagonal argument as above and unit
zero counting, and only X^o(1) zeros are left. No assertion of
a single common zero ordinate for different characters is used.

## 2. Saturation leaves no room for growth of short tests

Let C be a product of the shortest two factors at the selected
common t. Its length M is <=X^(.4+o(1)) by averaging. Each
retained label has |C(chi)|>=sqrt(M) X^(1/12-o(1)).
For any prescribed list b and dyadic Y<=r^(1/5), write
    D_y(chi,v)=sum_{n<=y} b(n) chi(n) n^(-iv).
Then
    sum_{chi primitive mod r} |C(chi)|^2
       sup_{Y<=y<=2Y, |v|<=H} |D_y(chi,v)|^2
                        <= X^(.5+o(1)) M Y.
Here C includes the fixed coprimality mask from q. For fixed v
and y this is ordinary orthogonality with length O(MY)
<=X^(.5+o(1)); the sum of squared convolution coefficients
is <= M Y X^o(1) by the divisor bound. For the maximal prefix
split [1,y] into canonical dyadic blocks, apply Cauchy and
sum over the disjoint blocks at each size. Their total squared
coefficient mass still satisfies this same estimate by counting
factorizations, as in MirrorSparseDenominators section 2. For v
integrate over [-H-1,H+1] with one derivative as above (only a
logarithmic cost). This proves the display.

After dividing by the uniform lower bound on |C|^2 and by Y,
the sum over retained labels of the squared maximal ratios
is <= X^(1/3+o(1)), even summing over the indicated lists
and scales. At least half the retained labels thus satisfy
all the square-root bounds up to X^o(1), which proves 2.

This constrains any extreme peak at once on the low zero side
and on the short coefficient side. It does not prove that the
two properties are inconsistent; cancellation in a zero sum
at shorter scales cannot simply be ignored.

