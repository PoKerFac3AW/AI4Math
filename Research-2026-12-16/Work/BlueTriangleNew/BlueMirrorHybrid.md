# Mixed first cell via an additive carrier and a hybrid fourth moment

Paper result under ordinary RH, for the actual continuous masks of
BlueMirrorAssembly. Keep g~G,u~U,v~V,a~Y,q=gu<=Q<gv=q',a<u and
D=guv>X. For any fixed 0<epsilon<1/20 and any H0>0 the boxes with

       U>=X^epsilon,    Y>=sqrt(U),   G U^3<=Y X^(1-epsilon)       (1)

cost O_{epsilon,H0}(X/L^H0). There is NO condition comparing
Y and P=GUV/X. Sharp dyadic bins, the two global restrictions
of MirrorAllLater, and the original sharp q,q',D bounds are allowed.
This extends BlueMirrorTwisted into Y<P. It does not handle every
small numerator or the region GU^3>>X Y.

## 1. Large s in the second primitive opening

Put kappa=epsilon/100. Use the opening of BlueMirrorRepeat before
deciding how to enforce (u,v)=1. The divisor s|g of the second
primitive test is split at X^kappa. For larger s use the additive
version there, including d,h and the change of variables u=d h z,
v=f d w, ell=h y. Its coefficient norm (4) can use either the
old counting bound or BlueMirrorTwisted (3). In the ordinary
additive sieve the sample term V/(fd) can be treated by the local
estimate (4') of SharpMirrorSmallNumerator with e'=1. The required
local condition is (V/(fd))*(Y f d/P)=XY/(GU)>>1 by (1).
The frequency locations and spacing are unchanged. With the old
multiplicity bound, this term thus costs, in units X/G,
    X^o(1)/(sqrt(s) f d h).
For the spacing term s(U/(dh))^2 use instead BlueMirrorTwisted
(3) and the full-circle estimate, giving exactly (5) in that note.
It sums to X^o(1) sqrt(GU^3/(XY)), a power saving. To combine
these assertions, Cauchy is applied to the DISTINCT classes;
the squared coefficient norm is bounded by the minimum of the
two estimates, and the sample norm squared is bounded by
 (V/(fd)+s(U/(dh))^2) (V/(fd)) min(1,Y f d/P) X^o(1).
Use the first norm bound on the first term and the second bound
on the second term. No large d,h grouping is needed.

Here the mixed taper is removed by joint Abel summation as in
BlueMirrorRepeat; the sharp v cuts may depend on z but not on a,y,
and each distinct frequency determines z. Thus the w interval
maxima in SharpMirrorSmallNumerator are valid, and the y interval
can still be taken common across a at each z. The a cuts from
MirrorAllLater give intervals at fixed z,t, t=X(alpha-a/q);
all needed a variation bounds hold on them. The common cutoff
on q is independent of a. This argument does not use P>=X^epsilon.
All f remain <<P L^3. Hence summing over fixed s>=X^kappa
and the remaining divisors as there gives a power saving.

## 2. Hybrid estimate for a free factor of arbitrary length

For R>=2 and T>=1 use all primitive characters modulo r~R
with r>1. For arbitrary coefficients supported on n~M, one has
 sum_{r,chi} integral_{|t|<=2T} |sum a_n chi(n)n^(it)|^2 dt
       << (R^2 T+M) sum |a_n|^2.                              (2)
For completeness take intervals of log n length c/T for a
sufficiently small absolute c. Plancherel on log scale gives an
upper bound C T^2 times the integral over all interval origins
of the squared moving sum: the transform of the box has modulus
>>1/T on the desired frequencies. Apply the usual primitive
large sieve on each moving interval (length O(1+M/T)) and
integrate; each n occurs on a set of length c/T. This proves (2).
All moment statements below allow lengths and integration ranges
bounded by fixed powers of X.

For fixed smooth phi supported in a compact subinterval of (0,infty)
and any B>=1/2, the free sum satisfies
 sum_{r,chi} integral_{T<=|t|<=2T}
    |sum_n phi(n/B) chi(n)n^(it)|^4 dt
       << X^o(1) R^2 T B^2.                                   (3)
The same holds on |t|<=2 with T=1. If B^2<=R^2 T apply (2)
to the square with divisor-bounded coefficients. Otherwise apply
Poisson modulo r using primitivity. Apart from a unit scalar,
the result is
 B/sqrt(r) sum_{m!=0} conj(chi(m))
         integral phi(x) x^(it) e(-m B x/r) dx.
The zero term vanishes for r>1. Fix any arbitrarily small nu>0.
For T<=X^nu, integration by parts restricts |m|<<R X^(2nu)/B
with negligible error, giving the bound O(sqrt(B) X^(2nu))
since B>R. For T>X^nu, all but the appropriate sign and
|m|~M=RT/B have negligible total by repeated nonstationary
integration by parts, allowing constant-factor dilates in ~.
If this range is empty there is nothing to do. Assume t>0;
the other case is its signed analogue. Substitute x=r T v/(m B).
After extracting (r T/(m B))^(it), the remaining integral is
 a integral phi(a v) exp(i t log v - 2 pi i T v) dv,
 a=r T/(m B) comparable to 1. Its magnitude and first derivative
in a are O(T^(-1/2)) by the ordinary second derivative bound
on the common compact v range, uniformly in the parameters.
Thus Abel summation bounds the original by
 O(B/sqrt(R T)) max_I |sum_{m in I} conj(chi(m)) m^(-it)|
plus negligible error, with I in a fixed dilate of [M,2M].
The fourth moment of the maximum costs
 X^o(1) (R^2 T+M^2) M^2
by decomposing intervals into dyadic nodes and applying (2)
to the square on each node. Indeed per level the sum of the
squared coefficient norms is at most X^o(1) M^2 by counting
pairs in disjoint nodes. Since M^2<R^2 T this proves (3).
All power losses from nu can be made arbitrarily small.
Extra exclusions (n,K)=1 with K<=X^C cost only X^o(1)
by expansion into divisors and using (3) at B/l for l|K.
Intervals of length parameter below 1/2 in this argument are
empty or bounded and obey the same estimate up to constants.

## 3. Small s, conductor setup and low conductors

Now s<X^kappa. Use exactly the alternative opening and accounting
in MirrorConductorSieve sections 1-2: KEEP the coprimality with
the second w, write u=h z, ell=h b y, s=b s0, and set
 Z=U/h, W0=V/f, T1 comparable to s0 f J0/h within log powers,
 J0=X/(GV), M=W0 T1 >> s0 X/(G h L^2), W0>>sqrt(X)/L^4.
This M is a product of lengths, not the support cutoff 3X.
Write z=d z1, d~D0, primitive conductor r=lambda z1~R
where lambda|s0 and R=lambda Z/D0. The Gauss factor is bounded by
 X^o(1) sqrt(R)/(s0 Z). Here (1) gives
 M Y >> s0 Z^3 h^2 X^epsilon/L^2,    M >> s0 Z^2 X^epsilon/L^2,
since Y<=2U. We use M up to constant factors. The prefactor
1/(h f b) and harmonic m1,m2 costs are exactly as in (4)-(5)
of that note.

For R<=X^(4 kappa) the low-conductor argument is unchanged,
as follows. Up to L^(2A0) use (6) there with Y summed trivially.
Above that cutoff split mu(w) using its finite convolution
identity with truncation X^(kappa/2) and an integer number
of slots >4/kappa. In the product w y, two groups of lengths
>=X^(10 kappa) can be formed unless one free factor is
>>M/X^(10 kappa): use a factor between these endpoints or
accumulate smaller factors until crossing the lower endpoint,
using M>>X^.4. In the former two-group case (8) there saves
L^(-A0) before fixed log factors since R<=X^(4 kappa).
In the one-long-factor case direct Polya--Vinogradov with all
other variables frozen gives a power saving by section 4 there.
The low-conductor estimates use only fixed log losses (never
the X^o(1) factor in the displayed Gauss bound here); see
MirrorConductorSieve sections 2-5. Taking A0 large gives any
desired log saving in this range.

## 4. Large conductors: group one fourth moment and one second

Take R>X^(4 kappa), with the same convolution decomposition.
Unlike the preceding case retain the sum over a, extending the
imprimitive character to its primitive source with the actual
coprimality tests. For fixed z, the restriction (a,gu)=1 and
the scaled weight Y W(a/(gu)+t/X)/q have exactly the form used
in BlueMirrorTwisted. Its twist is X/(gu), and its normalized
fourth norm at fixed r (divide the a sum by Y) is
  << X^o(1) (Y^(-1/2)+R^(-1/2))                               (4)
by (2) there, including interval cutoffs. For fixed d this
holds with r determining z, even though the twist varies with z.
No w or y interval depends on a. The condition q<=exp(L^.70)
with a<=exp(3 sqrt L) removed gives only an interval cut.

Put H=X^kappa max(1,R/Y). If some factor of w y has length
>=H, take one such free factor as B. It is free since truncated
Mobius slots have length <=X^(kappa/2). Otherwise multiply
factors up to the first crossing of H, to make B in [H,O(H^2)].
In either case let C be the remaining product, so BC is comparable
to M; a product of no factors is treated as length one. In the
second case H^2<<R X^(3 kappa) since R<<s0 U and Y^2>=U.

We make explicit the treatment of sharp product cuts. For a
single long free slot use a fixed smooth dyadic partition in
that slot instead of sharp bins; this is possible since the
free slot is unrestricted except through the product w or y.
If it is y, insert a smooth envelope equal to one on its dyadic
interval. The sharp w and y intervals after Abel summation,
including cuts depending on z, are separated by Fourier inversion
in log w and log y with a COMMON absolute majorant
 C_j (1+|t|)^(-1)(1+|t|/X^C1)^(-j)
in each variable, for C1 fixed sufficiently large. Indeed smooth
the endpoint indicators in gaps between consecutive integer
arguments, on widths X^(-C1) in log coordinates; all relevant
variables lie between 1 and fixed powers of X. Use a fixed
compact dyadic log envelope for each product; the truncation
error beyond a larger fixed power can be made negligible.
This allows absolutely bounded totals of normalized dyadic
integrals dt/T up to logarithmic losses. In the long free factor
case apply (3) in its own product's Mellin variable and apply
the ordinary primitive large sieve at each fixed Mellin pair to
the complementary product C, whose coefficients are independent
of z1 and the character at fixed d. The twists on the factors
of C have unit modulus. In the second case use the ordinary
primitive large sieve on the square of B at each Mellin pair.
All norms incorporate fixed-coprimality tests as in section 2;
the z1 dependence in w,y has been absorbed into the character.

Consequently at each fixed d and normalized Mellin block the
unnormalized character-sum norms, dividing each polynomial by
its length but NOT dividing the measure by the number of
characters, are at most X^o(1) times
 a (fourth norm): R^.5 (Y^(-.5)+R^(-.5)),
 B (fourth norm): R^.5 /sqrt(B) * X^(.75 kappa),
 C (second norm): 1+R/sqrt(C).
Indeed in the composite B case the fourth norm is at most
(1+R^2/B^2)^.25, and B<<R X^(3 kappa). The same estimates
allow a fixed power of L from all prior summations by parts.
By Holder 4,4,2 and summing the Gauss factor over O(D0)
values d, with D0 sqrt(R)/(s0 Z)<=1/sqrt(R), this costs
 X^(.75 kappa+o(1)) sqrt(R/B)
              (Y^(-.5)+R^(-.5)) (1+R/sqrt(C)).                (5)
The term without R/sqrt(C) saves at least X^(-kappa/2)
BEFORE the X^(.75 kappa) factor by B>=H. For a free B the
extra factor is absent and this suffices. For a composite B,
use the actual fourth norm max(1,sqrt(R/B)) instead of its
uniform bound: the first term is then at most
 X^o(1) [X^(-kappa/2)+Y^(-.5)+R^(-.5)], a power saving.
For the remaining term use (5) as given; its cost is
 X^(.75 kappa+o(1)) (sqrt(R^3/(M Y))+R/sqrt(M)).
Since R<<s0 Z, s0<=X^kappa, both terms save a fixed power
by the bounds in section 3. This completes the proof, after
the same harmonic and divisor sums as MirrorConductorSieve.

The role of the hybrid estimate is specific: a long free factor
cannot simply be bounded by an untwisted character interval
estimate while simultaneously applying a sieve on the remaining
product, because the sharp product cut couples the two.
