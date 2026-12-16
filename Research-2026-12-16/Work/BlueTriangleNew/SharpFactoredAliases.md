# A single short translate instead of two on factorable aliases

Paper extension of SharpTranslateAmplification.md and SharpDistinctAliases.md.
Here we bound an actual subset of the nonzero determinant aliases, not
all aliases. A logarithmic number of overlapping factor windows can be
made disjoint at no power cost.

## Statement

Assume AB=N^(1+o(1)), A=N^a<=B=N^b, h=log_N H, t=b-a.
Work in a positive shell with kq-lp=D and p,q distinct primes. Let
Z=N^z and suppose the following hold with fixed power margins:
 t<z,   h/3<z<h,   h+3z/2-t<a/4.                              (1)
Consider exactly those aliases in which l has a prime factor in
[Z,2Z). Their signed contribution to the sharp main kernel is
O(N^(1-c)) for some c>0. This also works for a union of such
windows with uniform margins and for a restriction on the eligible
primes in each. The sign-reversed shell is identical by reflection.
In the balanced case a=b=1/2+o(1), one may take any fixed
0<h<1/12 and z slightly above h/3, for example h=.075 and z=.03.
This goes beyond 1/28, but only for factorable aliases. There is no
claim that all other l are sparse. In particular prime l near B/H
need not have such a factor.

## 1. Isolate the smallest eligible factor

Conditions (1) imply h+z<a/3:
indeed h+z<a/4+t-z/2<a/4+z/2<a/4+(h+z)/4, using z<h.
Thus HZ<A by a fixed power margin, and D may be restricted to
0<|D|<=N^eta by Gevrey decay for arbitrarily small fixed eta.
Here and below N^(O(eta)+o(1)) losses can be absorbed by the margins.
Use SharpDistinctAliases section 4 with p,q interchanged, i.e.
extract the phase e(-Nl/q). In units of NH/(AB), the remaining
smooth amplitude is a function of p/A,q/B,lH/q and ND/(pq)
on the compact alias support, apart from prime log weights.
Every fixed number of scaled derivatives costs N^(O(eta)+o(1)):
differentiate the compact kernel and the translated transform and
use Cauchy and Plancherel as there. The k cutoff is unnecessary
once l is localized, since k/p=l/q+D/(pq). All discarded tails
are negligible by the same argument as section 2 there.

Choose the least eligible prime factor m of l and write l=m v.
For a union of windows, first fix the doubled block of m.
Exact least-factor selection is equivalent to m<=f(v), where
f(v) is the least eligible prime dividing v, or an integral
sentinel above all eligible primes if none. This includes m|v.
The relation has a separated expansion of total cost O(log N):
expand the indicator of a nonnegative difference f(v)-m modulo
a period larger than twice the maximal possible difference in
absolute value. Its normalized Fourier coefficients are bounded
by O(1/(1+distance of the index to 0 modulo the period)).
Separate the smooth amplitude by a Fourier series on a fixed
larger box in p/A,q/B,m/Z,vHZ/B, retaining support cutoffs.
Thus it suffices to save a power over AB/H in
 T=sum_{q,v} beta_q lambda_v sum_{m,p: mvp=-D mod q}
        c_m alpha_p e(-Nmv/q),                                   (2)
where the sequences have modulus at most one, m is prime of
scale Z, q,p primes of scales B,A, and v positive of scale
V=B/(HZ), up to fixed constants. Here q cannot equal p since
D is nonzero smaller in magnitude than q.

## 2. Cauchy and the single translate

By Cauchy over q,v, |T|^2 is bounded by O(BV) times the sum of
the squared inner sums. Extend q to integers in [B,2B) coprime
to D and require (mp,q)=1 inside; extend v by a fixed smooth
nonnegative majorant w(v/V) equal to 1 on its permitted interval.
The diagonal m1=m2, equivalently p1=p2=x, contributes O(AB/H)
to the sum of squares: for each m,x,v the number of q dividing
mxv+D is N^o(1) by the divisor bound, and ZA V=AB/H.
Here and below this O includes the stated N^o(1) loss.
Its contribution normalized by (AB/H)^2 is O(B/(AZ)), up to N^o(1).

For unequal m1,m2 write x=p1,y=p2. As before
 d q=m1 x-m2 y,   0<|d|<=X=4ZA/B,   (d,m1 m2 x y)=1.
For these primes with x!=y the unit restrictions on m_i p_i
are automatic. The variable v lies in one class
 v=-D inv(m1 x) mod q.
Poisson on this class gives, for each tuple, exactly
 (V/q) sum_r what((r+N(m1-m2))V/q) e(-D r inv(m1 x)/q).
Here what is the negative-sign transform and the sum over r is
over integers. Write r=-N(m1-m2)+s, |s|<=Y=HZ N^eta by rapid
decay. In particular r is nonzero. Instead of two independent
length H translates we pay for one of length HZ.

## 3. Off-diagonal completion and multiplicities

Twice using reciprocity, the phase before multiplication by -D is
 r/(m1 x q) + d r inv(m2 y)/(m1 x)
 = r/(m1 x q) + d r/(m1 x m2 y) - d r inv(m1 x)/(m2 y).
The two real terms are bounded and of total variation N^o(1)
in x on the interval where q is of scale B and x is of scale A:
use |r|<<NZ and |d|<=X, and monotonicity of 1/x and 1/q.
The normalized smooth weight (B/q) what(s V/q) has bounded
variation as well. Retain V/B=1/(HZ) outside.

Apply the second Cauchy over x,y exactly as in
SharpTranslateAmplification. The additional (q,D)=1 restriction
is imposed by inclusion-exclusion over divisors e of D, changing
the progression modulus |d| to |d|e. Its coefficient m1 is
invertible since |D|<Z. No such factor contains y. For two tuples
whose y-component rationals g=-d r/(m1 m2) differ, completion
therefore costs at most N^(O(eta)+o(1)) A^(3/2) Z summed over x,y,
as in (4) there, including the exceptional y. There are
O(Z^2 X Y) tuples.

For g=g' the denominator can now lose primes dividing r. Group
by j=0,1,2 such missing primes. For a fixed tuple the number of
partners is at most N^o(1) Z^j: recover the other primes from
the reduced denominator, choose missing ones, choose d' by
divisibility of the nonzero numerator of g (since d' is prime
to its own amplifier pair), then r' is fixed. For a fixed
m1,m2,d, divisibility by the specified j primes leaves at most
O(1+Y/Z^j)=O(Y/Z^j) choices of s because H>=Z. Thus summing
the degenerate pairs with the bound O(A^2/|d|) gives at most
 N^o(1) A^2 Z^2 Y
in total, with no power loss from missing denominator primes.

The normalized square |T|^2/(AB/H)^2 is consequently bounded by
N^(O(eta)+o(1)) times
 B/(AZ) + (H/Z)(Z sqrt(Y)/(HZ) + Z^2 X Y sqrt(Z) A^(-1/4)/(HZ))
 << B/(AZ) + sqrt(H)/Z^(3/2) + H Z^(3/2) (A/B) A^(-1/4)
up to the same small losses. Indeed the second Cauchy gives
a factor A, and the first gives BV/(AB/H)^2=H/(A^2 Z).
All terms save a fixed power by (1), even after the sum over D
for eta sufficiently small. This proves the assertion.

## 4. Scope of a wide window

For example a=b=.5, h=.06 permits all primes in
[N^.025,N^.04] at once. On the underlying unweighted integers
l comparable to B/H, a single doubled prime block with fixed
positive exponent covers at most O(1/log N) by the prime number
theorem and a union bound. The wide window covers a positive
proportion: for any fixed 0<u<v<b-h, the mean number of distinct
prime divisors in [N^u,N^v] over a fixed doubled interval of l
is log(v/u)+o(1) by Mertens and counting multiples, and each l
has at most (b-h+o(1))/u such divisors. Thus the example covers
at least (.025/.44) log(.04/.025)+o(1) of the underlying integers.
This is not a lower bound on signed contribution or on actual
prime-pair weight. Integers smooth below the window, primes larger
than it and products with a gap across the window remain untreated.

## 5. Supercritical prime products

Let rho=a+b-1>=0. The same signed subset result holds for AB=N^(1+rho)
when, with fixed positive margins,
 z>2rho+t,   3z>h+4rho,   h+(3/2)z+2rho-t<a/4.                 (3)
Here z<h is no longer required. Indeed truncate at |D|<=N^(rho+eta)
using the same Gevrey alias tails. The delta variable ND/(pq)
and its scaled derivatives remain O(N^eta). The primes m,p,q are
all larger than |D|. Also h+z<a/4+t-2rho-z/2<a/4+z/2, so
z<a/2 and h+z<a/2. The real phase variation after multiplication
by D is O(1+|D|/P) rather than O(1+|D|), by using both actual
denominators in section 3, so no new power is lost. The variable
v is still a single class modulo q. The D cost is paid once at the end.

If H<Z, the j=2 missing-prime case in section 3 must use
O(1+Y/Z^2) rather than O(Y/Z^2). For all j the resulting degenerate
pair estimate is O(N^o(1) A^2 Z^2 (Y+Z^2)), so the normalized
square acquires an extra term O(N^o(1)/Z), absorbed by B/(AZ).
The right side of the normalized square bound can therefore be
multiplied by P^2 to allow for summing all D by absolute value,
and the three resulting terms save powers precisely under (3).
As before all small eta losses can be absorbed.

For example a=b=.505, h=.045, rho=.01 is beyond the unconditional
whole-box joint translate range (28h+27rho>1). For this box all
l having a prime divisor in [N^.032,N^.038] together give a power
saving: the worst third left side is .122, strictly below .12625.
The assertion does not extend to aliases having no such divisor.


