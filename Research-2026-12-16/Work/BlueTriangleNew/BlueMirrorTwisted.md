# Twisted fourth moments remove the large-f loss of the repeated-frequency sieve

Paper extension of BlueMirrorRepeat, same notation and original
continuous mirror. Fix 0<delta<1/20. Replace (1) there by

 P>=X^delta,      G U^3 <= Y X^(1-delta),
 P X^delta <= Y <= U X^(-delta).                              (1)

The same power-saving conclusion holds. The point is the genuine
factor Y in the second condition. E.g. G~1,U~X^.40,V~X^.75,
Y~X^.30, delta=.04 satisfy (1) but not the predecessor. We use
only elementary estimates on short shifted multiplicative energy,
including shifts chosen by the actual integer center X.

## 1. Interval fourth moments with an arbitrary additive twist

For a primitive character modulo r>1, write
 T_chi=sum_{n in I} chi(n) e(alpha n), |I|<=H, H>=1,
with I any integer interval and alpha any fixed real number. All
parameters and lengths in the note are polynomially bounded in X.
In the fourth norm normalized by 1/phi(r) over primitive characters,
 ||T_chi||_4 << X^o(1) (sqrt(H)+H/sqrt(r)).                    (2)
For alpha=0 one can replace the right side by
 X^o(1) min(sqrt(H),sqrt(r)).
An elementary proof follows. Any interval of length M<=sqrt(r)
has multiplicative energy modulo r at most X^o(1) M^2, even
when shifted. Indeed, write n_i=N+a_i with 1<=a_i<=M. For
(N+a)(N+b)=(N+c)(N+d) mod r, let h=a+b-c-d.
Then k=ab-cd=-N h mod r has O(1) possible integer values per h.
At fixed h,k,c the equation is (a-c)(b-c)=k-c h.
If nonzero the divisor bound suffices. If zero, h!=0 forces
one possible c per h,k with O(M) choices of a,b. When h=k=0
the solutions are diagonal. This proves the assertion, without
any primality assumption on r. Orthogonality (enlarging from
primitive to all characters) proves the sqrt(H) estimate on
short intervals with arbitrary weights of modulus <=1.

For H>sqrt(r), complete the primitive character by its finite
Fourier expansion. The Gauss factor has modulus 1/sqrt(r),
and the weights at frequencies j mod r have absolute value
 << min(H,1/||alpha-j/r||).
Within circular index distance <=1 from r alpha this contributes
O(H/sqrt(r)) in fourth norm. On dyadic distances M>=1 the
weight is O(r/M). For M<=sqrt(r) apply the short estimate on
O(1) intervals of length O(M); for M>sqrt(r) split into pieces
of length <=sqrt(r) and add the fourth norms, giving
O(M/r^.25) before the weight and Gauss factor. Summing
 r^(.5) M^(-.5) for r/H<=M<=sqrt(r)
and r^.25 for larger dyadic M costs O(sqrt(H) log(2r)).
For M<r/H use H sqrt(M/r), also sufficient. At alpha=0 reduce
the original interval modulo r by complete periods to handle
H>=r (a primitive character modulo r>1 has zero period sum).
The bound for sqrt(r)<H<r is already O(sqrt(H) X^o(1)).
This proves (2).

## 2. An improved coefficient norm

At fixed g,s,f,d,h use (4) of BlueMirrorRepeat, with
Z=U/(dh), B=C s f J/h. Denote that quadratic norm squared by E.
All sharp interval restrictions and smooth factors there are
allowed: at fixed z the a weight apart from coprimality and
the phase has sup plus variation L^O(1), by the derivative
condition on W at alpha~a/(gu) and the fixed t translation.
Finite Abel summation applies in each fourth norm or pointwise
for the principal character. The y restriction is an interval
after removing the common mixed taper. We prove

 E << X^o(1) Z Y B (1+Y/Z)(1+f d/P).                          (3)

We can assume g,u squarefree and coprime (retain those index tests
from the original coefficient), hence (s,z)=1. Split y by
b=(y,s), writing y=b y0. Then y0 is a unit modulo R=(s/b)z,
since (y,z)=1, and a is a unit there too. The class of ay mod
sz is precisely determined by a y0 mod R and the fixed b.
The y0 length is <=B/b=:B0. Only nonempty ranges matter.
By group character orthogonality the contribution for each z,b
is exactly 1/phi(R) times the sum over all characters modulo R
of the squared moduli of the product of the two character sums,
over a (twist X/(g d h z)) and y0 (untwisted). This step uses
no assumption of independent residues.

Separate the nonprincipal characters by conductor r|R, r>1.
The lifted primitive character may be used by excluding primes
of R/r and, on the a side, those of g d h z not already excluded.
Expand the exclusions by divisors, costing X^o(1). Each resulting
interval in multiples of an integer coprime to r has merely a
shorter length and a changed common twist, allowed by (2).
Cauchy and (2) bound the contribution of this conductor by
 X^o(1) (r/R) (Y+Y^2/r) min(B0,r)
 <= X^o(1) Y B0 (1+Y/R).
There are X^o(1) conductors and choices of b, and R>=z.

For the principal character, bound the y0 sum trivially by B0.
Write A_z for the weighted a sum with (a,g d h z)=1. We claim
 sum_{z~Z} |A_z|^2 << X^o(1) (Z Y+Y^2).                       (4)
To see this expand the gcd test by divisors l=l0 l1 with
l0|g d h and l1|z. Cauchy loses a divisor factor. On putting
z=l1 n the corresponding geometric sum after Abel is at most
 C L^C min(Y/(l0 l1), 1/||X/(R0 n)||),
 R0=g d h/l0, n~Z/l1.
Only l0 l1<=2Y contribute. For a dyadic threshold H>=1 up
to O(Y/(l0 l1)), the number of n with ||X/(R0 n)||<=1/H is
 << X^o(1) (1+Z/(l1 H)).
Indeed an integer product n j is within O(Z/(l1 H)) of X/R0,
so count possible integers and use the divisor bound. They are
positive for large X since X/(R0 n)>=X/(gu)>>sqrt(X/L);
one may for H=1 also just count n. Sum the squared thresholds
dyadically and then l1 by convergence of sum 1/l1^2, costing
only divisor factors in l0. This proves (4). We have extended
to all n after imposing the progression, not assumed any
distribution of the eligible z. The principal cost is at most
 X^o(1) B0^2/(s Z/b) * (Z Y+Y^2)
 << X^o(1) Z Y B (1+Y/Z) (f d/P),
using B/(s Z)=C f d/P. This proves (3).

## 3. Summation and compatibility with the large-index argument

One cannot simply sum the factor 1+Y/Z in (3) in the length
term of the large sieve. Instead use (3) only for the spacing
term there, proving the saving in the length term by the older
argument. Here are details to ensure both estimates apply to
the same sums.

For fixed s,f,d,h in the ungrouped sieve the spacing contribution
to the normalized estimate (3) of BlueMirrorRepeat now costs
 X^o(1) sqrt(P/Y) U/sqrt(V) * 1/(f d^2 h^2)
                  * (1+sqrt(Y d h/U)) (1+sqrt(f d/P)).        (5)
This sums to O(X^o(1) sqrt(P/Y) U/sqrt(V)), since f<<P L^3
and Y<=U: the worst d,h powers are d^(-1), h^(-3/2), and the
f^(-1/2) sum is compensated by P^(-1/2). The last bound is
O(X^(-delta/2+o(1))) by G U^3 <= Y X^(1-delta).

For large d or h the grouping of BlueMirrorRepeat would not
justify using (5) for the grouped norm directly. Instead partition
the indices at the natural crossover
                   s f U^2/(V d h^2) = 1.
On the side >=1 use only the ungrouped estimate (5), which
pays both sieve terms there. On the side <1 the old bound (3)
of BlueMirrorRepeat costs at most twice its length part. The
large s, large h, large d, and small-index arguments of that
note apply unchanged on this side: the crossover restricts
the grouped index to an interval, and its dyadic endpoints
alter the bound by only an absolute factor. In particular
the edge error in the large d argument still saves a power
because Fw>>X/(G U^2 L^3) and G U^2 <= X^(1-2 delta).
Alternatively (3) here pays both parts for small d,h.
This establishes the announced extension with the same
normalization, summing s over divisors of g. No claim is made
for comparably sized P and Y, or for GU^3 substantially larger
than X Y.
