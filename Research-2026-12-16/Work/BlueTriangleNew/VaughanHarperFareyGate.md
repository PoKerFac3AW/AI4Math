# Farey gate for the entire small/large cross and all nonempty heights

This supplement strengthens VaughanHarperAnyGcdWide (Wide).
Ordinary RH, same original signed shell. Fix 1/2<theta<3/4.
The two independent sharp windows may now be ANY intervals in

        2<=q<=T^theta,       sqrt(X L)<q'<=T^theta.               (G)

They can be interchanged. There is NO extra lower bound on T
beyond nonemptiness, which implies T>X^(1/(2theta))>X^(2/3).
Then Wide (1), (2) and section 5 remain valid, including the
sum of absolute individual integrated terms. In particular for
two FULL exponent windows (G) and any fixed A, all exact-gcd
integrals with g>=exp(K1 J^2/log J) taken in absolute value
after integration sum to O_A(X L^-A) if K1 is large enough.
This also holds imposing hard lcm bounds or relative ordering,
as detailed below. Equivalently the contribution from exact
gcd >1 supported on numbers with a prime >L^C alone can be
discarded to this precision for C sufficiently large.
This does not discard small smooth common divisors.

## 1. The initial gate precedes all smoothing and completion

Take arbitrary coefficients |lambda(D)|<=tau(D) on the
common-divisor projections with Pmax(D)>L^C. Write D=m p
as in Wide, p its largest prime, P<=p<2P. We no longer need
the restriction D<X^b. Partition the ORIGINAL q and q' into
doubled windows of lower endpoints Q,Q', intersected with their
actual sharp cuts. There are O(L^2) window pairs. Before
replacing b_q, extending a prime weight, or deleting theta,
test at fixed m,P,Q,Q' whether

                  Q Q' >= X m P / L^5.                            (3)

If (3) fails then distinct reduced fractions at these two
denominators have spacing >=D/(q q')>L^5/(4X), because D
divides both denominators. The two original theta cutoffs
of radius O(L^3/X) cannot overlap. Only q=q' is possible.

All such equal-denominator contributions combined are negligible
by VaughanHarperAntiSpokes (VAS). Indeed sum lambda(D) over
the discarded D|q; the resulting diagonal coefficient has
modulus at most tau(q)^2 and is supported at q>sqrt(X L).
This includes every bin-specific deletion, since at fixed q
there is just one bin on each side. Force equality by averaging
q^(iu) q'^(-iu) over [-U,U] and taking U to infinity in the
finite sum. Apply VAS with g>=sqrt(X L) and the diagonal
coefficient on the first mask, absorbing X^o(1). The bound is
  X^(1+o(1)) (X/T)/sqrt(X L) << X^(5/6+o(1)).
No appeal to a diagonal estimate at a small denominator occurs.

In the retained bins, (3) and Q,Q'<=T^theta imply
 Q,Q' >= X m P/(T^theta L^5) >= X^(1-theta) m P/L^5,            (4)
 m P <= T^(2theta)/X * L^5 <= T^(2theta-1) L^5.
Thus every q/D, q'/D is at least X^.24 for large X. This last
property only concerns the active bins and is why smoothing
the endpoints on the small side is now valid.

## 2. Moment with the true denominator sizes

Apply Wide section 1 separately for each P,Q,Q' on the active m.
There are O(L^3) triples, paid before choosing B and C. In the
edge sum there replace D/R for the endpoint of the original
interval by O(D/Q) or O(D/Q') respectively: by (4) these are
O(X^(-.24)), so the same estimate with exponent -.2 holds.
Also m p<=2 T^(2theta-1) L^5<X^.51, yielding power-saving
interpolation errors. Every r after Fourier separation belongs
to [Q/(3P),3Q/P] on the first side or the analogous range with
Q' on the other. All exceed 1 and have the necessary fixed
length slack. The replacements including p|r require no change.

Put Y=X/P as in Wide. For the first side the two contributions
to the supremum divided by sqrt(Y/m), apart from log powers,
are now bounded respectively by
   sqrt(m P X)/Q  <= L^5 Q'/sqrt(m P X)
                    <= L^5 T^(theta-1/2)/sqrt(P),
   Q/sqrt(m P X)  <= T^(theta-1/2)/sqrt(P).
The first inequality is exactly (3); the same estimates hold
with Q,Q' interchanged. This is the reason one can keep small
denominators even though a single-side estimate would fail.
The squared-mean norm still has size O(L^O_B(1) Y/m).

Choose fixed 2theta-1<c<1/2, eta>0 so 2theta-1<c-4eta,
and x=log P/log T. Then x<=2theta-1+o(1) by (4), so
k=floor(c log T/log(2P))>=1. The prime moment proof works
even for k=1. Both relative suprema are bounded by
  L^O_B(1) T^((c-x)/2-2eta),
and k log P/log T >= c-x-eta uniformly for P>=L^C.
Thus the same Holder argument gives the factor P^(-eta)
after restoring the coefficients and the harmonic m sum,
uniformly for each triple P,Q,Q'. This proves Wide (1)
for (G), with no height condition beyond nonemptiness.
For the smooth residual in Wide sections 4-5 only D<=X^.51
need be considered by (4), or use VAS for all larger D.
The VHW unweighted reciprocal-phi sum per D is unchanged
on a doubled interval or an entire band, even for q<D (where
there are no terms). This proves the other assertions.

## 3. Pair cuts and exact gcd coefficients

All these bounds hold uniformly under independent multiplicative
twists q^(iu),q'^(iv) with arbitrary real u,v. In the proof
smooth only the unmodulated interval. Write q^(iu)=p^(iu) r^(iu);
the first character enters the prime kernel coefficient, the
second the r coefficient. No such factor is differentiated.
The same applies to real parts O(1/L) in the exponents, since
all factors are polynomially bounded in X. Weighted absolute
integrals over the projections are therefore uniform under
these twists.

By finite inversion, an arbitrary |f(g)|<=1 supported on
g>=Dwide=exp(K1 J^2/log J) has divisor coefficients bounded by
tau(D) vanishing for D<Dwide. If instead f is supported on g
with a prime >L^C then its divisor coefficients vanish unless D
has such a prime. Thus the same arbitrarily large log saving
holds in either case. Impose hard interval cuts on q q'/g
by half-integer truncated Perron as in VAS section 2, and
ordering by q<=q' iff q/(q'+1/2)<1 (here a character of
q'+1/2 is NOT used). More precisely, replace this last
comparison on integers <=X by q/q'<1+1/(2X), whose relative
gap is at least a constant times 1/X. This uses only the
two ordinary multiplicative twists. For the lcm comparison
the relative gap is bounded below by a constant times X^-2.
Use height X^40 in each case; the errors are negligible by
trivial polynomial bounds. The g character from the lcm test
is absorbed in f before inversion. Each fixed comparison costs
O(L), paid by first increasing the requested saving in Wide (1)
or section 5. Choose f with phases after integrating to obtain
the absolute exact-g costs. This extra-cut conclusion is stated
for those two arbitrarily-log-saving results, not by spending
a log factor in the smaller threshold Dstar of Wide (2).
