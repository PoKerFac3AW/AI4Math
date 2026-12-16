# Short physical coprime input in both directions

Paper result, ordinary RH. No *spectral* remainder is inserted
inside the inverse. Write L=log(2X) and H as in BlueReverseCoprime
with C sufficiently large. For 1<=Y<=X and any positive integers
a,b the actual sharp triangles of that note satisfy, for each A>0,

 |sum_{k>=H} mu(k) S_ab(Y/k)| <<_A Y L^-A / sqrt(ab),            (1)

with C chosen for A. The sum may be further restricted to an
interval. Consequently define the doubly short physical model

  G*_ab(Y)=sum_{k<H} mu(k) sum_{u,v<=L^200} C(u,v) S_{au,bv}(Y/k),

where C(u,v) is the coefficient of SharpMirrorSignedFold section 2
(same as C in BlueReverseCoprime, not the constant defining H).
Then

  S(X)=sum_{d<H} sum_{a,b<=L^200} B(a,b) G*_ab(X/d) + O(X).        (2)

In particular the sufficient criterion of BlueReverseCoprime may
be imposed on the *short* signed physical formula G* itself.
Its exact finite endpoint counts are mandatory; replacing each
by an estimate to within O(Y L^2) does not suffice.

## 1. Physical cancellation on long divisor bins

Take k~K>=H in any subinterval, Z=Y/K and assume Z>=a+b
(otherwise the block vanishes). We show a bound
 O_A(Y L^(-A-2)/sqrt(ab)) per block. Fix M=A+20.
When Z<=L^(10M) use partial summation with the RH Mertens bound
O(K^.75) for all prefixes of the bin, and variation including
endpoints at most
 sum_{m<=Z/a,n<=Z/b}|f(m)f(n)| << Z^2/(ab)
by Chebyshev. This suffices since K>=H.

For larger Z use R=Y/k and the exact common coefficient extraction
of BlueReverseCoprime section 1 at scale Z:
  S_ab(R)=int H_R(alpha) P_a(alpha) P_b(alpha)
                    /(1-exp(-1/Z)e(-alpha)) d alpha,
  H_R(alpha)=exp(floor(R)/Z)e(alpha floor(R)).
Here P_a sums f(n) times exp(-a n/Z) times the upper taper at Z/a
and phase e(-a n alpha); similarly for b. Thus the absolute norm
after dropping H_R is O(Z L^3/sqrt(ab)). We prove
  sup_{|alpha|<=1/2} K^-1 |sum mu(k) H_R(alpha)| << L^-M.         (3)

For the unrounded expression with frequency beta and
T=Z|beta|<=L^(10M), partial summation and Mertens give
 O(K^(-1/4)(1+T)), smaller than L^(-2M).
For L^(10M)<=T<=2 Z L^(8M), use (2) of BlueCoprimeRegulator
on parameter Q=K T. For explicit dependency, in the Type I
term the normalized saving is
  O(L^2 [exp(-c (log K)^3/(log Q)^2)+1/T])
with log Q bounded by 2L for X large. In Type II, Suzuki
Lemma 5 gives after the two dyadic subdivisions and divisor losses
  O(L^6 [(log Q)^(-D)+T^(-1/2)]).
Here log Q>=log K>=L^.6, and the long factors exceed K^.19.
Take D=10M, then C large enough for both inequalities.
The resulting bound is O(L^(-2M)), including the weight exp(R/Z)
by partial summation.

To restore rounding, use the periodic correction of
BlueReverseCoprime section 2 with radius L^(-4M) and Fourier
cutoff L^(8M). Its exceptional set is bounded in absolute count
divided by K by O(L^(-3M)) using the UNWEIGHTED Suzuki Lemma 3
for every nonzero majorant frequency j, since Z|j|>=L^(10M).
The smooth majorant has uniformly bounded sum of absolute
coefficients and tail O(L^(-4M)) by four derivatives. The smoothed
correction itself has coefficient sum O_M(log L) up to the cutoff
and the same tail bound there. Apply the preceding weighted
estimates at beta=j+alpha. This proves (3) including exact
integer values of R. Summation over bins proves (1).

## 2. Truncating both sides of the bridge

In G_ab of BlueReverseCoprime first cut k at H by (1) with A=10,
summed using the finite norm sum |C(u,v)|/(uv)^.46. Cut the u,v
ranges next: by |S_{au,bv}(Y/k)| << Y L^3/(k sqrt(abuv)),
the cost is at most
   O(Y L^3 (1+log H) L^-8 /sqrt(ab)).
The replacement inside the short d sum costs O(X) by the analogous
B norm and one more factor 1+log H. Now use BlueReverseModulus.
The result only inverts the masks; it does not bound the short
physical inputs pointwise. In particular k=d=1 remains.

