# Entire sharp triangle on the non-conjugate mirror cluster grid

Paper argument under ordinary RH. Companion to BlueMirrorG, not a claim
that deep-large D or the whole small/large cross term is bounded.
The choice X=N gives a continuous circle; no l!=0 Poisson terms.
The following uses an end taper different from FixedRationalClusters
and explicitly accounts for the wider resonant strip.

Notation: N=X large integer, L=ceil(log(2X)), Y=floor(X/L^2),
R=3X, t=exp(-1/X), f(n)=Lambda(n)-1 on positive integers, zero
elsewhere. Take the discrete additive convolution
  chi(n)= (1_[Y,infty) * U_floor(Y/4) * U_floor(Y/(8L))^(*L))(n)
         -(1_[X+1,infty) * U_floor(X/4) * U_floor(X/(8L))^(*L))(n),
where U_h is uniform on 0,...,h-1. Then 0<=chi<=1, chi=1 on
[2Y,X], support in [Y,2X], and ||Delta chi||_infty <<1/Y,
||Delta chi||_1<=2. Put K(alpha)=sum_n chi(n)t^n e(-n alpha),
P(alpha)=sum_n f(n)chi(n)t^n e(-n alpha).
Use W(alpha)=w(alpha)/(1-t e(-alpha)), where the real smooth w
has support L^8/X < alpha < 1/L^2 and equals one from 2L^8/X
through 1/(2L^2), derivatives O_j(alpha^-j) on the positive axis.
Set b_q as in FixedRationalClusters, z=a/q, and let
  Zq(alpha)= b_q sum_{0<a<q,(a,q)=1} K(alpha-z)
                  theta((X/L^3)(alpha-z))
with theta as in BlueMirrorG. Put Q=sqrt(X L), small q meaning
2<=q<=Q, and large q meaning Q<q<=3X.

Then, integrating on 0<alpha<1/2, the original inclusive triangle is

 S(N) = 2 exp(1) Re int W(alpha) e(N alpha)
   [ 2 sum_(q small,q' large) Zq(alpha) Zq'(alpha)
      + sum_(q,q' large,q!=q',lcm(q,q')>X) Zq(alpha) Zq'(alpha) ] d alpha
      + O(X L^2).                                                   (1)

No term in the square is conjugated. In particular a relative
positive-energy estimate for the large part does NOT follow from (1).

## 1. The lower cutoff, and the two ends of the frequency range

For a sequence a define D_h a(i)=sum_{s=0}^{h-1}a(i-s), and
  J_X(a) = int_{-1/2}^{1/2} |P_a(alpha)|^2/(1/X+|alpha|) d alpha
where P_a is its ordinary discrete Fourier transform. Equivalently
up to constants J_X(a) is sum_h ||D_h a||_2^2/h over dyadic h<=X:
apply Parseval and the two elementary geometric bounds, choosing h
comparable with min(X,1/(2|alpha|)) for the lower estimate.

Under RH, for a smooth end taper u supported on nonnegative n<=C Z,
with |u|<<1, |Delta u|<<1/Z, and f as above, we have
  ||D_h (u f)||_2^2 << Z h (1+log(Z/h))^2,  1<=h<=Z,            (2)
  ||D_h (u f)||_2^2 << Z h,                 h>=Z.
For the first, Abel summation expresses D_h as an endpoint multiplier
on D_h f plus terms Delta u(i-s+1) D_s f(i), 1<=s<h.
On relevant indices use the verified RH_all_D (lane5/GlobalAdd)
on nonnegative left endpoints and discrete Cramer for the O(s)
prefix indices. Thus ||D_s f||_2 on these indices is
O(sqrt(Z s)(1+log(Z/s))), and (2) follows by Minkowski and the
convergent sum/integral at zero. Define u smoothly also just left of
zero if needed (f=0 there). For h>=Z use f=Delta E, E=psi-id
extended by zero to negative arguments. Discrete Cramer bounds the
l2 norm of uE by O(Z); the l1 norm of (Delta u)E(.-1) is O(sqrt Z).
Hence D_h(uf) is a translated difference of uE plus a convolution
of that l1 error with an interval of length h, giving O(sqrt(Zh)).
No pointwise psi assumption occurs.

Take u_X(n)=t^n times one minus the upper ramp of chi on n>=0,
and u_Y(n)=t^n times one minus the lower ramp on n>=0. These
satisfy (2) at scales X and Y and P=P_(u_X f)-P_(u_Y f) identically.

It follows that J_X(u_X f)<< X L^3, J_X(u_Y f)<< Y L^3.
The second estimate uses only O(log(X/Y)) extra lengths above Y.
For any finite sequence g supported on nonnegative integers,
the weighted square with multiplier e(N alpha)/(1-t e(-alpha))
extracts sum_{a+b<=N} g(a)g(b)t^(N-a-b) exactly. Its modulus is
dominated by a constant times J_X(g). Thus replacing u_X f by
chi t^n f costs at most O(sqrt(XY) L^3)=O(X L^2) by Cauchy,
including the small-small part. The factor exp(1) restores t^-N.

For |alpha|<=2 L^8/X the same kernel majorant needs only dyadic
h>>X/L^8; (2) for u_X gives O(X(1+log L)^3) and the entire
u_Y budget is sufficient. For |alpha|>=1/(2L^2) use only h<<L^2.
On u_X or u_Y the centered window has squared norm
O(Xh(L+h)), by bounding pointwise by the nonnegative Lambda
window plus h, then using the shifted-prime upper sieve. To avoid
a uniformity issue at small integers: sum all shifted pairs with
n>=sqrt X over dyadic n bins up to 2X, invoking the verified
BlueShiftSieve.average for h<=C L^2 and all sufficiently large
bins. For n<sqrt X the crude O(sqrt X h L^2) for the sum over
shifts is smaller than Xh. The remaining h factor counts translations.
The diagonal costs O(X h L). Hence the high-frequency contribution
is O(X L^2). This proves that exactly the stated smooth middle
weight is admissible.

## 2. The larger band and the lcm estimate

For ||alpha||>=2^20 L^3/X the kernel K is O(X^-9).
Indeed multiply by 1-t e(-alpha) and difference the two increasing
ramps, each giving a translate of a product of the indicated box
transforms with weights t^n. A box of length H has weighted transform
<=min(1,C/(H||alpha||)), so the L short boxes suffice. Always
|K(alpha)|<<X/(1+X||alpha||) by bounded total variation.
All fixed derivatives in the variable X alpha are O_j(X).
The exact finite Ramanujan expansion of Lambda-1, valid on n>1
through 3X, therefore gives P=sum Zq+O(X^-7) on the middle support.
The b_1-1 term is negligible because X alpha>L^8.

For q<=Q the small-small square costs O(X L^2). Indeed, on the
middle support domination needs only h<<X/L^8. The Abel argument
of FixedRationalClusters section 3 applies with |Delta(chi t^n)|<<1/Y
since h/Y=O(1); all the earlier large-sieve and dyadic sums are
unchanged. For a single q>Q use the same proof but the spacing of
distinct a/q is >=1/q, so the large-sieve factor is O(X+q)=O(X).
The loss for this q summed over h is therefore
O(X |b_q|^2 q log(2q)), summable to O(X L^2) over q<=3X.
In these estimates restoring the tails cut by theta and removing
them again costs O(X^-7) pointwise after summing all q, so pair
restrictions on distinct q do not disturb the argument.

For q<q' both large and D<=X, use BlueMirrorG with the following
explicit changes. There is only the zero Poisson mode because our
integral is continuous. The width bound becomes |k|<<L^3 D/X and
D>>X/L^3. All ordinary BV and reciprocal-sum estimates have room
for any fixed powers of L; in particular in (C) replace O(L)
support and variation factors by O(L^3), and in (E) the upper
bound on F becomes U^3 times a fixed power of L as before.
For the BV companion estimates, replace the O(L) number of r
indices by integral length O(L^3) in the variable r=X alpha;
nothing in the progression estimate depends on r. In the small-G
and small-V absolute exceptions, use
 int_{|y|<=C L^3} |K(y/X) K((y+s)/X)| dy
    << X^2 log(2+L)/(1+|s|)  for |s|<<L^3.
This follows by dividing at the larger distance and integrating
(1+|y|)^(-1). Hence the k-factor in (B) is replaced by
O(log(2+L)/|k|), summing to O(log^2(2+L)). The sum of GUV over
admissible G with D<=X is O(X), so this still fits the margin in
the exceptional boxes. These estimates prove (1).

A remaining warning: bounding the mixed term by unstructured Cauchy
against the complete RH O(X L^3) energy gives O(X L^(5/2)), not
the desired O(X L^2). The mixed term must not be silently discarded.

