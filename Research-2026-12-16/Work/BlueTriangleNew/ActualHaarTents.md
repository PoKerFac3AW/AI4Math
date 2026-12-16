# An averaged Haar identity with exact common-width Goldbach tents

Paper argument under ordinary RH. Use L=log(2X), X large integer,
f=Lambda-1 on positive integers, zero otherwise. E denotes either
normalized counting over the integers in [X/2,X], or over
n=floor(XU/u), U<u<=2U, with
    U>=exp(C L^(2/3)(log L)^(1/3)), C sufficiently large.
Write S(n)=sum_{a,b>=1,a+b<=n} f(a)f(b), zero when n<2,
Y=X exp(-L^(4/5)), and fix 0<eta<5/12. For dyadic integers h set
  p_h(l) = #(0<=i,j<h : i+j=l) / h,
  V_h(n) = sum_{a,b>=1} f(a) f(b) p_h(n-h-a-b).
Thus the maximum of p_h is 1, not 1/h. The support of V_h
as a sum on m=n-a-b has h<=m<=3h-2. In particular V_1(n)
would be the single coefficient at a+b=n-1.

We obtain the positive square identity in mean
   E S(n)^2 = (1/4) sum_{X^(5/12-eta)<h<=Y} E V_h(n)^2
                                  + O_eta(X^2 L^4),                (1)
where all h sums in this note are dyadic. Its high-frequency
omission (lower bound for h) uses the true 19/24 peak test of
ActualWeylPeakTest section 4 and MirrorWeylFourth section 2,
including the references there. Without that input, (1) holds
with every h from 1 through Y. No cross-scale term is assumed
zero on a restricted observation window.

Writing d=a-a', e=b-b', m'=n-a'-b', we also have
 E S(n)^2 =
  (1/2) sum_{X^(5/12-eta)<h<=Y}
      E sum_{a,b,a',b'>=1; d>2X/L, e< -X/L}
        f(a)f(b)f(a')f(b') p_h(m-h) p_h(m'-h)
            + O_eta(X^2 L^4).                                      (2)
Both deficits now belong to the SAME interval [h,3h-2],
not merely a common upper bound; in particular their ratio
is between 1/3 and 3. The near-offset deletion is done only
AFTER obtaining (1); the individual sums in (2) need not be
positive. This is not a pointwise assertion at the sampled n,
and the transverse terms in (2) have not been estimated.

## 1. Finite translation error and the low-frequency remainder

Use the smooth upper taper P=P_1 of ActualTransverse (AT),
t=exp(-1/X), and K=1/(1-t e(-alpha)) as in ActualInnerLayer
(AIL). With e(x)=exp(2pi i x) we have
     S(n)=exp(n/X) int e(n alpha) P(alpha)^2 K(alpha) d alpha
for every integer n<=X, including negative n. By AT (3) its
absolute Fourier cost before the outer exponential is O(X L^3).
For each integer h>=1 let
   B_h(n)=h^(-1) sum_{j=0}^{h-1} S(n-j),
   D_h(n)=B_h(n)-B_h(n-h).
Then B_1=S, 2 B_{2h}(n)=B_h(n)+B_h(n-h), and exactly
 B_h(n)^2-B_{2h}(n)^2
    = D_h(n)^2/4 + (B_h(n)^2-B_h(n-h)^2)/2.                        (3)
The difference of the two length-h cumulative sums shows
D_h(n)=sum_{a,b>=1} f(a)f(b) p_h(n-a-b): for each j in the
average one requires a+b<=n-j and a+b>n-h-j. Hence V_h(n)=D_h(n-h).

First use ordinary center weights supported on [floor(X/2),X]
with supremum plus total variation O(1/X), nonnegative and
extended by zero outside. For either B_h^2 or D_h^2, replacing
n by n-h costs O((h/X) X^2 L^6) in the mean, by the l1 norm of
the translated weight difference and the uniform bound above.
Summing this cost over h<=Y is O(X^2), since sum h<=2Y.
This handles BOTH the last term of (3) and the translation
from D_h to V_h. The shift only moves the argument left, so
no values at n>X were invoked.

For rounded centers, apply ActualRoundedTransfer (1) to the
squares in (3) and V_h^2, with the single BV multiplier
exp(2 floor(X/v)/X), v=u/U. In the Fourier representation
of B_h insert the average of (t e(-alpha))^j for 0<=j<h;
an additional left shift multiplies by (t e(-alpha))^h.
Thus all costs before squaring are O(X L^3) uniformly.
The total transfer error for O(L) such squares is O(X^2)
for large C. The continuum weights on the integers are
X/(n(n+1)) on complete cells with at most two partial endpoints.
They obey the hypotheses just used.

Telescoping (3) therefore leaves only E B_H(n)^2, with H
the first dyadic strictly above Y. On a doubled absolute
frequency T<=X|alpha|<2T, including the innermost interval
for T=1, its extra multiplier costs O(min(1,X/(H T))) by
the geometric formula. By AIL (3) or AT (2)-(3), the squared
L2 integral of the full damped B_H transform on this shell is
     << X^3 log^4(2T) min(1,(X/(H T))^2).
Disjointness of the frequency shells before Parseval, and the
weight bound O(1/X), give
    E B_H^2 << X^2 log^5(2X/H) << X^2 L^4
on ordinary centers, and the same transfer handles the sparse
ones. This includes the zero frequency: Haar details do not
by themselves control an undetermined constant. We have proved
the version of (1) retaining all h<=Y.

## 2. Removal of all short tents as one positive sum

For this section choose instead the exact BMA upper-only
polynomial P0 (BlueMirrorAssembly section 1), still equal
to the required coefficients through X after damping. In
V_h the kernel replacing K is
       K_h(alpha) = z^h (1+z+...+z^(h-1))^2 / h,
       z=t e(-alpha).
At T as above, with r=X/T, the bounds
   |K_h| << min(h,r^2/h),     sum_{h<=M} |K_h|^2 << min(M,r)^2       (4)
hold by the two geometric estimates and summation over dyadic h.
There is no assertion that the kernel vanishes at alpha=0.

Take M=X^(5/12-eta). Use P_B for the two-ended BMA taper.
The replacement P0^2 by P_B^2 in the vector of coefficients
over h<=M costs O(X L^2) in l2(h) uniformly at n: by Minkowski
and (4) the cost is bounded by
     C int |P0^2-P_B^2|/(1/X+|alpha|) d alpha,
which is O(X L^2) by BMA section 1, Cauchy and its lower ramp
estimate. The same argument removes the two outer frequency
ends |alpha|<=L^8/X and |alpha|>=1/L^2, with the harmless
rounding of L to the BMA convention. In the middle it also
removes |P_B|>X^(19/24+epsilon), by the peak test cited above.
Each removal has squared vector cost O(X^2 L^4), so it suffices
to bound the remaining vector, not any mixed term against the
unknown larger tents.

On this remainder use the ordinary mean Parseval bound together
with (4), taking 2 epsilon<eta. Its squared vector mean is
  << X^(-1) X^(19/12+2 epsilon)
               int |P_B|^2 min(M,1/(1/X+|alpha|))^2 d alpha
  << X^(19/12+2 epsilon) M L^3 << X^2,
since BMA gives integral O(X L^3) with one geometric weight.
All estimates on ordinary means are valid for the continuum
comparison weights. Transfer the original V_h squares as in
section 1 (or use the transfer already established there).
The nonnegativity of each mean square and (3) now give (1).

## 3. Short-offset deletion across all tents simultaneously

Here one must NOT sum an O(X^2 L^4) error separately for each h.
In ActualFourOffset (AFO), use K_h in place of K in the definition
of each physical window sum and sum over h in (1). In the notation
of AFO, physical mesh Z, D=X/Z, denote these sums by H_{i,h}.
The point is the single bound
       E sum_{h,i} |H_{i,h}(n)|^2 << X^2 (L^3 + L^5/D).            (5)
For the translated-subtraction remainder in AFO section 1,
(4) pays the entire squared kernel sum with the same majorant
as |K|^2. This works also for the squared L1 costs in quadrature
by taking l2(h) inside the Fourier integral by Minkowski before
AFO's Cauchy argument. For the subtracted terms the factor
A(n-r_i) becomes sum_{b>=1} f(b) p_h(n-r_i-h-b).
Its RMS is O(sqrt X) by summation by parts and ActualSharpWindow
(7), since the tent sequence extended by zero has variation 2
and is supported on nonnegative shifts. Even paying O(L) such
squares changes only L^2 to L^3 in that part of AFO (2).
This proves (5). The terminal width-one hard-edge estimate
in AFO section 3 changes by the same factor O(L), from
O(X^2 L) to O(X^2 L^2).

The bounded-degree Fourier series argument in AFO section 2
now applies after summing over h, since it bounds each mode
pair by the sum of the two squared norms. Over the physical
meshes Z starting at ceil(X/L) and halving, the first term
in (5) costs O(X^2 L^4) and the second term the same by
geometric decay. This pays |d|<=2X/L, subdividing into a fixed
number of short intervals and retaining the exact tent weights.
The support gives |d+e|<=2h-2<X/L for X large. Thus the two
orientations of the remaining d have opposite e, and they are
equal by interchange. This gives precisely the factor 1/2 in (2).

