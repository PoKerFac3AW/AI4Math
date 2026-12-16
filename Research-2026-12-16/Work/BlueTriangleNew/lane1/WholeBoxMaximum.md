# Whole-block maxima for the true triangle and every sharp low-pass

Paper theorem under ordinary RH. Write X=2^k, N=3X,
E_X(t)=sum_{m>=1}(Lambda(m)-1) eta(m/N) e(mt)
with the common smooth extension in AdaptiveSpectralPeak.md. Define
  W_k = 1 + (1/X) integral_{1/X<=|t|<=1/2} |E_X(t)|^2 / |t| dt.
For every sufficiently large L, over integral L<=k<=2L, one has
  sum_k W_k << L^3.                                                   (1)
In particular this is an estimate of an **absolute** majorant, after
removing the principal-value center, and simultaneous over all masks.
For the actual sharp low-pass including its half term,
  sum_k sup_{X/2<=n<=5X/2, 2<=R<=X}
        |L_R(n)|/(X (1+log X)^2) << L,                                (2)
and the same estimate holds for the actual centered triangle A(n) at
all integer n in these intervals. The supremum in (2) can even use real n.
For each B>=1 at most O(L/B) entire dyadic boxes can contain **any** n,R
exceeding B times the budget. This differs from a count of exceptional
integers or grid cells. It does not rule out a single exceptional box.

## 1. An ordinate polynomial on translated intervals
For V dyadic, 2<=V<=6*2^(2L), write
  P(u,w)=sum_{1<=g<=100V} eta(g/(2 pi V u))
              exp(i g - i g log(g/(2 pi))) exp(i g w),    1<=u<=2,
where g are positive zero ordinates with multiplicity. For any interval
I of length O(L),
  integral_I sup_{1<=u<=2}|P(u,w)|^2 dw << L V log(2V).                 (3)
Indeed the coefficients and their u derivatives are uniformly bounded.
For fixed u, majorize I smoothly at scale L; its Fourier kernel costs
O(L(1+L|g-g'|)^(-2)). Bin ordinates on intervals of width 1/(20L).
The sum of squared occupancies is O(V log(2V)) by Montgomery's proved
close-pair estimate for Z=100V, since 1/(20L)<=1/log Z; see
OddLogRMS.md (3) and Montgomery, Corollary 1 formula (6),
https://public.websites.umich.edu/hlm/paircor1.pdf .
Bounded V uses just a finite count. Summing the decaying inter-bin
kernel by Cauchy gives the claimed integral bound for P and separately
for its u derivative. Integrating u and applying the elementary
one-dimensional Sobolev inequality on [1,2] proves (3). This does not
use a large-frequency asymptotic for Montgomery's form factor.

## 2. First saddle only, before the signed convolution
Use y=N t>0. For each fixed V consider just k with 2V<=N/8. On
V<=y<=2V, the first-saddle formula in AdditiveSaddle.md §2 gives
  E_X(y/N) = -sqrt(N/y) exp(i pi/4) P(y/V,log(y/N))
               + O(sqrt(N/V) log^2(2V)).                             (4)
No pair saddle is used. To clarify the range, the derivation there
requires only t<1/4 and sqrt(N/V)>=1 for this first formula: with a
smooth cutoff at m<=4, pole minus unweighted sum and trivial zeros cost
O(1) by Poisson and the explicit formula. The phase derivative outside
|gamma|<=100V is separated since 2 pi y m/N<=8 pi V on the support,
and repeated integration by parts gives O(sqrt(N) log(2V)/V).
After removal of the cutoff at bounded m at total O(1), negative
ordinates -g give the displayed stationary term with error
O(sqrt(N/y)/g) each, and the positive ones are nonstationary; see
the uniform z-integral in that proof. Unit counts sum the errors to
(4). In particular the restriction V<=N/log^2 N needed for choosing
a final low-pass cutoff there is not needed for (4).

For fixed V the intervals w=log(y/N), V<=y<=2V, as k varies have
disjoint interiors (N doubles), in an interval of length O(L).
Combining (3),(4), and dw=dy/y gives
  sum_{k: 2V<=N/8} (1/X) integral_V^{2V} |E_X(y/N)|^2 dy/y
      << L log(2V) + L log^4(2V)/V.                                  (5)
All k sums are restricted to L<=k<=2L. In particular restricting to
V<=U in (5) and summing costs O(L log^2(2U)) for any U>=2. This covers
the real zero arc, including every subinterval, without assuming that
individual zero phases are equidistributed at a fixed X.

Sum now over all V. The first term gives O(L^3), the second O(L).
The uncovered upper frequencies have |t|>=1/16, hence cost O(L) per
box by full Parseval. Negative frequencies have equal energy; the lower
shells start at y=2<3=N/X. This proves (1).

## 3. Common pointwise comparison
The small-frequency bounds from AdditiveSaddle.md §1, valid with the
fixed constant 3 in |t|<=3/N by the same smooth explicit formula, give
E_X(t)<<sqrt(X), E_X'(t)<<X^(3/2). Thus E_X(0)^2=O(X), and subtracting
the constant numerator in the singular part of 1/(1-e(t)) bounds the
symmetric principal-value center by O(X) uniformly for |n|<=5X/2.
Outside this center every bounded multiplier of modulus <=1 costs
O(X W_k), even if chosen separately at each n. This proves (2) and,
by the full-weight boundary identity in AdditiveSaddle.md §1 at R=2,
the same bound for A(n), since n<=5X/2<N.

For the actual adaptive grid it follows that for J>=1 and c>0, among
L<=k<=2L only O(L/(cJ)) boxes can contain **any** admissible j>=J and
any center m with |L_{R_j}(m)|>=c j X (1+log X)^2. For any function
J(L) tending to infinity one can even take c=J(L)^(-1/2) here and get
a vanishing ratio outside o(L) boxes. This is a statement on the
logarithmic scale of the boxes. Unbounded peaks on a sparse sequence
of boxes would still violate the target and have not been excluded.
