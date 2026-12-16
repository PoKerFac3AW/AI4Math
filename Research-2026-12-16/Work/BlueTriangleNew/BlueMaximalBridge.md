# Genuine zero windows to a common sharp dyadic majorant

## Precisely formalized

With ordinary RH, a zeta zero enumeration Z and fixed finite sets s_t of
its indices in 2^t <= Im rho <= 2^(t+1), multiplicities included, put

    D_jt = int_[j log 2-2,j log 2+2] |sum_(i s_t) e^(i gamma_i y)|^2 dy,
    e_j  = sum_(0<=t<=j) D_jt / 2^t.

BlueDyadicAverage.rh_pack gives sum_(j=0)^J D_jt << J 2^t log(2^t)
for 2^t>=exp 8 and J>=log(2^t). This uses BlueRHMicroPairs and the
Gaussian average of BlueMicroAverage, not a conjectural correlation law.
BlueDyadicCubic.cubic includes low heights by bounded finite cardinality;
BlueNormalizedWindows.normalized gives sum_(j=0)^J e_j/(j+1)^2 << J.
These bounds hold for arbitrary fixed subsets; the low-height constant
can depend on the chosen enumeration and the first 12 sets.

For k>=1, 2^(k-1)<N<=2^k define z(a)=Lambda(a)-1 and
V_m(i) = sum_(1<=a<=i, i<a+2^m) z(a), with 0<=i<=N. Put w(m,n)=(3/4)^|m-n|.
With an absolute positive D specify the matrix, not chosen by optimization:

    A_jn^2 = D 2^j ( D_{j,j-n}/2^(j-n) + 1 + 1_{n=0}(j+1)^2 ),  0<=n<=j,
    A_jn = 0 for n>j; all entries nonnegative.

Remaining analytic input Physical(s,gamma,D) FOR EVERY k,N,m with 0<=m<=k:

    sum_(i=0)^N V_m(i)^2 / 2^m <= sum_(j=0)^k (sum_(n=0)^k w(m,n) A_jn)^2.

This is only proposed for the full positive shells (2^t,2^(t+1)].
It need not hold for arbitrary subsets, notably the empty family.
The implication in the Lean theorem explicitly requires this input.

BlueExplicitMatrix.row_energy estimates the row sum of squares by
2D 2^j(e_j+(j+1)^2). BlueMaximalBridge.bound_matrix combines this
with BluePair.schur and BlueCenteredPhysical.bound (inclusive a+b=N).
BlueMaximalBridge.fee_sum uses the recurrence for
Q_k=sum_(j=0)^k 2^(j-k)(e_j+(j+1)^2)/(k+1)^2:
Q_(k+1)<=Q_k/2 + e_(k+1)/(k+2)^2 + 1. BlueMaximalEnvelope.envelope
and BlueExplicitMatrix.maximal yield a single R_k>=0 independent of N
with |S(N)|/(Nk^2)<=R_k throughout that block and sum_(k=0)^J R_k << J.
This is a conditional mean of maxima, NOT a uniform bound on each R_k.

## How the remaining input arises (paper, not Lean)

Use DyadicPairTriangle.md sections 3 4 with X=2^j, h=2^m, T=2^(j-n).
In the explicit formula identify the shell derivative by x=X exp(v);
its L^2 norm on [X/2,2X] is <=sqrt D_jt. For an antiderivative, localize
1/(1/2+igamma) smoothly to the shell. The convolution from |v|<=2 uses
Young's inequality; the complement has fixed separation and rapidly
decaying multiplier transform. Thus the two endpoint bound and
derivative bound combined give for h<=X/2 a normalized shell norm
<<sqrt X 2^(-|m-n|/2)(sqrt (D_jt/T)+1/sqrt T). Here 1/sqrt T<=1.
The smooth remainder fits n=j, and t>j use the trivial unit-count
D_jt<<2^t(t+1)^2 and geometric summation, giving <<sqrt X 2^(-m/2)(j+1)
at n=0. For h>=X the full integral int_[0,2X]|psi(x)-x|^2dx<<X^2
gives <<X/sqrt h, which fits n=j. The prefix i<h adds the fractional
part because V_m(i)=psi(x)-x+{x} a.e. on [i,i+1); for i>=h the two
fractional parts cancel. i=0 vanishes, truncate at i<=N, and absorb
X=1,2 into D. The Euclidean combination in the displayed row absorbs
the sum of three nonnegative entries up to sqrt 3, and 2^(-1/2)<3/4.
One must still formalize these estimates, including their uniform
constants; the Lean proof does not claim this was done.

## Short windows only: recovering the prefix without a separate Cramer assumption

Let err(i)=psi(i)-i, X=2^j, h=2^m,
B(h,j)=sum_{X<=i<2X} (err(i)-err(max(i-h,0)))^2,
P(r)=sum_{0<=i<r} err(i)^2, F_j=P(2X)/X^2,
short_j=sum_{m<j} B(2^m,j)/(2^m X).

BlueExactWindow gives the exact fractional-part identity, including
i=0. BlueCellAccounting gives the prefix and block bookkeeping, in
particular B(h,j)<=4P(2X) for all h. Thus m>=j costs <=8 F_j in total.
For d=X/2 (j>=1), 2d<=R<=4d, the inequality
    (a+b)^2 <= 9 a^2 + (9/8) b^2
with a=err(i)-err(i-d), b=err(i-d) yields
    P(R) <= P(2d)+9 B(d,j)+(9/8) P(R-d).
Apply first at 3d, then 4d, deliberately accepting overlap:
    P(4d) <= (7/2) P(2d) + 20 B(d,j).
This is BluePrefixRecovery.recover. After normalization we obtain
    F_j <= (7/8) F_(j-1) + 10 short_j, F_0=1.
The constant 1 is err(0)^2+err(1)^2. There is no hidden negative index.
Summing with weights (j+1)^(-2) gives
    sum_{j=0}^J (short_j+8 F_j)/(j+1)^2
        <= 64 + 641 sum_{j=0}^J short_j/(j+1)^2.

The remaining short-window input is precisely, with the same fixed
A_jn as above and a single absolute D, all integers 0<=m<j:
    B(2^m,j)/2^m <= (sum_{n=0}^j w(m,n) A_jn)^2.
It has no N, no L, no tail rows and no h>=X. The prefix argument
recovers all lost long windows in the averaged theorem, not necessarily
the same pointwise Physical hypothesis. The original analytic work
needed for this local input is the derivative/antiderivative estimate
and high t geometric tail explained above. This route does not supply a
uniform bound on normalized maxima in exceptional blocks.

