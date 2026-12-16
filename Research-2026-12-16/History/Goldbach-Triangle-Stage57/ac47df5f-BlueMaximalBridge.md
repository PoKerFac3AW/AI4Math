# Genuine zero windows to a common sharp dyadic majorant

## Precisely formalized

With ordinary RH, a zeta zero enumeration Z and fixed finite sets s_t of
its indices in 2^t ≤ Im ρ ≤ 2^(t+1), multiplicities included, put

    D_jt = ∫_[j log 2−2,j log 2+2] |∑_(i∈s_t) e^(i γ_i y)|² dy,
    e_j  = ∑_(0≤t≤j) D_jt / 2^t.

BlueDyadicAverage.rh_pack gives ∑_(j=0)^J D_jt ≪ J 2^t log(2^t)
for 2^t≥exp 8 and J≥log(2^t). This uses BlueRHMicroPairs and the
Gaussian average of BlueMicroAverage, not a conjectural correlation law.
BlueDyadicCubic.cubic includes low heights by bounded finite cardinality;
BlueNormalizedWindows.normalized gives ∑_(j=0)^J e_j/(j+1)^2 ≪ J.
These bounds hold for arbitrary fixed subsets; the low-height constant
can depend on the chosen enumeration and the first 12 sets.

For k≥1, 2^(k-1)<N≤2^k define z(a)=Λ(a)−1 and
V_m(i) = ∑_(1≤a≤i, i<a+2^m) z(a), with 0≤i≤N. Put w(m,n)=(3/4)^|m−n|.
With an absolute positive D specify the matrix, not chosen by optimization:

    A_jn² = D 2^j ( D_{j,j−n}/2^(j−n) + 1 + 1_{n=0}(j+1)² ),  0≤n≤j,
    A_jn = 0 for n>j; all entries nonnegative.

Remaining analytic input Physical(s,γ,D) FOR EVERY k,N,m with 0≤m≤k:

    ∑_(i=0)^N V_m(i)² / 2^m ≤ ∑_(j=0)^k (∑_(n=0)^k w(m,n) A_jn)².

This is only proposed for the full positive shells (2^t,2^(t+1)].
It need not hold for arbitrary subsets, notably the empty family.
The implication in the Lean theorem explicitly requires this input.

BlueExplicitMatrix.row_energy estimates the row sum of squares by
2D 2^j(e_j+(j+1)^2). BlueMaximalBridge.bound_matrix combines this
with BluePair.schur and BlueCenteredPhysical.bound (inclusive a+b=N).
BlueMaximalBridge.fee_sum uses the recurrence for
Q_k=∑_(j=0)^k 2^(j−k)(e_j+(j+1)^2)/(k+1)^2:
Q_(k+1)≤Q_k/2 + e_(k+1)/(k+2)^2 + 1. BlueMaximalEnvelope.envelope
and BlueExplicitMatrix.maximal yield a single R_k≥0 independent of N
with |S(N)|/(Nk²)≤R_k throughout that block and ∑_(k=0)^J R_k ≪ J.
This is a conditional mean of maxima, NOT a uniform bound on each R_k.

## How the remaining input arises (paper, not Lean)

Use DyadicPairTriangle.md §§3–4 with X=2^j, h=2^m, T=2^(j−n).
In the explicit formula identify the shell derivative by x=X exp(v);
its L² norm on [X/2,2X] is ≤√D_jt. For an antiderivative, localize
1/(1/2+iγ) smoothly to the shell. The convolution from |v|≤2 uses
Young's inequality; the complement has fixed separation and rapidly
decaying multiplier transform. Thus the two endpoint bound and
derivative bound combined give for h≤X/2 a normalized shell norm
≪√X 2^(−|m−n|/2)(√(D_jt/T)+1/√T). Here 1/√T≤1.
The smooth remainder fits n=j, and t>j use the trivial unit-count
D_jt≪2^t(t+1)² and geometric summation, giving ≪√X 2^(−m/2)(j+1)
at n=0. For h≥X the full integral ∫_[0,2X]|ψ(x)−x|²dx≪X²
gives ≪X/√h, which fits n=j. The prefix i<h adds the fractional
part because V_m(i)=ψ(x)−x+{x} a.e. on [i,i+1); for i≥h the two
fractional parts cancel. i=0 vanishes, truncate at i≤N, and absorb
X=1,2 into D. The Euclidean combination in the displayed row absorbs
the sum of three nonnegative entries up to √3, and 2^(−1/2)<3/4.
One must still formalize these estimates, including their uniform
constants; the Lean proof does not claim this was done.

