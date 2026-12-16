# Four sevenths and beyond: the entire original mirror square, all gcds

Paper theorem under ordinary RH. Use the exact notation, W, K, b_q,
Z_q, Q=sqrt(X L), signed phase and dyadic partition of
BlueMirrorAssembly. Set L=log(2X), h=4/7 and K0>0 ANY FIXED number.
On each middle shell X alpha~T put
             B(T)=T^(h+K0/sqrt(L)),         L=log(2X).
From BlueMirrorAssembly (1), simultaneously remove ALL terms with
               max(q,q') <= B(T).                                (1)
The sum of the absolute values of these removed shell integrals
is O_{K0}(X L^2). This applies both to the mixed
2<=q<=Q<q' part with its factor 2 and to the large-large part,
with the original lcm>X or the updated lcm>X L^.05. There is
NO coprimality condition and no relation between the two sizes.
Terms outside (1), including its cross with still larger q,
are not estimated here. This is an expanding subpower factor
beyond the fixed 4/7 endpoint, not a larger fixed exponent.

The key is to use the UNPROJECTED field before imposing lcm,
rather than bounding each exact gcd or taking differences of
coprime estimates. We do not need the BPC signed deletion.
References: SFC=SharpMirrorFullCluster, SMQ=SharpMirrorQuantitative,
SMS=SharpMirrorSmallMass, SDD=SharpMirrorDyadicDivisor,
VHW=VaughanHarperWindows.

## 1. Positive estimate for all sharp intervals up to B(T)

It suffices to consider T>=X^.86, because otherwise B(T)<Q
for sufficiently large X. Let phi be a fixed positive smooth
majorant on the shell as in SFC. For any sharp subinterval I
of [2,B(T)] we claim the single, simultaneous estimate
 int phi(m/T) |sum_{q in I} Zq(m/X)|^2 dm/T <<_{K0} X L.          (2)
No summation of norms of individual doubled q packets occurs.

Follow SFC with rho=1/sqrt(L) in place of 1/sqrt(L log L),
K2=K0, and the projection set EXACTLY {1}. Split at T^(h-rho)
into lower I_- and upper I_+; split only I_+ by Y(q) as there,
at delta=20(1+K0)rho. The three norms are in the same m-space.
Here are all the changes to the proof.

(a) On the upper small-Y portion, write q=x b with x=Y(q),
b rough at T^.13. At fixed x the range of b has logarithmic
length O_{K0}(rho L); the reciprocal-phi cost is
O_{K0}((1+rho L)/L) by singling out one large prime as in
BlueHarperJoin section 2 (b>1). The x cost is now
 sum_{x<=T^delta} 1/phi_E(x) << 1+delta L.
Their product is O_{K0}(1). Hence the d=1 POSITIVE estimate
of VHW section 1 gives O_{K0}(X L) for the squared norm, since
T>=X^.86 and B(T)<=T^.58. There is no tau0 weight to pay.

(b) On the two other vectors the axes cost O(X L) by SFC
section 1: in its (4) the count is exactly one, so simply use
 sum_{q<=B(T)} sigma_1(q)/phi_E(q)^2 << 1+log B(T) << L
on squarefree q. The physical-axis RH Mertens calculation
in SDD section 2 holds unchanged on the full intervals,
including I_- with lower endpoint as low as 2; the only size
input in summing that error is the UPPER bound on q and q'.
For precision at fixed g and dyadic i~A,j~B' the nonzero
D_det count is O(X^epsilon g A B'/X) if nonempty, so after
multiplication by X/(g A B') the Mertens saving leaves at most
 X^(epsilon+o(1)) sqrt(A B') << X^(epsilon+o(1)) T^.58/g,
before harmless harmonic and doubled-bin sums. On I_+ the
small-Y physical subtraction has the same fixed roughness
and large-sieve slack as SFC. Interpolation and freezing cost
X^o(1)((X/T)^2+X/T) with only one projection, negligible also
at T=X^.86. All cutoff restorations remain valid (K is the
same interpolation input for all q>=2).

(c) For the off-axis terms use exactly SFC sections 2-4.
The selection is relative to the upper exponent theta on
each interval, with f=theta-log_T A. Even on I_- beginning at 2,
a nonempty product U enforces
 A,B' >> X^(-2epsilon) T^(1-theta)
and f,f'<=2theta-1+O(epsilon+1/log T), so all selection, long
slot and critical spectral ranges are unchanged. The harmless
change from .91 to .86 only alters the constant in
log X/log T; choose the small fixed c0 accordingly. The sign
and slack checks (5) in SFC depend only on rho tending to zero
and rho log T dominating log L. Both hold. The required spline
degree is O_{K0}(sqrt(L)) and the terminal off-axis saving
exp(-c sqrt(L)) dominates every fixed log power.
Thus (2) follows by the triangle inequality on three vectors.

## 2. Restoring the requested lcm test

On active shells take I=[2,Q] and I'=(Q,B(T)] in (2).
The Cauchy inequality against the original multiplier, whose
modulus times dm/X is O(dm/T) on the shell, bounds each full
mixed product and full large-large square by O(X L) per shell.
The products themselves remain nonconjugated. No small-small
term need be introduced. Summing shell moduli gives O(X L^2).

For the large-large square remove q=q' by the individual-q
bound of BlueMirrorAssembly, using the positive majorant and
bounded overlap before summing q. Remove the distinct pairs
below the lcm cutoff, for the mixed product and the large-large
square separately, by BlueMirrorAssembly and BlueMirrorTransition.
Here the latter bounds are needed summed over shells, not a
claim of O(X L) on each restricted shell. As at the end of
VaughanMirrorSquare, in the absolute size boxes drop the
separate denominator cuts after taking absolute values and sum
by bounded shell overlap before the size estimate. In the shallow mixed exceptional cells of
BlueMirrorSmoothSwap the saving is not arbitrary: at fixed
G,U,A the support alpha~A/(G U) meets only O(1) doubled T,
and the additional bounds q,q'<=B(T) are interval cuts in
u and w at their respective summation steps. Thus its
L^1.99152 estimate is summed without another L. On boxes
with arbitrary logarithmic savings fix the shell: each condition
q<=B(T), q'<=B(T) is just one extra interval endpoint in the
corresponding partial summations (at fixed gcd and complementary
variables). The smooth dyadic factors retain the scaled derivative
bounds; increase the prescribed saving to pay the O(L) shells.
Equivalently one can insert independent unit phases on the shells
at the outset of these bounds. This is the same summability
argument as for the original square below exponent 207/389.
This proves (1), including the original mixed-large interaction.

In particular the unresolved range in the original formula may
now be required to have an actual denominator >T^(4/7+K0/sqrt(L)).
At no point was a positive estimate for a general lcm submatrix
deduced from the full field. This result uses analytic inputs not
formalized in Lean.

