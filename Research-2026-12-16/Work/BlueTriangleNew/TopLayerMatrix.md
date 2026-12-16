# Top layers in the physical matrix and a compact substitute for the tent

Companion to RealZeroTopLayers.md. Paper inputs there are used only
for full genuine shells, not for arbitrary sublists. No status change
is claimed for the full Physical input or the central band.

## Matrix at a single j

Use BlueExplicitMatrix.component and BlueDyadicCubic.W with s(t)
enumerating exactly the ordinates in (2^t,2^(t+1)] with their analytic
multiplicity. Take X=2^j, T=2^t, n=j-t, u=j+1, L=u log 2. The window
in W is [log X-2,log X+2], so W is exactly D(X,T), not a sample
of its frequency average. The shell definition matters: hs alone in
BlueExplicitMatrix allows arbitrary sublists; the genuine arithmetic
bound is not claimed for arbitrary sublists.

For n with 2^n<=u^2, estimates (3)-(4) of RealZeroTopLayers, equally
valid when the lower endpoint X/L^2 is multiplied by a fixed positive
constant, give D(X,T)/T <= K (u+2^n). Summing over these n costs
at most 3 K u^2. This covers every 0<=n<=2 log_2 L and a bounded
extra width. No average over the center j is invoked.

For (t+1)^3<=u^2, the unit-zero count and the summable Lorentzian
give D(X,T)/T<=K(t+1)^2 by absolute values at all X. Equivalently:
by BlueRHMicro.wide_pairs the count per unit displacement interval
is O(T log^2 T) for T>=exp(8), and the remaining finitely many
heights use BlueDyadicCubic.crude. These t cost at most K u^2.

Consequently the only remaining spectral input for a uniform row is

 sum_{0<=t<=j, (t+1)^3>u^2, 2^(j-t)>u^2} D(2^j,2^t)/2^t <= B u^2.    (M)

The two excluded pieces are paid pointwise and may overlap safely.
In natural heights the unresolved region is
 2^(u^(2/3)-1)<T<X/u^2.
What is required is one summed estimate, not a per-t theorem.
Under (M) the full E_j is <=(B+4K)u^2. Therefore the row energy in
BlueExplicitMatrix is <=2D_0 2^j (B+4K+1)u^2, for D_0 the physical
matrix constant. Summing j<=k and using sum 2^j<2^(k+1), then
BluePair.schur at constant 64, gives the sharp triangle scale
O(N log^2 N) provided Physical holds. The arithmetic proof above and
the analytic Physical bridge are not converted into new Lean axioms.

## Optional compact gap criterion without the epsilon loss

Let p be twice the indicator of [-1/4,1/4] and b=p*p*p*p, convolution.
Then b>=0, supported on [-1,1], and its transform is sinc^4(v/4)
where sinc(u)=sin(u)/u. That transform is bounded below on [-2,2],
so replacing the tent by b in the signed sufficient condition also
controls D. The same microscopic deletion costs O(T log T) since b is
bounded. This replacement does not assert the corresponding stronger
claim for the original tent.

For the top layers X/u^2 <= T <= X take H=(1/2)log(T u^2/X)>=0.
The shifted unit intervals |k|<=H+1 cost after division by T
 O(L+X exp(H)/T)=O(L+u^2 exp(-H))
by the proof of (4), as X exp(k) stays within [X/(e u),e X u].
The complement costs O(L^2/(1+H)^3) by summing the fourth-power
Fourier tail against the uniform unit-interval energy. Along dyadic T,
successive H differ by (log 2)/2; both error series therefore cost
O(u^2) and there are only O(log(2u)) copies of L. This covers the
entire top range for this compact higher-order sufficient test.

