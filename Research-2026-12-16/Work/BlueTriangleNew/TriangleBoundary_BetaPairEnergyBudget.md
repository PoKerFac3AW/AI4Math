# The remaining signed Beta shells and the precise pair-energy budget

Use the hard Beta formula of TriangleBoundary_HardBetaFormula.md. Take t=N+θ, H comparable to N, and w the Schwartz height weight there. For each dyadic B let I_B=[B,2B) be a positive zero-height shell, counted with multiplicity. Define
\[
 E_B(t)=\int_{\mathbb R}\left|
 \sum_{\gamma\in I_B}w(\gamma/H)\Gamma(1/2+i\gamma)e^{\pi\gamma/2}
                 e^{i\gamma\log(t/B)}e^{i\gamma\xi}
 \right|^2\frac{d\xi}{1+\xi^2}.
\]
The treatment of finitely many lowest heights only modifies constants. In particular the modulus squared is a positive energy, not itself the signed Beta term.

## Exact sufficient condition with log-free gluing

Write e_B=E_B/B. If the genuine zeta zeros satisfy sum_{B≤H} e_B=O(log²(2N)) at this t, the full hard triangle has the desired bound.

For two shells A≤B, use the Fourier estimate for the common Hankel kernel from the companion note, normalizing at the larger B. Its bound yields t/B times the product of the two square roots of the weighted energies. The smaller shell is then demodulated by log B rather than log A. This translates its weighted Fourier argument by d=log(B/A), and
\[
 (1+(x+d)^2)^{-1}\ll (1+d^2)(1+x^2)^{-1}.
\]
Consequently the signed block is bounded by
\[
 C\,t\sqrt{A/B}\,(1+\log(B/A))\sqrt{e_Ae_B}.
\]
For A=B2^{-j}, the coefficient 2^{-j/2}(1+j) is summable. Apply 2 sqrt(e_A e_B)≤e_A+e_B and sum in j; all blocks together cost O(t sum_B e_B) with no further logarithm. The high-height tail B>H contributes O(log²(2H)) to sum_B e_B by Schwartz decay and the unit zero-density estimate. The opposite signs are already O(N) without any sufficient hypothesis.

## What is the exact true-zero quantity?

Weighted Fourier inversion gives
\[
 E_B=\pi\sum_{\gamma,\gamma'\in I_B}
 v_\gamma\overline{v_{\gamma'}}e^{-|\gamma-\gamma'|},
 \qquad
 v_\gamma=w(\gamma/H)\Gamma(1/2+i\gamma)e^{\pi\gamma/2}
                 e^{i\gamma\log(t/B)}.
\]
For small separation δ=γ−γ', the phase difference of the gamma factors plus δ log(t/B) is
\[
 \delta\log\!\left(t\,\frac{\gamma+\gamma'}{2B}\right)
       +O\bigl((|\delta|+|\delta|^3)/B^2\bigr)
\]
for comparable positive heights (Stirling with derivatives, or Taylor about the midpoint). Thus the direct pair formula has a frequency depending on the midpoint.

There is nevertheless an exact norm equivalence which rules out treating this frequency drift as an independent source of saving in the *positive-energy* method. Put
\[
 \widetilde E_B(t)=
 \int_{\mathbb R}\left|\sum_{\gamma\in I_B}w(\gamma/H)
                     e^{i\gamma\log t}e^{i\gamma\xi}\right|^2
                              \frac{d\xi}{1+\xi^2}.
\]
Then E_B(t) is bounded above and below by absolute constants times \widetilde E_B(t). Indeed this energy is, up to Fourier constants, the H^{-1}(R) norm squared of the associated atomic measure on the γ-axis. The multiplier
\[
 m_B(\gamma)=\Gamma(1/2+i\gamma)e^{\pi\gamma/2}e^{-i\gamma\log B}
\]
has absolute value bounded above and below, while its phase derivative is log(γ/B)+O(B^{-2}) on the shell. It and its inverse extend to bounded Lipschitz multipliers with absolute constants, for example by constant endpoint extension near either side of the closed shell. Such a multiplier is bounded on H¹ by the product rule, and on H^{-1} by duality. Applying both it and its inverse proves the equivalence. This is a reduction to a bona fide fixed-frequency, height-local weighted pair energy, *not* a claim it is bounded by O(B log B) under RH, and not a use of the full-range Montgomery conjecture.

## Sharp obstruction to density plus frequency-band orthogonality

An abstract spectrum can obey the Riemann–von Mangoldt density, even with O(1) error from its smooth main count, and still saturate sum e_B at order log³t. Fix 0<c1<c2<1 and use all complete dyadic shells B in [t^c1,t^c2]. For each shell, put synthetic heights at selected successive solutions of
\[
 \arg\Gamma(1/2+i\gamma)+\gamma\log(t/B)\in 2\pi\mathbb Z.
\]
The phase is monotone with derivative (1+o(1))log t; the smooth count M'(γ)=(2π)^{-1}log(γ/(2π)) is at most (c2+o(1))(2π)^{-1}log t. On adjacent slots M therefore increases by less than one. Select a slot whenever the common cumulative floor(M) increases, with at most one spare slot used or omitted near each shell boundary so that each entire shell has exactly the difference of the endpoint counts. There are more slots than required, and the discrepancy stays O(1) inside every shell without accumulating between shells. Extend outside them by any spectrum following the smooth count. In each unit or half-unit subinterval of a selected shell there are ≍log B heights, by that count estimate.

The phased coefficients v_γ on the selected slots are positive with modulus bounded below since γ/H→0 and w(0)=1. The neighboring pair terms e^{-|γ-γ'|} in each half-unit interval are uniformly positive. Thus E_B≫B log² B and sum_B E_B/B≫log³ t. This is **not** a zeta zero construction or a lower bound on the actual signed Beta formula. It shows that keeping only the zero counting input and bounded overlap of stationary Fourier bands cannot prove the positive-energy budget.

In the original Fourier variable the stationary center of the common kernel moves by log B. Disjoint or bounded-overlap frequency bands give orthogonality only in the sense of adding the above positive quantities, not their cancellation. Nor is the common oscillatory Fourier phase an independent average: the stationary phase of the Fourier inversion is compensated by the linear phase from the squared exponential sum at precisely the contributing height γ+γ'. The remaining challenge is to estimate the genuine pair-energy budget at X=t, or to use signed interference without passing to this positive budget.
