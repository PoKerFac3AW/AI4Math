# Matching the scale to the frequency
Paper supplement to MicrolocalRH.md and MicrolocalHigh.md. Same notation,
assumptions and completed realization throughout. Write T=exp((log N)^{2/3}).

1. Discard h≤λ² on the full circle. By Parseval, u≤1, and the support check
in MicrolocalRH §1, the integrated square for Z is bounded by
  ∑_{X<i≤M} |∑_{j=0}^{2h−1} ε_j (Λ(i−j)−1)|² ≪ Nh log N + Nh².
Use the diagonal and pair bounds of MicrolocalHigh §1 exactly as in §2
there, with shifts d<2h≤2λ². After dividing by h the geometric sum costs
O(Nλ²+N log N log λ). Both denominator strips cost O(N) per scale
after normalization, so the same order holds for Z_I.

2. Within the middle band discard h|t|≤λ^{−1/3} and h|t|≥λ. Divide
T/N<|t|<1/λ² into shells V/(2N)<|t|≤V/N with V=2T,4T,..., truncated
at the upper endpoint. For a fixed shell and h restrict its output further
to the discarded portions. In (2) of MicrolocalRH keep input E on
  V/(4N) ≤ |v| ≤ 2V/N.
All other source points have circle distance at least V/(4N) from this
shell, much larger than 32/J. As before, bound their contribution
pointwise on the output shell, use the square triangle inequality there,
and apply whole-circle contraction only to the localized input. The
O(log N) shells and O(log N) levels preserve negligibility of the tails.
For a shell to intersect the discarded portions requires hV/N≤2λ^{-1/3}
or hV/N≥λ. On the input support,
  ∑_{hV/N≤2λ^{-1/3}} |D_h(v)|²/h ≪ ∑ h³(V/N)² ≪ N/(λV),
  ∑_{hV/N≥λ}         |D_h(v)|²/h ≪ ∑ (N/V)²/h ≪ N/(λV),
by dyadic summation and |D_h(v)|≪min(h²|v|,1/|v|).
Thus (3) of MicrolocalRH bounds each shell by O(N log²(2V)/λ).
Summing costs O(Nλ²). The strip norms must be charged **once** on
the union of the discarded subsets for each h, not once per shell.
Their total weighted cost is O(N log N), since for each h the integral
on any subset is at most the full nonnegative square integral.

Consequently in the last signed integral of MicrolocalRH §5 keep only
  λ²<h<N/T,     T/N<|t|<1/λ²,     λ^{-1/3}<h|t|<λ.
For each t just O(log λ) scales remain. This is an upper-bound reduction,
not a bound for the matched integrals. All these estimates use the
whole-coefficient restoration preceding the Fourier split.

