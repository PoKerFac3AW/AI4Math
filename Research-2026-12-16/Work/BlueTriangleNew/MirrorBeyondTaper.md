# Passing MirrorBeyondProduct to the actual sharp-triangle taper

Use exactly BlueMirrorAssembly.md, with N=X, t=exp(-1/X) there,
the real-space taper chi supported on [floor(X/L^2),2X], the
continuous integral, and the first variable a as in MirrorBeyondProduct.
For the selected large-large terms satisfying (1) of MirrorBeyondProduct
(with Y there the numerator scale, not the lower taper endpoint), the
power saving X^(1-eta) survives for the following reasons.

Use y=X(alpha-a/q), |y|<<L^3. The middle support X alpha>L^8
ensures alpha asymp a/q without wrap. After the change of variable
d alpha=dy/X, the size factor is as before since |W(alpha)|<<q/a,
and the variation estimates use alpha^i W^(i)(alpha)<<1/alpha.
There is only the mode N'=X. The exact k cutoff is now |k|<<P L^3
so f<<P L^3, still absorbed in (5)-(6). The 0th and nonzero restored
tails cost a negative power by the kernel estimate in BlueMirrorAssembly.
The new (2) uses chi(c b_0 ell) exp(-c b_0 ell/X) with the same
linear phases and prefactor. In particular
   s f J/L^2 << ell << s f J.
For each h only the upper bound on ell/h was used in (4)-(5).
One can take y'=ell/h in the full range [1,O(sfJ/h)] in counting
or use O(log L) dyadic intervals. There is no lower-bound loss.
For mixed variation, the linearly interpolated tapered exponential
has supremum O(1), derivative O(L^2/X), and derivative variation
O(L^2/X). This follows by differencing a long box once at each
end, with the step difference of the initial half-line giving
a point mass; multiplying by exp(-n/X) preserves these bounds.
On rectangles intersecting its support one needs c d w ell=O(X),
not a lower bound by a fixed multiple of X. Hence the log-coordinate
variation estimates of section 3 hold with fixed powers of L.
This verifies every change to the original proof, leaving a power
saving for the indicated sector of the second sum in (1) of
BlueMirrorAssembly. No conclusion about the unselected terms follows.

The reciprocal derivative estimate in MirrorBeyondProduct can for
example use D.R. Heath-Brown, A New k-th Derivative Estimate for
Exponential Sums via Vinogradov's Mean Value,
https://arxiv.org/abs/1601.04493 .
