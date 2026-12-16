# Past the numerator up to the square-root first-cell threshold

In BlueMirrorPastNumerator the assumption U>=Y^3 X^delta can be
replaced by U>=Y^2 X^delta, keeping all sharp v bins. All other
hypotheses and the ordinary RH setting are unchanged. This is
a proof-level refinement, not a statement about the full triangle.

Sections 1-3 still apply: X/(GU)>=U^2/(Y X^rho)>>U X^delta
for the same small rho, and the reciprocal parameters stay in
the required range. At the end of section 2 the available bound
is now Z>>Y X^(delta-3 kappa), not Z>>Y^2 X^(delta-3 kappa).
For the large-e argument, the Twisted bound already includes
1+Y/Z, so no change is needed. In section 4 the principal estimate
(5) still gives the same final bound because N0 Z>>Y and Z>>Y.
It suffices to revisit the nonprincipal term separately.

The fourth-moment orthogonality count at modulus R=(s/b)z now
allows O(1+Y^2/Z) integer products per residue, so multiply (4)
of that section by sqrt(1+Y^2/Z). This changes the final norm
by a factor (1+Y^2 d h/U)^.25, but ONLY on the term without
f d/P. Explicitly the spacing cost for this nonprincipal part,
normalized as in BlueMirrorTwisted (5), after accounting for
N0/C=1/e, is
 X^(-lambda+o(1)) sqrt(P/Y) U/sqrt(V)
 * (1+Y^2 d h/U)^.25 / (e f d^2 h^2).
Here the d^2 is as in (5): equivalently square the bound from
the factor P/(Y s f^3 d^3 h^2) times s f U^2/(V d h^2).
Since Y^2<=U, the sum over d,h is absolutely convergent even
after the new factor; e and f are harmonic. The term f d/P
is treated by the original principal estimate alone and carries
NO extra fourth-moment factor. The length term of the full norm
still uses the unsigned multiplicity and (3) as before. Choosing
rho sufficiently small yields the same power saving.

As an example take exponents G=.21, U=.31, Y=.14-rho/2:
then GU^3=X^1.14, XY=X^(1.14-rho/2), U exceeds Y^2 by a fixed
power but not Y^3. These are large-large boxes; for mixed ones
one may take G=.17, U=.32, Y=.13-rho/2. Both examples work
for delta=.005 and admissible V such as exponent .62.
