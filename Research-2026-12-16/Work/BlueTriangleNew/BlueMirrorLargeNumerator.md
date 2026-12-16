# Large-large version of BlueMirrorFullNumerator

Under the same RH hypothesis the whole conclusion of
BlueMirrorFullNumerator also holds for Q<q=gu<q'=gv, D>X and
1<=a<u, still with (1) there and all admissible v. No lower bound
on Y relative to sqrt(U) is needed. The following are the exact
changes to check for this extension.

* U>=Y/2, and GU^2<=2 X^(1-epsilon) by Y<=2U. Hence
  X/(GU)>>U X^epsilon and GU<<X^(1-2 epsilon). In particular
  on the relevant support alpha is comparable to a/(gu):
  the translation O(L^3/X) is negligible relative to 1/(gu).
  All derivative and size bounds used in the first amplitude
  remain unchanged. On D>X we have v>X/(gu)>>U X^epsilon,
  so v>u, q'>Q automatically.
* The large-s argument of BlueMirrorHybrid section 1 is literally
  the large-large opening in SharpMirrorSmallNumerator. Its
  small-arc condition only needs XY/(GU)>>1, true above.
  The improved coefficient norm in BlueMirrorTwisted (3) uses
  positivity of the nearest integer product in (4) there, now
  guaranteed by X/(gu)>>U X^epsilon. The small conductor
  argument of MirrorConductorSieve uses W0>>X/(GU L^3)
  >>X^(2 epsilon)/L^3 in place of the mixed square-root lower
  bound. This suffices for its uniform Mobius estimate and for
  the same fixed convolution identity with truncation
  X^(kappa/2), kappa=epsilon/100; take the number of terms >4/kappa.
  In the low-R grouping of BlueMirrorHybrid section 3 use
  M>>W0>>X^(2 epsilon)/L^3 instead of M>>X^.4. This is much
  larger than X^(30 kappa), and the exceptional large slot in
  that argument still saves a power by Polya--Vinogradov.
* For P<=X^kappa the y-only free slot still satisfies the
  single-factor criterion. Above that threshold D>X and v>u
  hold across the full enlarged boxes. Thus the smooth interior
  argument, including the log_+ endpoint, is available exactly
  as stated. R<<s0 U<X for large X, and the two product bounds
  (2) are unchanged. No other use of q<=Q occurs.

For example exponents G=.34, U=.19, Y=.055 meet the hypotheses
for epsilon=.02, including the short-numerator side. To see an
instance strictly past the unweighted cube with Y^2<U, use
G=.30, U=.24, Y=.08, epsilon=.02; the exponents of GU^3 and XY
are 1.02 and 1.08. These are sufficient conditions only.
