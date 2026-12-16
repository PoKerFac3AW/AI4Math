# Polylogarithmic large-spacing threshold and a raised global cutoff

Paper corollary of MirrorAllLater. This note gives an alternative
partition (not an intersection of already estimated pieces). Choose
any B>0. For all sufficiently large fixed C=C(B), put
  Q0=sqrt(X) L/log L,    H=L^(C+B+6).
Start with the entire off-diagonal integral of BlueMirrorAssembly,
orienting q<q'. It is harmless to add back q,q'<=Q and the part
Q<q<q', lcm<=X, since the respective complete portions are already
bounded. Diagonals individually summed in absolute value cost O(X L²).

Remove globally q<=Q0 and alpha>=1/H with a smooth transition
(removed factor rho(H alpha), rho as at the end of MirrorAllLater).
The cost is O(X L²). In fact put F0=sum_{q<=Q0} Zq and use
  2 F0 P - F0² - sum_{q<=Q0} Zq²
to represent twice the relevant off-diagonal on this support, to within
negligible error. The weighted square of P costs X L² log(2H).
That of F0 costs
  (X L+Q0²) log(2H) <<_C X L²/log L
by exactly the geometric large-sieve argument of MirrorAllLater.
This proves the first removal by Cauchy.

For the second removal on the surviving low alpha part, remove q<=Q1
and a<=A1, where Q1=exp(L^.80), A1=exp(3 L^.40). Write F1 for this
numerator-restricted small family. Its weighted square costs X L^1.20;
on its support the weighted square of P costs X L^2.80. The expression
F1 P counts also q'<=q, but distinct such fractions have disjoint kernel
supports by spacing >=1/Q1² and the identical frequencies are covered by
the diagonal estimate. Thus this removal also costs O(X L²).

We can now discard all surviving terms with
  a>=u/L^B,  g>=max(1,q²/X) L^C,     g=(q,q'), u=q/g,       (1)
at cost O(X L²), before any lcm cut. In particular the second condition
is AUTOMATIC when q<=Q0: the support implies a/q<=2/H and hence
g>=H/(2L^B), sufficient as Q0²/X<=L². Thus only the far first cell
a<u/L^B is left at q<=Q0, including the new strip Q<q<=Q0.

Proof of (1). For distinct fractions with q'<=q the separation is
>=L^C/X, allowing the exact full q' restoration, after which only the
individual diagonal must be subtracted. Follow MirrorAllLater, taking
q<=Q0 and q>Q0 separately, and use its d,r,t,D,R,T,Y notation. The
large-sieve constant relative to X/D is O(1+R/L^C). Since T/Y<<R L^B,
the large r cost after all dyadic losses is at most
  X L^(C0+B/2) (1/sqrt R + L^(-C/2))
for an absolute C0. Thus take R<=L^K, K fixed sufficiently large
depending on B. From now on choose C sufficiently large AFTER K and
all subsequent fixed log tolerances. In particular D>>L^(C-K),
D<=X/L^C. The weights and mixed variations of the smooth cutoff use
the derivative bounds O_j(alpha^-j) with constants independent of C.
The threshold comparisons in (1) each give intervals in d.

In the long-repetition step use exactly the scales from
MirrorLaterExtension: J>=exp(.05 L^.40), H1=exp(.01 L^.40).
Lemma (A) applies up to Z<=X/L^C (the proof requires only X+k positive
and O(X)). In this step with l|t the sieve factor remains bounded since
(T/l)²/(X/(Dl))<=T²D/X<<R/L^C. Thus the saving dominates every
logarithm even without a lower bound of exponential size for d.
Otherwise l<=exp(.06 L^.40). Use (B) with T/Y<<L^(K+B).
As there, h>L^A is negligible for sufficiently large fixed A.

If T>=exp(L^.40), then l<=T^.06. The proof for many t applies with
P sufficiently large and F sufficiently large after P (both independent
of C). The nonzero targets contribute negligible terms by Rankin.
Zero targets give O(D+L^(F+K+B+2) D³/X) pairs in the square, a fraction
 << L^(K-C)+L^(F+K+B+2-C).
This is smaller than every REQUIRED log tolerance on choosing C last,
including the dyadic-tree loss and the number of small b and h.
If T<exp(L^.40), the short-repetition condition implies
Y<exp(1.05 L^.40); hence q>Q1 by the second removal or q>Q0.
Thus log D>=.9 L^.80. In the Suzuki step the exponential term saves
arbitrary log powers; the other term relative to the interval scale
is O(q/(Xa))=O(L^(-C)), again sufficient. This proves (1).

As in MirrorLargeSpacing, a shallow lcm strip up to X L^.05 may be
deducted only by checking BlueMirrorTransition independently. On (1)
take C larger than its G threshold. The size tests on g,u,a are interval
cuts in each individual variable (split the two global q thresholds);
the smooth alpha cutoff preserves all weight bounds. Outside (1) one
may equivalently subtract the shallow strip by difference from the full
shallow bound with the same q, numerator and alpha cuts. No arbitrary
deep lcm truncation of the collapsed proof is asserted.

