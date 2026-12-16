# Extension into the mixed first cell

Use MirrorAllLater with TWO MODIFIED global cuts (in this order):
 (i) alpha>=exp(-sqrt L);
 (ii) q<=exp(L^.80) AND a<=exp(3 L^.40).
The first removal is unchanged; replace the upper allowed H for the
global estimates by exp(2 L^.80). The second small square now costs
X L^1.20 and its large partner X L^2.80, so Cauchy costs X L² exactly.

For each fixed 0<beta<.40 let B0=L^beta and E=exp(B0).
After these removals, ALL mixed terms with
                          a>=u/E
together cost O_beta(X L²). In particular the whole noninitial portion is
still included. Here are the uniformity details to apply the preceding
argument (D denotes d-scale, not lcm).

Since g>=exp(sqrt L)/(2E), the small denominator restoration is unchanged.
Now T/Y<<R E. In the large r estimate take R>E³, giving total O(X L^C/E)
by sqrt(1+T/Y)/R. Henceforth consider each fixed r<=2E³ separately,
D>=exp(.5 sqrt L), T/Y<<E^4. In (B) retain the factor 1/R, previously
dropped (it costs only log after summing r), and sqrt(1+T/Y)<<E².
Alternatively every subsequent arbitrary saving may simply be sized
to absorb all E³ choices of r.

In the long repetition test use J>=exp(.05 L^.40) and H=exp(.01 L^.40).
Lemma (A) and its proof still hold on this scale: the Rankin factor
exp(O(L^.25)) is below H^.01. Thus that estimate saves more than any
fixed power of E. In the complementary range l<=exp(.06 L^.40).
Discard h>E^A in (B) for a sufficiently large fixed A. For
T>=exp(L^.40) one has l<=T^.06. Replace each L^P, L^F in the many-t
proof by E^P, E^F. The number of possible v is now O(E^(F+4)),
negligible in view of l T^(-.25),
and the zero case has O(D E^(F+4) L) pairs, also negligible.
Hence any fixed power of E is saved by choosing P,F successively.

For T<exp(L^.40) one has Y<exp(1.05 L^.40), so q>exp(L^.80) by (ii)
and D>=exp(.9 L^.80). Replace L^P by E^P in both truncations.
The new w,E^P factors cost exp(O_{P,A}(L^beta)) and the same Suzuki
bound saves exp(-c L^.40). This proves the extension.

Consequently it suffices to treat a<u/exp(L^beta) in the surviving
mixed term, plus the unchanged large-large term. No claim is made on
a separately lcm-restricted subpart of the estimated sum.

## Compatibility with the smooth transition

For both this note and MirrorAllLater, implement global cut (i) using
a fixed smooth function rho(s) equal to zero on s<=1/2, equal to one
on s>=1 and between zero and one elsewhere. The removed multiplier is
rho(alpha exp(sqrt L)); the survivor uses 1-rho(alpha exp(sqrt L)).
Use H=2 exp(sqrt L) in the global Cauchy argument. All derivative estimates
for the surviving weight W persist: its k-th derivative is O_k(alpha^(-1-k))
by the product rule and the support of derivatives of rho. This also preserves
the smooth freeze in BlueMirrorTransition. The lower support and the bound
alpha<=exp(-sqrt L) for the surviving family are unchanged. The q,a
cuts are sharp on integer indices only and introduce dyadic interval
subdivisions, not cutoffs in alpha.

