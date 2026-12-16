# Actual prime–zero samples: a mixed second moment and uniform trimming

Paper theorem under ordinary RH. Use OneSideWeil (1)–(7) and its
definitions λ=1+log N, T=exp((log N)^{2/3}), T≤V≤N/λ² dyadic,
s=uN/(N−x), g*=ux/(N−x),
A_V(x,u)=ψ(s/(2πV))κ(λ²g*/V)κ(λ²u/V), and dμ=dΨ−dx.
Write l=log(2V). Take J to be the multiset of all positive zeta
ordinates u in [V/λ²,4πV], with multiplicity, and put
  Z(u)=V∫_{(0,N)} A_V(x,u) exp(−iu log(N−x))/(s√(N−x)) dμ(x).
This is a finite prime-power sum minus its continuous counterpart.
We prove
  ∑_{u∈J}|Z(u)|² ≪ V l³.                                                   (1)
In particular no N/V loss occurs from the length of the prime side.
This is not an improvement over the base bound for the whole untrimmed
shell after naive Cauchy; the gain is for arbitrary sparse samples and
for the tails of the true mixed statistic.

## 1. Per-ordinate comparison and operator bound

For g,u∈J, write k(g)=κ(λ²g/V), and let
  K(g,u)=k(g)k(u) ψ((g+u)/(2πV))(g+u)^{−3/2}
       ·exp(i[(g+u)log((g+u)/N)−g log g−u log u]).
By OneSideWeil (5), (6), (7) before summing in u,
  Z(u)=−√(2π) exp(iπ/4) V ∑_{g∈J} K(g,u) + O(λ^C/√V).                     (2)
Indeed the integral in (5) there has stationary coefficient
√(2π)exp(−iπ/4) times Z(u)/V. The remainder costs O(λ^C V^{−3/2})
per u by applying the explicit formula again to the remainder, not by
summing its pointwise error against |dμ|. This is uniform up to both
unbalanced cuts: the stationary phase curvature on the support is
bounded below by cλ^{−2} in the scaled variable, and the smooth
cutoffs cost only fixed powers of λ. Since V≥T the error after the
factor V is o(1) uniformly. In particular (2) is not asserted with
an arbitrary nonsmooth deletion inside the prime integral.

We claim the operator on counting ℓ²(J) satisfies
  ‖V K‖_{2→2} ≪ l.                                                        (3)
Here duplicate ordinates are separate rows/columns. To check the bound
write H(s)=ψ(s/(2πV))s^{−3/2} exp(i s log(s/N)) for s>0, zero otherwise.
With angular Fourier transform we have
  |Ĥ(ξ)| ≪ V^{-1}(1+|ξ−log(V/N)|)^{-2}.
Indeed scale s=Vy: the prefactor is V^{-1/2}, and the phase divided
by V is y log y+y(log(V/N)−ξ). Its curvature is bounded below on the
fixed support. The second derivative test gives the stated estimate
on a sufficiently large fixed-width central band; outside it, two
integrations by parts suffice.

For any vector b on J and every real interval I of length one,
  ∫_I |∑_{g∈J} b_g exp(igξ)|² dξ ≪ l ∑_{g∈J}|b_g|².                         (4)
Majorize I by a translate of a fixed Schwartz bump and use the row sum
of (1+|g−g'|)^{−2}, bounded by Cl by unit zero counts, including all
multiplicities. Fourier inversion of H(g+u), Cauchy on each unit interval
and summation with the displayed decay prove (3): absorb the two bounded
diagonal factors k(g)exp(−ig log g) and their u analogues into the test
vectors. Taking the input vector identically one, #J≪Vl gives (1) by
(2). No spacing lower bound or conjecture about pairs of zeros is used.

## 2. A genuine signed reduction

The sign convention here is C_V=−V^{-1}∑ Im Z(u) in OneSideWeil.
For every subcollection D⊆J, even chosen from the actual values,
  V^{-1}∑_{u∈D}|Z(u)| ≪ (l³ #D / V)^{1/2}.                                  (5)
Thus any O(V/l) samples per shell can be dropped. The entire set
|Z(u)|>l² costs O(l) by charging |Z|²/l² in (1). Also |Im Z(u)|≤1
costs O(l) in the signed sum by #J≪Vl. For ANY choices #D_V≪V/l, put
  M_V={u∈J∖D_V : |Z(u)|≤l² and |Im Z(u)|>1}.
The exact remaining signed target of that note can therefore be written
  tri(N)=2N ∑_V V^{-1} ∑_{u∈M_V} Im Z(u) + O(Nλ²),                         (6)
because ∑_V l≪λ². This works unchanged on any chosen subrange of the
retained shells, in particular T≤V≤N^{1/4−ε}, provided the other shells
are kept unchanged. More flexibly, (5) and Cauchy over V allow
∑_V l³ #D_V/V ≪ λ³, rather than a per-shell cardinality rule.

For arbitrary D,E⊆J of sizes O(V/l), the same absolute O(l) cost
holds in the normalized K bilinear **sum** when deleting all rows D and
all columns E together. Indeed pair 1_D against V K 1_J and 1_{J∖D}
against V K 1_E, divide by V, and use (3). This controls intersections.
One cannot do this with an arbitrary nonrectangular mask, or delete the
small-imaginary-part rows on both sides merely by symmetry.

Quantitatively, if |V^{-1}∑_{u∈J} Im Z(u)|≥B l with B sufficiently large,
then for the favorable sign there must be ≫ B² V/l distinct multiset
entries having that sign and
  cB ≤ |Im Z(u)| ≤ |Z(u)| ≤ C l²/B.
Indeed values below cB and above C l²/B cost at most Bl/4 each
by suitable constants, and (5) bounds the favorable middle. This is
a collective condition on actual prime–zero phases. It does not rule
out such an alignment. In particular the inequality V⁴<N alone does
not push the stationary x=Ng/(g+u) away from x≈N on the balanced
region; the one-sided transformation still samples long prime sums.
