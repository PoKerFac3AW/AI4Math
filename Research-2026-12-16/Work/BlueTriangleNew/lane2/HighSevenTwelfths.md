# Matched 5/12 conductor split: actual high modes V ≥ X^(7/12+δ)

Paper theorem. With the same E_X, b_X, H_X and L as in HighThreeFifths,
replace the support restriction by X^{−5/12+δ}≤|t|≤1/2, where δ is any
fixed number in (0,1/60). Then under ordinary RH we still have
  ∑_{X/2≤n≤3X} |H_X(n)|² ≪_δ X³ L³ (log L)².
In particular the usual integer RMS is O_δ(X L^{3/2} log L), and the
number of exceptions above each fixed a X L², a>0, is
O_{a,δ}(X(log L)²/L). This is not a pointwise estimate. The same PV
interpretation applies, and the atom remains in the low complement.

Only the unconditional uniform bound of HighThreeFifths §1 needs replacing.
We prove |E_X(t)|≪_δ X Q^{-1/2} log L for Q=1/|t|≤X^{5/12−δ}.
Again take t>0, handle the geometric sum separately and discard a smooth
initial segment ≪ X^.79, since .79<19/24. Partition the remaining part
as in that file into smooth blocks m≈Y with c X^.79≤Y≤12X. For each
block take a Dirichlet approximation t=a/q+ξ, q≤√Y, |ξ|≤1/(q√Y).
Here we may take Y integral (or the nearest larger integer). Set
  B_Y=max(q,qY|ξ|),   D=Y^{5/12−δ/2}.
The approximation exists by applying the pigeonhole principle with
⌊√Y⌋+1 points on the circle and taking a closest pair.

## 1. B_Y ≥ D

Apply Maynard–Pandey–Radziwiłł, Exponential sums over primes,
https://arxiv.org/pdf/2608.14777, Theorem 1.1, separately at each
integer partial-sum endpoint y in [Y/3,3Y]. Their bound is
  |∑_{m<y} Λ(m)e(mt)| ≪_ε y^ε (y/√B_y + y^{19/24})
for an approximation a'/q' as above at scale y and B_y=max(q',q'y|ξ'|).
We have B_y≥D/4. Indeed otherwise
  |a q'−a' q| ≤ q'/√Y + q B_y/y ≪ D/√Y=o(1).
Thus the fractions coincide, contradicting B_Y≤3 B_y.
With ε=δ/8 and partial summation, each block costs
O_δ(Y^{19/24+3δ/8}). These sum geometrically to O_δ(X/√Q).
This use of the 2026 preprint is the only new exponential-sum input;
the X^{3/5} L^8 version is independent of it.

## 2. B_Y < D

Here a≠0, since otherwise B_Y≥Y/Q and Q≤X^{5/12}≪Y^{7/12}
with a strict power margin (.79·7/12>5/12). Thus q≥Q/2 and q≥2.
Let T=(1+Y|ξ|)Y^{δ/8}. In particular
  q T ≤ 2D Y^{δ/8} ≤ Y^{5/12−δ/3}
for Y sufficiently large. By Thorner–Zaman, https://arxiv.org/pdf/2108.10878,
Theorem 2.1 (2.1), applied with ε=δ, we have
  (qT)^{12/5+δ}≤Y^{1−δ/3},
  ∑_{χ mod q} ∑_{ρ of χ*, Re ρ≥1/2, |Im ρ|≤T} Y^{Re ρ−1} ≪_δ 1.
The first inequality follows by expanding the exponent, the second
by summing in bins j=⌊(1−Re ρ)log Y⌋ as in HighThreeFifths. Even if
the zero count is taken without multiplicity, multiplicities cost
O(1+j) per bin: at s=1+1/log(qT+3)+i Im ρ the standard real-part
partial fraction formula for the primitive L-function bounds
∑_{ρ'} Re(1/(s−ρ')) by O(log(qT+3)), using absolute convergence
and −ζ'/ζ to majorize the logarithmic derivative, Stirling for the
gamma term, and the same bound for the possible pole. The copies of
ρ each contribute 1/(Re s−Re ρ); all terms are nonnegative.
The extra 1+j is harmless in the convergent geometric series.

Use the Mellin shift in HighThreeFifths on this one block, now with
  |G_Y(s)| ≪_k min(1, ((1+Y|ξ|)/(1+|Im s|))^k)
on −1/2≤Re s≤2. The nontrivial zeros below real part 1/2 up to T cost
O(q T √Y log Y)=o(Y). The tail beyond T, summed over characters, costs
  ≪_k Y q T (log Y) Y^{−k δ/8}=o(Y)
for k>16/δ. The shifted-line total is
O(q(1+Y|ξ|)Y^{−1/2} log Y), and zeros at zero cost O(q).
Thus the character sum of absolute values before Gauss coefficients
is O_δ(Y). As in HighThreeFifths, after Gauss expansion, nonunit and
imprimitive corrections, this block costs
  O_δ(Y q^{-1/2} log L + √q L² + L²) ≪_δ Y Q^{-1/2} log L.
Summing over Y proves the bound. The shell proof of HighThreeFifths §2
then applies verbatim, including the common multiplier restriction.

Both exponents match: the minor-arc exponent 19/24=1−(5/12)/2
and the density exponent 12/5 permit the same conductor split up to
a fixed positive margin. Neither input here pays the exact endpoint δ=0.
