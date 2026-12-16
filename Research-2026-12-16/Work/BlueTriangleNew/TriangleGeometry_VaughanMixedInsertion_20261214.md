# Vaughan insertion for the mixed cofactor defect

Paper proof. No Lean check and no claim for the full centered triangle.

Let a=μ_(<=U)*Λ_(<=V), b(n)=(a*1)(n). The exact identity
Λ=Λ_(<=V)+μ_(<=U)*log−b+μ_(>U)*Λ_(>V)*1
follows from log=Λ*1 and μ*1=δ₁. Thus expanding both sides in the centered triangle includes the b-by-b term with positive sign. Restrict the two physical a-factors to n,m∈[M,2M] and the two unweighted cofactors to integer-ended I,J. Before any estimates this term is
Σ_(n,m) a(n)a(m) Σ_(d∈I∩Z,e∈J∩Z) 1_(nd+me<=X).
Replace each cofactor counting measure by its Lebesgue part plus its signed counting defect. The resulting four terms are the two-continuous term, the two separate one-coordinate discrete defects, and the mixed defect treated here. This locates the calculation inside an actual expansion of the triangle, with no replacement of a by arbitrary coefficients.

For ν_I=Σ_(d∈I∩Z)δ_d−1_I dt, the mixed coefficient is
K_(n,m)=−∫_(I∩{d: (X−nd)/m∈[L₂,U₂]}) {(X−nd)/m} dν_I(d),
where J=(L₂,U₂], and endpoints on the clipped interior make no contribution because the fractional part there is zero. With g=gcd(n,m) and P=m/g, split the clipped interval into: at most one fractional initial piece to reach an integer, a sequence of full (D,D+P] blocks, and at most one final piece shorter than P+1. Exactly, each full block contributes 1/2−{X/g}, and any boundary piece E contributes the signed difference
−Σ_(d∈E∩Z){(X−nd)/m}+∫_E{(X−nd)/m} dd.
The incomplete length controls their magnitudes only after isolating full-orbit cancellation. Consequently |K_(n,m)|≪(L g/M)+M for L=length(I). The physical triangle has no contribution past d=X/M on this block, so L can be taken ≤X/M (rounding an endpoint out by one incurs no actual sampled contribution and is immaterial to the bound).

The arithmetic bound |a(n)|≤Σ_(r|n)Λ(r)=log n is exact. For n,m∈[M,2M],
Σ gcd(n,m)=Σ_(d<=2M) φ(d) #{n in range: d|n}² ≪M²log(2M).
Hence the mixed defect of this localized true Vaughan term is
O(X log³(2M)+M³ log²(2M)).
For 2≤M≤exp((log X)^(1/3)), this is O(X log X) uniformly in U,V and the two bands. This is a one-log reserve relative to X log²X for this single block and this component only. A straightforward all-pairs dyadic accumulation within comparable physical scales reduces the permitted range; no accumulation or disparate physical scale claim is part of this note. The two continuous contributions are not at issue here; specifically, the continuous-by-continuous term and the two single-coordinate defects still need separate treatment, as do the other Vaughan pieces and the unresolved short-orbit signed bulk at large M.

