# A necessary mesoscopic excess of aligned gaps in the actual finite zero table

Paper corollary under RH. Keep the original hard shell, H, J, p_g and
l=log(2V) of SignedPhaseTable. For any real m≥1 put
  D(m)=∑_{g,u∈J} (1−m|g−u|)_+ Re(p_g conj p_u),
where copies of repeated zeros are separate indices. Then
  |B_V| ≤ C m D(m)/V + O(1),    D(m)≥0.                                     (1)
This is a one-sided test, not an equality for the signed shell.

Indeed put P(ξ)=∑_{g∈J} p_g exp(igξ). Fourier inversion applied directly
to H gives B_V=(2π)^{-1}∫ Ĥ(ξ)P(ξ)² dξ. As in SignedPhaseTable, |ξ|>1
costs O(1) by repeated integration by parts, and on |ξ|≤1 the transform
has modulus O(1/V). The nonnegative majorant
  w_m(ξ)=(sin(ξ/(2m))/(ξ/(2m)))²
is bounded below by an absolute positive constant throughout |ξ|≤1.
Its Fourier transform is 2πm(1−m|z|)_+, so
  ∫ w_m(ξ)|P(ξ)|² dξ = 2πm D(m).
No discretization, multiplicity loss, or change of the original list is needed.

Now suppose |tri(N)|≥b N λ² with b sufficiently large. AdditiveSaddle
(3), the per-shell O(l²) bound and the counting argument at the end
of SignedPhaseTable show that ≫b hard shells have the favorable signed
projection ≥c b λ. On EACH such shell, for EVERY real
  1 ≤ m ≤ c₀ b λ/l
(with c₀ an absolute sufficiently small constant), put Z=4πV. Then
  ∑_{g,u∈J, 1/log Z < |g−u| < 1/m}
       (1−m|g−u|) cos((g−u) log(N√(gu)/(2πV)))
       ≫ b λ V/m.                                                          (2)
To verify this, (1) first gives D(m)≫b λ V/m. All |g−u|≤1/log Z
including repeated copies cost O(Vl) by Montgomery's proved short-gap
count, OddLogRMS (3); this is absorbed by choosing c₀ small. For the
remaining pairs use the trapezoid rule on the derivative
−log(Nt/(2πV)) of the phase of p_t on [min(g,u),max(g,u)]. The next
two derivatives of this derivative are −1/t and 1/t². Since every
t≥V/λ² and |g−u|≤1, the error in the phase difference after replacing
the derivative by its endpoint average is O(λ⁴/V²). There are O(Vl²)
pairs of gap at most one by unit zero counts, so even the absolute
error is negligible. This proves (2). The upper bound on m is
nonempty for b sufficiently large since l≪λ; it is ≪c₀l by the
necessary l²≫bλ, so the interval of gaps has the indicated orientation.

For instance taking m=c₀ b λ/l forces the excess among actual gaps
  1/log(4πV)< |g−u| < C l/(b λ) ≤ C'/b.
The sum has size ≫Vl even after deleting the shortest pairs, and its
positive and negative cosine contributions must have the displayed
net bias. A bounded number of repeated clusters or a diagonal-only
calculation cannot supply this condition. Formula (2) is not a new
bound above the proved Fourier support of pair correlation. It is a
specific, simultaneous necessary positive bias for a putative peak;
no hypothesis about the actual signs outside that support was used.
