# Centring two right colours kills the remaining unrestricted principal comb

This is a variant of AH_SpectralLocalCRT, not an estimate for the
unchanged one-colour masks. Under the same high RH and gap assumptions,
it leaves only the nonprincipal term of LocalCRT (2) in the full
r∤ka'c'lA sector with (q,r)=1, up to O(δ)+o_δ(1). All changes below
are made **before** decomposing the original statistic. They preserve
its required limit 1 under strong AH.

## 1. Exact choices on the integer samples

Use one fixed left colour and two disjoint nonzero smooth right
colours f₁,f₂ in .360<β<.364, the first strictly to the left of
the second, normalized by ∫βf_i(β)²dβ=1. Put A_i=∫f_i²; then
A₁>A₂. Take the linear combination of the two entire statistics with

    λ₁=−A₂/(A₁−A₂),   λ₂=A₁/(A₁−A₂).

Thus Σλ_i=1 but Σλ_i A_i=0. Each statistic separately has limit 1
under strong AH by AH_NewObservable, so this same necessary value
holds after combination. There is no positive definiteness claim
for the new right colour. The fixed constants need not be small.

Make three choices on the right side only. Keep the a' truncation V
and lower a'x' taper exactly as in EulerAppendix. For each r, β=u_r,
sample the independent U cutoff at exponent v−β, where v has a fixed
smooth probability density in (.6392,.6398). This exponent belongs
to (.275,.28) for all our primes. Thus the upper mask in c'y' is
now Ψ(u_{c'y'}+β), with Ψ the cumulative distribution of v.
This is allowed in the exact identity of EulerAppendix §A at each
fixed r. All Type I estimates there are uniform: VU≤T^.56 and the
long scale exceeds T by a fixed power; varying U with r does not
differentiate the long variable. More explicitly one may estimate
each pairing with a Type I term by fixing its r and its short
divisor labels and the opposite integer product, as in §B. No
common cutoff across different primes is required in that argument.

Within this upper mask use log(ry') instead of log y'. Indeed,
at each fixed n=c'y' the difference in the convolution is
log r · Ψ(u_n+β) Σ_{c'|n} μ(c')=0, including n=1 since Ψ(β)=0.
This replacement does not modify the separate Type I terms.
Finally on the positive real continuation of y' use ρ₀(u_{y'}+β),
where ρ₀ is smooth, equals 1 on [.360,2.10], and is supported in
(.359,2.15). On every contributing integer sample y'≥1 and
u_{ry'}≤2+δ this is exactly 1, while throughout the extension
u_{y'}>−.005. The other three continuations are unchanged.
In particular the stationary cutoff withdrawal in LocalCRT and
all ratio estimates in AH_SpectralLocalCRT hold with the same
derivative hypotheses. The power corrections and the transfer of
the scalar statistic use exactly the NearFull hypotheses.

## 2. The unrestricted second term

The first term, the artificial r|y correction in the second term,
and the principal part of (2) are already O(δ)+o_δ(1) by
AH_SpectralLocalCRT: its proof allows any such uniformly smooth
fixed log profiles apart from Dδ. In the second term of LocalCRT (1)
we can now take unrestricted y, restore the x,x' combs and set y'=z/r.
As before all fractional comb corrections have at least one factor
r^−1/2 in addition to (r−1)^−1. Removing the residual restrictions
r∤a'c'A also costs o_δ(1) by the same local ζ multipliers. Replacing
(r−1)^−1 by r^−1 costs o_δ(1) by absolute summation of the difference
against the uniformly bounded ratio estimates at fixed δ.

The surviving two integer products are

    U=pac u y,                 V=a'c'w z,

where u,w are the ordinary comb samples. The right arithmetic weight
apart from its two colour profiles and Dδ is now proportional to

    μ(a')μ(c') u_z χ_.28(u_{a'}) ℓ_.28(u_{a'w}) Ψ(u_{c'z}) ρ₀(u_z)

times the ordinary w extension and other β-independent factors.
This exact absence of β is why the logarithm, upper cutoff, and
continuation were changed together. The two colour profiles and
the normalized short-prime logarithm give, with s=u_V−2,

    H_T(s)= Σ_i λ_i Σ_{r prime} (β/r) f_i(β) f_i(β−s).

Here the second colour argument is 2−u_{V/r}=β−s, not 2−u_V.
By partial summation and the PNT this tends in every fixed smooth
norm to H(s)=Σ_i λ_i ∫ f_i(v) f_i(v−s) dv.
The error costs o_δ(1) as in AH_SpectralLocalCRT §2. We have
H(0)=0 and H'(0)=0 by integration by parts. Hence

    H(s)D(s/δ) = δ² Bδ(s/δ)

for compactly supported uniformly smooth Bδ, by Taylor's formula.
Fourier inversion costs O(δ²) in total variation. Its modulation
acts on the whole right product V, only translating that side's
height. The left Dδ on U likewise has bounded Fourier L¹ norm and
shifts only the entire left height. Cauchy on each height interval
allows different shifts of the two sides. The shift tails at fixed
δ are handled exactly as in AH_SpectralLocalCRT §2. Consequently
the unrestricted second term has limsup O(δ²).

The combined conclusion pertains to the full (q,r)=1 projection in
the simple-r sector of LocalCRT. It does not estimate the remaining
nonprincipal Gauss double comb, the r|q projection, or the other
arithmetic sectors. This is a paper calculation, not a Lean theorem.

