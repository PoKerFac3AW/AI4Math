# LocalCRT nonprincipal double comb becomes a genuine twisted Λ pair

Paper identity up to an arbitrary power saving, for a common alternative
continuation. No GRH, AH or zero-gap condition in the conversion itself.
It applies to LocalCRT (2), nonprincipal χ modulo the right prime r,
on exactly the selection r∤ka'c'lA used there. This is not an estimate
of that correlation. Write β=log_T r, L=log T.

## 1. Integer identity and endpoint design

Use .360<β<.364 and .10<u_p<.15. Use independent smooth averaged
Vaughan cutoffs as in EulerAppendix, but with these exponents:

                     upper V        upper U
     left             .41             .41
     right            .39             .18

Each density is supported in the open interval of length .005
immediately below its upper exponent. Write χ_v for the tail of
the V density, ℓ_v for the smooth taper 0 below v−.010 and 1 above
v−.005, and Ψ_u for the cumulative U density. The original Type I
exponent sums are ≤.97 and ≤.934 including the colours; no loss
arises in the original transfer of EulerAppendix or NearFull.

**On both sides** replace the lower taper by ℓ_v(u_{ax}+β), or
ℓ_v(u_{a'x'}+β) on the right. At a fixed original integer m=ax
the factor multiplying the taper is −Σ_{a|m} μ(a)χ_v(u_a).
Whenever the two tapers can differ, m≤T^(v−.005). For m>1 this
factor is then zero. For m=1 it is NOT zero, but both tapers vanish
because β<.364<.39−.010≤v−.010. This last inequality is essential;
leaving the old right v=.28 would be incorrect. All other occurrences
of a,x in the original unprojected expression depend on m or are
identically one on the integer samples. Thus both replacements are
exact before any projection.

Extend the lower endpoints of x,x',y' smoothly to equal one for
log coordinates ≥−.365 and zero below −.375, retaining the original
y lower endpoint. All upper artificial cutoffs can equal one on
[0,3.5] with compact enlargement. The possible positive coordinates
on our samples are below 3.5 by the two product restrictions and these
lower endpoints. This continuation changes no integer sample.
Use the same continuation in every projected sector; one cannot
mix previously computed components for different continuations.
The Poisson recovery in LocalCRT remains valid: these lower scales
are fixed powers of T, so the arbitrarily high nonstationary decay
still pays for restoring both complete signed frequency axes.

## 2. Arithmetic identity after the two Gauss transforms

Use AH_NewObservable.LocalCRT (3) with this choice. Set
X=U/p=acuy and V=a'c'wz, so the real samples are
x=u/r, x'=w/r, y positive integral and y'=z/r. All u,w,y,z≥1
are covered. The two lower tapers now have exactly their ordinary
arguments u_{au} and u_{a'w}. The upper masks are Ψ_.41(u_{cy})
and Ψ_.18(u_{c'z}−β). The right logarithm satisfies

    Σ_{c'z=n} μ(c') log(z/r) = Λ(n)−log r · 1_{n=1}.

The second term is killed by the upper mask. The left convolution
is Λ(cy) after summing the factor pairs at fixed cy. The twist is
constant at each fixed U,V, including zero values on nonunits.
Therefore the two arithmetic factors are exactly the ordinary averaged
Vaughan Type II coefficients of X and V, the latter with U cutoff
multiplied by r. The log normalization gives one factor 1/L per side.

Write Dδ(v)=D(v/δ) and denote the common height weight including its
smooth truncation by W_T(t). The nonprincipal term equals, for every A>0,

    − Σ_r β f_j(β)/(r−1)² Σ_{χ mod r, χ≠χ₀}
        ∫ W_T(t) L_{p,χ}(t) R_χ(t) dt/T   + O_{δ,A}(T^−A),

where the notation L_{p,χ} includes the whole p sum, and

    L_{p,χ}(t) = Σ_{p,X} u_p f_i(u_p) f_i(2+β−u_X)
                    Dδ(u_{pX}−2−β) Λ(X)/L
                    conjugate χ(pX) (pX)^(−1/2−it),

    R_χ(t)     = Σ_V f_j(2+2β−u_V) Dδ(u_V−2−β) Λ(V)/L
                    χ(V) V^(−1/2+it).

The right argument uses 2β since both w/r and z/r enter the original
right long product. The full products have only one net β because
the right colour prime r is also present. No r-dependent oscillation
or hidden r power survives. The minus sign is the exclusion in (2).
Both Λ sums include prime powers.

## 3. Uniformly deleting the Type I terms

The Λ_U term is absent on both supports. In either of the two other
Type I terms fix the short divisor from μ_V or μ_V*Λ_U and split the
free integer into smooth dyadic scales D. The left free length is

    D ≫ T^(2+β−δ−.15−.82) ≥ T^(1.02+β),

and the right free length is

    D ≫ T^(2+β−δ−.39−.18−β) ≥ T^1.42.

Both exceed r T^1.01 by a fixed power uniformly for δ<.01.
At fixed height |t|≲T^1.01 the signed character on that leaf is
primitive nonprincipal modulo r, so residue-class Poisson has no
zero harmonic. For normalized smooth dyadic weights times the Mellin
phase, the h≠0 Fourier term is bounded by a fixed polynomial in T
times (r(1+|t|)/(|h|D))^B for each B, by ordinary integration by
parts. Logarithms have at most polynomial cost. Summing h and taking
B large gives arbitrary power decay, even after all remaining
polynomially many labels, characters and intervals. The bounds are
uniform before averaging the cutoffs. This justifies the simultaneous
replacement by Λ on both sides without a hypothesis on Dirichlet zeros.

## 4. Compatibility and remaining problem

For the unrestricted second term of LocalCRT (1), the ordinary
x,x' combs have integer m. The shifted tapers may thus be restored
by §1, and the right U threshold in the sampled convolution is again
multiplied by r. Its Type I exponent is ≤.39+.18+.364=.934.
The LocalCRTShift argument is compatible with these choices:
the right frequency is V there, not V/r, and the transfer to
−∫ f_j² uses strong AH. The ratio-block bounds of SpectralLocalCRT
are unchanged, since the altered cutoffs are fixed smooth log
profiles and each remaining integer leaf has polynomial size. One
may also take the two-colour linear combination of SpectralCentred
to annul that limiting colour mass.

For the two twisted factors above, ordinary orthogonality weights
a pair by (r−1)1_{pX≡V mod r}−1 on units. The identity does not
bound these actual near pairs or allow their replacement by an
independent congruence model. No full disproof or Lean proof is asserted.

