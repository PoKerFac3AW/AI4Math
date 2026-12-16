# Arithmetic dual IX — twisted sublattice reciprocity removes the length restriction on the inverted label

**Paper result.** For every fixed 0<η<1/10 the full nonprincipal contribution of conductors q≤T^(1/2−η) in AH_ArithmeticDual.LowConductors is O_{η,J₀,δ}(L^−J₀) for each fixed J₀>0, with L=log T. Unlike AH_SpectralConductors §1 this imposes **no bound on N=lA/g**. This applies to the genuine averaged bΛ × bΛ term and the common smooth extension, before any sharp selection on the dual integers. No RH or AH is required. The mechanism is that the two new indices and N have the **same character**, so their factors can be regrouped before two applications of the primitive large sieve. The remaining conductors q>T^(1/2−η) are not estimated here.

## 1. Both twisted combs

Use the notation of Principal §§1–2, with M=qJRSE, N=lA/g and M=kB/g, (M,N)=1. Let χ be primitive nonprincipal mod q, extended by zero at nonunits. We use e(z)=exp(2πiz) and denote the Gauss sum by G(χ). LowConductors (2) and its exact sublattice split give for this character the factor

    G(χ) μ(J)μ(E) RSE/φ(M) · χ(JN) conjugate χ(−E)
      · Σ_{b,d∈ℤ} conjugate χ(bd) ψ(RE b,SE d).                      (1)

No assumption of coprimality between q and M/q. No axis term is present. The exact twisted counterpart of Principal (3) is

    Σ_{b,d} conjugate χ(bd) ψ(RE b,SE d)
      = [J/(qE)] G(conjugate χ)^2
        Σ_{n,m∈ℤ} χ(−n)χ(m) e(JNmn/(qE))
            ∫P(JR n,y')e(−JS m y')dy'.                             (2)

Indeed the d comb with phase e(−d y/(qJR)) gives JR G(conjugate χ) χ(−n) at y=JR n. The b comb evaluates y' at Ny/M+b/(qJS); Fourier inversion in this coordinate gives JS G(conjugate χ)χ(m) at frequency JS m and the displayed arithmetic phase. The factor 1/M gives J/(qE). Both formulas are identities on the compact smooth real extensions. Negative physical height uses the conjugate convention and the same estimates.

For positive height t≈τ, the contributing saddles have m,n>0 and

    t₀=2π JNmn/(qE),    x₀=t₀/(2πk),    x'₀=t₀/(2πl),
    y=JR n,             y'₀=N n/(qSE).

As in Principal §2 the signatures cancel and exp(−it₀) cancels the arithmetic phase. The normalization is

    J/(qE) · √(2πt₀)/(T√(AB·JR n·kl·JS m)) = (t₀/T)/(gMN mn).

Consequently the character dependence after evaluation is

    [G(χ)G(conjugate χ)^2 μ(J)μ(E) RSE/φ(M)] χ(J) conjugate χ(E)
       · χ(Nmn) · (t₀/T)W(t₀/T)/(gMN mn),                           (3)

times the original smooth real weights and μ(a)μ(c)μ(a')μ(c'). In particular χ(−n) times conjugate χ(−E) has no remaining sign. The bracket is ≪ L^C √q/J by the elementary M/φ(M) bound.

Use the same height range T^.8≪τ≪T^1.01, smooth dyadic partition, and common logarithmic extensions as in Principal. The proof there gives a stationary error O_δ(τ^−1) times the absolute normalization without W, restricted to comparable t₀ and polynomial indices. For precision, the absolute total cost at a dyadic q≈K before the factor τ^−1 is O(K^(3/2+ε)L^C): sum 1/g,1/N,1/m,1/n and 1/(JRSE) with fixed divisor moments; for each q use ≤q characters, M=qJRSE in the denominator and ≤d₄(gM) outer factorizations. The q divisor cost is O_ε(K^ε). Thus the error is O(T^−.04) for sufficiently small ε, since K≤T^.5. Nonstationary pieces are negligible by arbitrary powers as in Principal, including nonpositive m and saddles outside the smooth cutoffs. This does not require a stationary approximation on the original long near-difference sum.

## 2. Separating the leaves without losing the sign

Fix g,J,R,S,E and the dyadic conductor K. Write the four labels of gN as (l,p,a,c)= (d_i w_i)_{i=1}^4, with ∏d_i=g, using the greedy gcd rule of LowConductors §3. Then ∏w_i=N. Restrictions (w_i,M)=1 reduce to (w_i,JRSE)=1 since χ(w_i) vanishes otherwise at q primes. Remaining coprimalities with d_i and later factors of g are fixed independently of q. The p label is either fixed or a prime variable; μ(d_iw_i) is μ(d_i)μ(w_i) with its coprimality restriction. The factorization of gM depends on q but not on the w_i. Its count is at most d₄(g)d₄(q)d₄(JRSE).

Expand the residual μ on w₄ (the c label) using the following finite Dirichlet identity. Put U=T^(.4), b=μ 1_{d≤U}, and write 1 for the constant sequence. On v≤T^3,

    μ(v)= Σ_{j=1}^8 (−1)^(j−1) binom(8,j) (b^{*j} * 1^{*(j−1)})(v).

Indeed the omitted remainder is μ*(ε−b*1)^{*8}, where ε is the Dirichlet identity; ε−b*1 vanishes through U, and U^8>T^3. The original cutoff bounds c≤T^3. Coprimality of w₄ with fixed moduli may now be imposed on each leaf separately. This identity is exact, not an assumption about cancellation in μ.

We now have positive integer leaves of total product Z=Nmn, all carrying χ in the same direction. The only nonsmooth arithmetic labels have length ≤T^.41: p, the a residual Möbius factor, and the truncated b variables. Every other leaf is a free integer with at most a fixed coprimality condition. On the saddle

    Z ≍ τ K E/J.

Use smooth dyadic blocks for the leaves; the number is O(L^C). For each block the remaining real factor, including the height cutoff at t₀ and the evaluated smooth masks, has bounded scaled derivatives after division by
    w_τ=(τ/T)min((τ/T)^12,(τ/T)^−20).
Indeed t₀ depends monomially on the variables, and the other weights are smooth fixed log profiles. Extend on a fixed larger box in the scaled leaf coordinates and use an absolutely summable Fourier series there. Its coefficients may depend on q and the outer M labels but have uniform rapidly summable majorants. Thus for each Fourier index the separated leaf sequences themselves are independent of q, with the possible q-coprimality imposed by χ alone. Dyadic endpoints and the truncation b are kept on each individual leaf. The same argument works on a fixed enlarged box for all q≈K: t₀/τ is bounded on contributing boxes and smooth cutoff derivatives remain bounded. The number of possible leaves is bounded absolutely.

## 3. Long free leaf

If any dyadic leaf length D≥T^(1−η), it is free. For a fixed coprimality modulus R₀ independent of that leaf, inclusion-exclusion and the Pólya–Vinogradov bound give

    |Σ_{v∈I,(v,R₀)=1} χ(v)| ≪ d₂(R₀) √K log(2K)

on any subinterval I. The bound follows also by Fourier expanding one primitive period via the Gauss sum and summing geometric series. Smooth weights with uniformly bounded variation after scaling are handled by partial summation. Here R₀≤T^C, hence d₂(R₀)≪_ε T^ε. Compared to the absolute cost in §1 we gain √K/D up to T^ε, giving O_ε(T^ε K²/T^(1−η))=O_η(T^(−η/2)) with suitably small ε. The long-leaf estimate may absorb fixed log losses. No arbitrary T^ε loss will be used for small conductors in the next step.
## 4. Rebalancing the two primitive sums

Write Z₀ for the product of the dyadic leaf lengths, so Z₀≍τ K E/J. If every leaf length is below D₀=T^(1−η), one can partition the leaves into two groups with products X,Y such that XY=Z₀ and

    min(X,Y) ≥ min(Z₀^(1/3), Z₀/D₀)=D_*.

An empty group with length 1 is allowed when D_*≤1. Otherwise if a leaf has length at least D_*, take it as one group, since it is at most D₀≤Z₀/D_*. If not, multiply until reaching D_*; that product is below D_*²≤Z₀/D_*. This decision uses dyadic lengths only.

For each separated term combine the two groups into two Dirichlet polynomials of the same character. With their reciprocal weights their coefficient square sums are ≪ L^C/X and L^C/Y by the ordinary fixed divisor moments (bounded support ratio within each group). Apply Cauchy to the sum over q≈K and primitive characters and use the primitive multiplicative large sieve on each group. This gives at most

    L^C √((1+K²/X)(1+K²/Y)).

Upper bounds on the q-dependent outside weights are uniform and can be taken before Cauchy. Multiplying the prefactor in (3), the 1/(gM) normalization, and the factorization counts, the cost at these fixed g,J,R,S,E and a fixed dyadic block is bounded by

    C_ε L^C w_τ · d₄(g)^2 d₄(JRSE)/(gJRSE) · K^ε
       · [ (1+K²/X)(1+K²/Y)/(J² K) ]^(1/2).                        (4)

Here one d₄(g) counts the greedy splits. There is no q in the sequences sent to the primitive large sieve. In particular no choice of grouping is made individually according to q or a prime divisor of q. The harmless powers of L can be increased independently of the conductor range.

Expanding the square bracket, its square-root argument is

    ≪ 1/K + K/(J²D_*) + K³/(J² Z₀)
    ≪ 1/K + (K²/τ)^(1/3) + T^(1−η)/τ + K²/τ.

For the middle term use J,E≥1 in K/(J² Z₀^(1/3)) and K D₀/(J² Z₀); the last term uses Z₀≍τ K E/J. The weight w_τ absorbs (T/τ)^(1/2) at low heights; summing the dyadic heights gives O(K^−1/2+T^(−η/3)). The sums over g,J,R,S,E with the displayed divisor weights cost only L^C. For example d₄(JRSE)≤∏d₄(variable) and each harmonic divisor moment up to T^C is a fixed log power.

Thus, choosing ε small in terms of η, the total over L^B≤q≤T^(1/2−η) is ≪ L^C(L^(-B/3)+T^(−η/5)). Choose B large in terms of the prescribed saving J₀ and apply LowConductors to the remaining nonprincipal q<L^B. This proves the stated theorem. The estimate is not a claim that all conductors can be discarded.

## 5. Boundary and sources

The principal unit-group projection is separate; in (1) every nonprincipal term vanishes on h=0 or v=0. The four-dimensional stationary computation uses the full positive-integer label set and the same smooth real extension as Principal; it is not a pointwise approximation to an incomplete progression. The new argument is analytically independent of the two small-conductor conditions N<T^(1−η) and Q≤T^(1−η) in earlier large-sieve bounds. It does not transfer through arbitrary frequency selections after Poisson. For conversion back to θ retain the assumptions in NearFull.

The large-sieve input is the same classical primitive character inequality as AH_SpectralConductors §3 (Google DeepMind formal-papers, PaperLib/NumberTheory/Sieve/BilinearLargeSieve.lean, rectBilinear_largeSieve_le, with dyadic totient conversion as there). The Möbius twist input at very small q is in LowConductors. The two combs, balancing, and uniform error estimates above are paper arguments, not Lean-certified.

