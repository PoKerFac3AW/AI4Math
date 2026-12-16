# Simultaneous lift support, with the actual gcd and the conductor cutoff

This is an addendum to AH_SemiprimeAudit_LiftTail, AH_SpectralHighLift and AH_SpectralPhysicalGCD §4. Assume Dirichlet GRH. Use the same q=p s, h=s c t, m=t n primitive lift and write g=(c,n). All masks below are applied before any summation over that lift. On its nonzero terms (n,q)=1, so the physical gcd is exactly (h,m)=t g. The following statement includes the single q=p sector, the s>1 sector separately, or both.

Fix 0<η<.02. Let E(v) be a smooth cutoff in [0,1] equal to one for v≤η and zero for v≥2η. Let F(v) be smooth between zero and one, zero for v≤.5−2η and one for v≥.5−η. Then replacing each lift by the same lift times

     F(u_q−u_c) E(u_t) E(u_g)                                           (1)

costs o(1) jointly in the normalized sum at either GateConductor test, T→∞ for fixed ε,η. In particular the surviving terms have
   q>c T^(.5−2η),    (h,m)<T^(4η),    .20−2η≤u_s+u_c≤.30.
The mask may instead use the additional factor E(u_{tg}) with the same conclusion and then (h,m)<T^(2η). The signed −2 location on C_mid requires the further AH and ordinary RH hypotheses as in GateConductor, not for the replacement alone.

## Proof

Delete 1−F first, by AH_SpectralHighLift (1) with parameter η: any fixed smooth bounded function of u_q−u_c on the relevant compact rectangle may be separated by a single absolutely integrable Fourier transform after smooth extension, with all phases on q and c of unit modulus. The large-sieve proof there is uniform in these phases: c is never the long free leaf. This step does not require any mask on g or t.

Next apply LiftTail with F retained. In §3 there write s=a b. The new smooth test F(u_p+u_a+u_b−u_c) has a rapidly decreasing Fourier transform after a compact extension. At modulation |λ|≤T^.1, p and b acquire λ/L shifts, still negligible against the height ≍T used on the p leaf. For larger |λ| use the rapid tail before estimating, paying a fixed polynomial trivial bound on the finite original sums. As before f's separate C⁴ transform acts only on b and t. In §2 the fixed F merely changes the outer coefficient, since q and c are fixed when summing over the divisors a=p a₀. Hence multiplying by 1−E(u_t) costs a power saving by LiftTail. Smooth weights depending on t at fixed g, e.g. E(u_t) or E(u_{tg}), can similarly be retained with their derivatives bounded independently of g; no cutoff is differentiated on an arithmetic variable.

For 1−E(u_g) note that g is already fixed in the p∤a proof of LiftTail §3. The estimate there, with or without a saving from t, is
    T^o(1)/(a c g √U),  g|c,  U≈t.
Consequently g≥T^η gives at least a T^−η saving up to T^o(1), by summing τ(c)/c harmonically. In the p|a part the correction Σ_{a₀|s} still cancels for s>1: g depends on c,n but not on a₀, and restricting n only improves the absolute error count. For s=1 the trivial d integral estimate now counts n divisible by some g|c with g≥T^η. Its length O(N) is replaced by O(N τ(c) T^−η): indeed if g>2N there are no multiples, otherwise the number is O(N/g). This proves the desired saving even for U≈1. Finally an additional 1−E(u_{tg}) vanishes unless u_t≥η/2 or u_g≥η/2. Split by a smooth partition on u_t equal to one on u_t≤η/3 and zero for u_t≥η/2, retaining the shifted t test for each fixed g. In the p|a, s=1 proof, g is fixed once n,c are fixed. Both preceding estimates therefore apply. This order of operations is essential: the arbitrary sharp g mask is not inserted into the initial two-group large sieve.

