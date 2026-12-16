# Arithmetic dual XXII — deleting a whole prime band and isolating its exact two-prime boundary

Use SmoothFactors and Transition, for either fixed actual C_hi or C_mid, with p,c,w,F,Y,X,Z and functional A exactly as there. Transition has already been proved for arbitrary bounded masks in p,c,d only. Here begin again from the full divisor representation (1) of SmoothFactors — **not** from (3) after its second deletion.

Choose
   K=Tc T^(−ε/4),       A₀=2X/K=2p T^(ε/4),       B=√Y=T^(1−ε/4).
Then A₀<B<K<Y and K²>2X for large T. Also
   A₀³/(2X)=4 p² T^(3ε/4)/(Tc) ≥ 4 T^(.08+3ε/4).
The earlier proof of (1) applies to this K since only K²>2X, K<Y are needed, with the same proper-power error. The lower truncation d≤K is harmless by Transition, or Poisson with (X/d)/p≥T^(ε/4). Define the moving open band S=(A₀,B).

## 1. Removal with hard or smooth prime masks

Let d_S be the entire part of d on primes in S. For **any** bounded function M_{p,c}(d_S), the value of
   Σ_{d|N, P⁺(d)≤K} M_{p,c}(d_S) W_C(d,N)                          (1)
is exactly M_{p,c}(1) F(u_{N_{>K}}) for N≤2X. In particular the sum over d having a prime in S gives zero, before the lower d truncation. The same is true after the lower truncation up to the stated aggregate error in A. This allows the sharp empty-band mask and arbitrary smooth transitions supported inside the open interval, for instance ∏_{r|d} (1−ψ_{p,c}(u_r)) with 0≤ψ≤1 supported there. The masks may use valuations. They may not depend on m=N/d beyond d_S or impose further restrictions on the other factors of d.

Indeed, if N has an S-prime, no prime >K can divide N by A₀K=2X. Moreover N has at most two S-prime factors **with multiplicity** by A₀³>2X. For a fixed S-part of d, the complete β sum over all remaining primes divides out the corresponding phase in N^(−iξ/L). Thus all Fourier arguments after expansion belong to {u_j : j divides N_S}. Every such j≤N_S<B²=Y has F(u_j)=0. Explicitly if N_S=r², the three d_S choices 1,r,r² give
   F(2u_r),  F(u_r)−F(2u_r),  F(0)−F(u_r),
respectively. If N_S=rq for distinct primes, the four choices 1,r,q,rq give
   F(u_r+u_q),  F(u_q)−F(u_r+u_q),  F(u_r)−F(u_r+u_q),
   F(0)−F(u_r)−F(u_q)+F(u_r+u_q).
This covers the inclusion-exclusion corner also for coinciding primes. In the absence of S-primes equation (1) is the original identity. One can include the upper endpoint since F(u_Y)=0; the lower endpoint may be left out, as done here.

The previous deletion of components above √(2X) must not simply be stacked with this one: a prime q>√(2X) and a second r in S can give F(u_q+u_r)≠0 on their joint intersection. The missing intersection is accounted for next.

## 2. Exact signed remainder after the deletion

Let H_small be the sum of W_C(d,N) on d|N with P⁺(d)≤A₀. Then
   F(u_{N_{>K}}) = H_small − Σ_{A₀<r≤q, rq|N} F(u_r+u_q),          (2)
where both labels are prime, with q=r included **once**. In fact H_small=F(u_{N_{>A₀}}) by telescoping. If N has one prime above A₀, it is either above K or below the F gate; if two, both are ≤K, and the product is the entire rough part. No third such label is possible. On the support of the correction q≥B necessarily. This identity also computes in aggregate the d with at least one prime ≥B after §1, since the remainder of the allowed labels is precisely H_small. It is not an estimate that the correction is small.

One may remove d≤Tc·D from H_small for 1≤D=o(L) at cost O_ε(D/L) in A, by Transition, since the smoothness test depends on p,c,d only. In the correction the diagonal q=r costs O(T^(−3ε/4+o(1))) by the proper-power bound. More generally, a weaker power saving applies to any bounded summand restricted to r²|N, r>A₀: at fixed p the harmonic cost is ≪1/A₀, so after prime summation the total is O(T^(−ε/4+o(1))); the stronger −3ε/4 exponent applies specifically to q=r with r²≥Y.

## 3. Remaining true bilinear shape

For the correction write N=qrb, so 1≤b≤2X/Y≤2 T^(.30−ε/2), and
   A₀<r≤√(2X/b),       max(r,Y/r)≤q≤2X/(rb)≤K/b.
In particular b<p and q,r>p. Both primes are genuine, the two arms of Z are still paired, and no unit correction is necessary. At fixed b and p,c the two-group coefficients are a smooth test of u_q+u_r times w(qrb/X), retaining r≤q. On dyadic q≈Q, r≈R₁ with Q R₁≈X/b, a direct complete-residue Cauchy bound on the exponential part, even for rectangular coefficients of modulus one, is
   ≪ √(p Q R₁ (1+Q/p)(1+R₁/p)).
It follows by grouping each side by its residue, using the unnormalized finite Fourier norm √p and Cauchy on each progression. Smooth weights can be separated by Mellin inversion, and an order restriction can be inserted by a dyadic triangular decomposition at logarithmic cost. Even without that cost this only yields a relative p^(−1/2) when both lengths exceed p. The exterior p sum in A needs more. Thus (2) has removed a complete moving band in the original divisor expansion while exposing a true semiprime boundary, not treating those prime coefficients as independent random phases.

