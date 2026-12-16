# Joint drift cancellation and a genuine Type I reflected estimate

Paper proof under RH and the prime Selberg bound, not Lean. This concerns the completed unrestricted top square and the large-divisor remainder in AllScaleSmallDivisors.md. It does not assume that an estimate for a subbranch makes its cross against the entire remainder negligible.

## 1. Exact arithmetic cancellation, before any norm

Let L=log N, V=N^{1−δ}, 0<δ<1 fixed, N−N^{3/4}≤U≤N, θ=U/N. Use
    E(N/u;u) = Σ_{N/2<su≤U,(s,u)=1} μ²(s) log(N/(su))/s − Iρ(u),
    I=∫_{1/2}^θ log(1/x) dx/x,   ρ(u)=ζ(2)^{-1} ∏_{p|u} p/(p+1).
The sequence on 1≤x≤N is
    B_V(x)=Σ_{bu=x,u>V} μ(u) E(N/u;u).
For s≥1 put β_s=s/φ(s) and Z_s(n)=1_{(n,s)=1}(Λ(n)−β_s), with Λ the von Mangoldt function and Λ(1)=0. Take a random squarefree integer S with independent inclusion probabilities Pr(p|S)=1/(p+1) for each prime p≤N and no other primes. Then, exactly,
    ρ(u)=ζ(2)^{-1} 𝔼 1_{(u,S)=1},             1≤u≤N.
For every u>V and every s, including every outcome S,
    μ(u)1_{(u,s)=1}
        = −1/log u · Σ_{rn=u,(r,s)=1} μ(r) Z_s(n).                     (1)
Indeed μ*Λ=−μ·log pointwise by logarithmic differentiation of 1/ζ (or by elementary convolution); the subtracted β_s times Σ_{r|u} μ(r) is identically zero. Thus all deterministic progression-density terms cancel **at each u**, for the whole cofactor expansion, not term by term after isolating one large prime. The use of Λ including all prime powers and of n=1, with no (r,n)=1 requirement, is essential. The normalization β_s rather than 1 prevents a new spurious drift after splitting r.

Define T_{R,B} by substituting (1) into B_V, including the expectation, then keeping r≤R and b≤B. Explicitly with d=br the terms at x=dn are
    − μ(r) μ²(s) 1_{(r,s)=1} Z_s(n) log(N/(rsn)) / (s log(rn))
        for rn>V, N/2<srn≤U,
and
    + I μ(r) ζ(2)^{-1} 𝔼[1_{(r,S)=1} Z_S(n)] / log(rn)
        for rn>V.
Only 1≤dn≤N is used. This is an exact partition with its complement; the complete sum over all r,b is B_V. Individual T_{R,B} are **not** obtained by restricting the old prime expansion without recentering.

## 2. Results

Take integer 1≤h≤C N/L², 2h≤Y, M=N−j h, j=0,1,2. Write
    D_h f(i)=Σ_{0≤k<h}(f(i−k)−f(i−h−k)),
extending by zero below 1. Under RH, for every fixed B,R,
    Σ_{Y<i<M−Y}|D_h T_{R,B}(i) D_h T_{R,B}(M−i)| ≪_{δ,C,B,R} N h L.    (2)
This uses **all** s and the entire density subtraction. It costs O_{δ,C,B,R}(N log²N) after normalization by h and dyadic summation. It also holds with an arbitrary row subset and any of the three shifts, and is uniform in Y.

For growing 1≤B≤N^δ, 1≤R≤N^η with δ+η<1, there is a specific decomposition D_h T_{R,B}=F+P_lower+P_upper on indices 1,…,N. Its bounds are
    ‖F‖₂ ≪_δ √(NhRB),    ‖P_lower‖₂ ≪_δ L √(NhRB),
    ‖P_upper‖₂ ≪_{δ,C} √(NhRB).                                        (3)
If additionally B³(h+1)/N and B²V/N are sufficiently small, lower–lower pairs vanish exactly and (2) costs O_{δ,C}(Nh L R B). No growing power of N is absorbed into a logarithm here.

## 3. One centered box and the edge scalars

Use as input the prime Selberg energy
    Σ_{i≤Z} |Σ_{i−t<n≤i} (Λ(n)−1)|² ≪ Z t L²,    1≤t≤Z≤N,
with zero extension at n≤0. This is the raw estimate used by BlueCount.core_energy; the prime-only variant also suffices since higher powers have total mass O(√Z) and each point has box norm ≤√t. The ordinary RH pointwise bound for the same centered prefix is O(√Z log²(2Z)).

First take just z(n)=Λ(n)−1. A single term is sampled at physical multiples x=dn for A<n≤W, weighted by a differentiable or piecewise differentiable w(n) with
    |w|≪_δ 1/L,   |w′(t)|≪_δ 1/(t L²) + 1/(W L)
on the term's support. For the L part choose A=max(V/r,N/(2rs)), W=min(U/(rs),N/d), w=log(N/(rsn))/log(rn). Here n is comparable to W when the interval is nonempty. For the ρ part choose A=V/r, W=N/d and w=1/log(rn). Omit empty intervals. Clamp w to its endpoint values outside [A,W]. Put f(dn)=w(n)z(n) and f=0 at other positive integers.

The uncut length-h physical boxes ending at 1≤i≤dW have squared sum O_δ(Wh), including h<d. To check this, first omit w. The box at i ends at ⌊i/d⌋ with length ⌊h/d⌋ or ⌈h/d⌉, each endpoint of multiplicity ≤d. For h<d only h residues give length one. If h>dW, apply Selberg with length ⌊W⌋. Thus before the weight the norm is O(√(Wh)L). For w use summation by parts with terminal value w(⌊i/d⌋). The correction for the difference w(k)−w(k+1) is supported on at most h physical endpoints with i−h<dk≤i, each involving a partial sum of z with right endpoint k. For the 1/(k L²) derivative bound, RH gives a total norm
    ≪ √h Σ_{k≤W} √k L²/(k L²) ≪ √(Wh).
For the additional 1/(W L) derivative use instead summation by parts from the **other** end, after splitting w into a constant plus a function with derivative of size O(1/(W L)) and a function with derivative O(1/(t L²)). This split follows by separating the derivative according to the two upper bounds; both pieces have sup norm O_δ(1/L) after choosing zero integration constants. Equivalently, for the L weights alone the entire derivative is O_δ(1/(W L)) and for the ρ weights only the first bound is needed. For the smooth L weights the physical right-ended shorter boxes have norms O(√(W t)L) for 1≤t≤min(h,dW), and the clamped physical weight w(x/d) has increments O_δ(1/(dW L)); summing gives O_δ(√(Wh)). Here if h>dW, all additional summation-by-parts increments below 1 vanish.

For the lower cut v=⌊dA⌋ and upper cut e=⌊dW⌋ let C(t)=Σ_{1≤x≤t} f(x). For clarity, one can perform **both** cuts on boxes supported on 1≤i≤N using the following formulas, which never require the variance beyond W. Define
    γ_v=average_{v<j≤v+h} [C(j)−C(v)],
    γ_e=average_{e<j≤e+h} [C(j)−C(e)].
For these averages only, extend the uncut sequence past e using the same clamped weight and the same z. When h≤dW, all required boxes with endpoint ≤e+h now have norm O_δ(√(Wh)) by the same estimates with W replaced by 2W (the original Selberg input also holds up to 2N with comparable logarithm). A cut at a=v or e has a length-h box equal to zero before a, the uncut box after a+h, and C(i)−C(a) between. Subtract γ_a on that middle interval. Its sum of squared residuals is exactly
    h^{−1} Σ_{1≤t<h} Σ_{a+t<i≤a+h} |C(i)−C(i−t)|² ≪_δ Wh.
Subtract the two cuts; beyond e+h the two uncut boxes cancel. Taking the Haar difference leaves a remainder of norm O_δ(√(Wh)) and the two pulses
    γ_v R_v − γ_e R_e,    R_a(i)=1_{a<i≤a+h}−1_{a+h<i≤a+2h}.
RH and partial summation give |γ_v|+|γ_e|≪_δ √W L. If e=N the upper pulse never appears. For the L part, if e<N, then x>e in the average forces n>U/(rs), where the clamped weight is log(N/U)/log(U/s); thus |γ_e|≪_δ √W L · (N−U)/N. The ρ part always has e=N.

If h>dW, the ρ term is absent in this case since dW=N there. Keep the **whole** corresponding L term in F with crude norm O_δ(√(Wh)L), by RH partial summation and support length O(h). The loss vanishes upon summing s: this case requires s≥bN/(2h)≥bL²/(2C), and
    Σ_{s≥bL²/(2C)} L s^{−3/2} ≪_C 1/√b.

## 4. Exact coprimality errors, including the density term

For r coprime to s use
    Z_s(n)=z(n)+[1−β_s1_{(n,s)=1}]−Σ_{p|s,k≥1}1_{n=p^k}log p.
All estimates for z above remain valid after multiplying by the outside 1_{(r,s)=1}. Include the other two terms directly in F, without edge pulses.

For a fixed s the bracket has absolute interval sums ≤β_s τ(s) by expanding coprimality and cancelling the mean. On the L support the weight has sup norm plus variation O_δ(1/L). Thus every cut box costs O_δ(β_s τ(s)/L). At most O(Wh) endpoints can be nonzero (union of the translates of all W atoms), so the norm is O_δ(√(Wh) β_s τ(s)/L). The removed prime powers in a factor-two interval have total log weight ≤2Σ_{p|s} log p ≤2log s, giving norm O_δ(√h) after weighting, by the norm per atom. The factor-two condition holds because N/(2rs)<n≤U/(rs).

In the density part DO NOT estimate τ(S) by its unrestricted expectation. For any interval in [1,N] of length J, expansion over d|S bounds the bracket's sum by
    β_S [ Σ_{d|S,d≤N} 1 + J Σ_{d|S,d>N} 1/d ].
Independence gives, for every squarefree d, 𝔼[β_S 1_{d|S}]≪1/d: a prescribed prime contributes p/((p−1)(p+1))=p^{−1}(1−p^{−2})^{−1}, the others have factors 1+O(p^{−2}). Thus the expected displayed quantity is O(L), also with the outside restriction (r,S)=1. After partial summation against w and counting O(Wh) possible endpoints, the norm of the expected bracket contribution is O_δ(√(Wh)). Finally the expected sum of the removed prime powers through W is at most
    Σ_{p≤W} (log W)/(p+1) ≤ log W · (1+log W).
After dividing by L this is O(√W), giving the required norm by the atom bound again. These estimates use actual periodic errors, not heuristic independence of the prime values.

## 5. Summing and reflecting

For a fixed b,r the L terms have s>b/2, s<N^δ, W≤N/(rs), and carry a further factor ≤1/s. Dyadic summation uses
    Σ_{s≤Z} β_s τ(s) ≪ Z log(2Z).
Indeed expand β_s=Σ_{k|s} μ²(k)/φ(k), use τ(ka)≤τ(k)τ(a), and Σ μ²(k)τ(k)/(kφ(k))<∞. Consequently
    Σ_{b/2<s<N^δ} (1+β_s τ(s)/L) s^{−3/2} ≪ b^{−1/2}.
For the ρ term W=N/(rb) directly. The termwise norm bounds give O_{δ,C}(√(Nh/(rb))) for F and P_upper (using L(N−U)/N=O(1)), and at most L times this for P_lower. Minkowski followed by Σ_{r≤R,b≤B}(rb)^{−1/2}≤4√(RB) gives (3). This deliberately makes NO orthogonality claim about different dilations.

Each nonzero lower pulse starts strictly after ⌊αN⌋, where α=bV/N or b/(2s), and ends at most 2h later. For two such pulses to meet in reflection one needs α+α′≤1 (with equality impossible because the support starts strictly after the floors), and α+α′≥1−(6h+2)/N. For large N at least one α≥1/3, so it is b/(2s) with s≤2B. Since α<1, the distance to 1 is at least 1/(4B). The other α′ must then be ≥1/(8B), hence of the form b′/(2s′), s′≤4B², provided B² V/N and B h/N are sufficiently small. Now 1−α−α′, if positive, is at least 1/(4ss′)≥1/(32B³), impossible when B³(h+1)/N is sufficiently small. Thus P_lower against P_lower vanishes row by row, uniformly in the clip. All other self pairings are bounded by Cauchy using (3). This proves (2) and the stated growing-range variant.

## 6. What remains

Identity (1) covers every u, not just u with one prime factor. But (2) is only a bound for the specified Type I *self* term. Taking R=N^η and B=N^δ in the norm estimate costs an explicit RB; no implicit constant removes it. The range r>R includes n small, even n=1 where Z_s(1)=−β_s, as well as balanced rn. For small n, exchanging the variables does not supply prime Selberg for the moving μ(r); for balanced variables the missing input is cancellation across the shifted dilates of the centered sequence with the signed μ(r) weights. Crosses with these terms cannot be discarded. No result on the frozen theorem or claim that a polynomially long Type I range is settled is made here.
