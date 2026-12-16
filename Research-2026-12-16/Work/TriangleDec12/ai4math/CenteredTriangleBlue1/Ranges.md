# Centered triangle: control of the outer frequency ranges

These are mathematical estimates, not claims of Lean completion. Neither the RH short-interval bounds nor the prime-pair upper-bound sieve is asserted to be a formalized theorem in the frozen Mathlib. All constants may depend on the fixed cutoff. Use RH only as indicated.

Write e(x)=exp(2πix), M=4N, z(n)=Λ(n)−1 for n≥1 and zero otherwise, f(n)=φ(n/N), with φ bounded Lipschitz, identically one on [0,1] and zero on [3/2,∞). Write X(k)=Σ f(n)z(n)e(kn/M).

## Discrete Gallagher without sampling loss

For 1≤K≤N set h=⌊N/K⌋ and S(t)=Σ_{j=1}^h f(t+j)z(t+j). Only 1−h≤t<3N/2 occur, a span shorter than M. Discrete Parseval on Z/M gives

Σ_{|k|≤K}|X(k)|² ≤ (π² M/4h²) Σ_t |S(t)|²,

since the multiplier Σ_{1≤j≤h} e(−jk/M) has modulus at least 2h/π when h|k|≤N, including the limiting value h at zero. No continuous-to-discrete interpolation is needed.

For RH use Goldston–Yang (https://arxiv.org/pdf/1601.06902) Lemma 6 (6.3),(6.4). E(t)=ψ(t)−t for t≥0. For 0≤s<1 and integer u, E(u+s)=E(u)−s. Hence Σ_{u≤x}|E(u)|² ≪ (x+1)² and Σ_{0≤t<2N}|E(t+h)−E(t)|²=J(2N,h)≪Nh log²(4N/h). For t<0, S(t)=E(t+h) on the support, contributing ≪h². For t≥0 summation by parts yields

S(t)=f(t+h)(E(t+h)−E(t))+Σ_{j=1}^{h−1}(f(t+j)−f(t+j+1))(E(t+j)−E(t)).

The latter term contributes at most O(h²/N²)Σ_{0≤u≤3N} |E(u)|²≪h² in squared norm by Cauchy and Lipschitz. Thus the frequency energy is ≪NK log²(2K), including the smallest and largest K. Summing dyadically gives Σ_{1≤k≤K}|X(k)|²/k≪N log³(2K), reaching the target for K≤exp((log N)^(2/3)).

## Upper range

Parseval and Chebyshev give Σ_{k mod M}|X(k)|²≪N² log N. This alone treats k≥N/log N. For k≥N/log²N use the standard unconditional Selberg upper-bound sieve for prime pairs to get, for 1≤d≤N,

Σ_{1≤n≤2N} Λ(n)Λ(n+d) ≪ N σ(d),  σ(d)=∏_{p|d, p>2}(1+1/(p−2)).

Indeed the prime terms are covered by the twin prime upper bound uniformly in d (odd d forces a prime 2), and higher powers cost O(√N log³N). Summing the divisor expansion gives Σ_{1≤d≤h} σ(d)≤h∏_{p>2}(1+1/(p(p−2)))≪ h. There are O(√N log N) higher prime powers ≤3N, each product costing at most log²(3N). Use |z(n)|≤Λ(n)+1: the single-Λ and constant terms cost O(N) per shift by Chebyshev, and the diagonal costs O(N log N) since Λ(n)≤log(3N). Expansion of Σ_t |S(t)|² with at most h copies of each shift, bounding off-diagonal terms absolutely and using Chebyshev on the diagonal, gives ≪Nh log N + Nh². The dyadic band K/2<k≤K costs ≪N(log N+h) after weighting by 1/k, summable to ≪N log²N for h≤O(log² N). No conjecture on pair correlation of zeta zeros is used here.

## Exact kernel and unresolved band

A periodic mask H can be taken with H(1)=1 and H(s)−H(s+1)=δ_N(s)−μ(s), where μ is the law of 3N plus six independent uniforms on {0,…,⌊N/6⌋}, reduced modulo M. As a+b∈[2,3N) on the support, H(a+b) equals the sharp triangle cutoff. For d=min(k,M−k)>0, |μ̂(k)|≤min(1,(12/d)^6) by geometric summation. Thus Σ_k X(k)^2 Ĥ(k)/M, with Ĥ(k)=Σ_s H(s)e(−ks/M), gives the desired triangle. The DC and μ terms cost ≪N by the preceding RH energy estimate and Parseval for d>N. For 1≤k≤M/2,
1/(M(1−e(k/M)))=i/(2πk)+O(1/M).
The residual costs O(N log N) by Parseval. Pair conjugate modes; frequency M/2 costs at most O(N log N). Hence it suffices to bound

|Σ_{exp((log N)^(2/3))<k<N/log²N} Im(i^(−k)X(k)^2)/k| ≪ N log²N.

No such middle estimate is claimed. Naive four-residue differences do not save: for a pair with q=e((a+b)/4N), the multiplier Σ_{j=0}³(−iq)^j equals 4 on a+b=N, and Δ^r applied before modulation multiplies by (q−1)^r, of magnitude 2^(r/2) there. The imaginary part itself vanishes exactly on the diagonal, but on a+b−N of order N/K it need not be small. A signed comparison of the two sides, not an unsigned local energy estimate, is still needed.

