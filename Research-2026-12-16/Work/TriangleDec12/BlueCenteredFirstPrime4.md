# Centered triangle: first genuine prime layer, diagonal budget and off-layer separation

**Status:** paper proof only. Not a proof of the full signed estimate and not a claim that the first layer can be discarded outright. The exact unresolved cross term is given below. We use the localized (endpoint-free) Vaughan sum as in BlueCenteredTypeIIPowers.md.

Write L=log N; assume N sufficiently large, K≤k<2K, H=N/K≥L², U=V=⌊√H/2⌋. All statements below concerning uniform Schwartz tails assume K≥L^8. Put F(x)=φ(x)χ(L²x), with fixed Gevrey-2 cutoffs supported in [0,3/2] after multiplication, χ=0 below 1 and χ=1 above 2. Extend F by 0 on negative x. Take e(x)=exp(2πix), F̂(y)=∫F(t)e(−ty)dt. For a set of genuine primes I⊆(U,N/L²], define

    Y_I(k) = Σ_{p∈I} log p Σ_{d>U,r≥1} μ(d) F(dpr/N) e(kdpr/(4N)).

1. Exact reversal, Poisson, and retained centers.

For each p the sum with all d≥1 reduces to the singleton d=r=1 by Σ_{d|m}μ(d)=1_{m=1}; this singleton vanishes on the stated support. Consequently

    Y_I(k) = −Σ_{q≤Q} (N a_q/q) Σ_{j∈ℤ} F̂(Nj/q−k/4),
    a_q=Σ_{dp=q,d≤U,p∈I} μ(d) log p,    Q=U sup I.

There is at most one such representation for each q: a second prime p'≠p would divide d<p'. In what follows take Q≤N. Only j/q∈[1/(8H),1/H] need be retained. Outside this window |Nj/q−k/4|≥K/8; sample spacing N/q≥1. Indeed ∥F^(m)∥₁≪C^(m+1)(m!)²L^(2m), hence integration by parts with m of order √|y|/L gives |F̂(y)|≪exp(−c√|y|/L) for |y|≥L². Thus the error, even after any fixed polynomial losses and summing all q or k, is O_A(N^(−A)) for every A. With only smooth cutoffs one can instead take both K and the later separation distance ≥N^ε for fixed ε>0.

Reduce j/q=a/t in the retained window. Then t≥H (since a≥1), t≤Q. There are at most ⌊t/H⌋ allowable positive numerators, with no +1 loss. For each reduced a/t the total coefficient is −N c_t, independent of a, where

    c_t = Σ_{m≤Q/t} a_{tm}/(tm).

Note the crucial prime label: whenever a_{tm}≠0 and t|dp, t≥H>U≥d forces p|t. Thus t uniquely determines the prime p>U even if several m occur, because t|dp and d≤U. No retained rational can be common to two disjoint prime sets.

2. First prime layer I₀=(U,16√H]∩{primes}.

Here Q≤8H, so each t has ≤8 multiples and ≤8 numerators. By Cauchy and the fact that for fixed q at most eight t=q/m can contribute,

    Σ_{H≤t≤Q}|c_t|²
      ≤ 8 Σ_t Σ_{m≤8,tm≤Q}|a_{tm}|²/(tm)²
      ≤ 64 H^(−2) Σ_{q≤Q}|a_q|²
      ≤ 64 H^(−2) U Σ_{p≤16√H}(log p)²
      ≪ log(2H)/H,

using only Chebyshev Σ_{p≤x}log p≪x. Also Σ_{a/t}|c_t|²≤8 Σ_t |c_t|² by the numerator count. All estimates remain valid for a subset of I₀.

There is no logarithmic Schur loss. Periodize each retained F̂(Na/t−k/4) by shifts jN. The additional j≠0 are O_A(N^(−A)) since |Na/t−k/4|≤K≪N and all weights are polynomially bounded. Poisson gives the retained sum with its factor −N as

    −Σ_{n≥1} F(n/N) e(kn/(4N)) Σ_{a/t} c_t e(−an/t)  + O_A(N^(−A)).

Enlarge the k square sum to all k modulo 4N for the displayed polynomial. Since n≤3N/2, Parseval has no wraparound. Distinct reduced fractions have circle distance ≥1/Q². The classical additive large sieve now gives

    Σ_{k∼K}|Y_{I₀}(k)|²
      ≪ N(N+Q²) Σ_{a/t}|c_t|²
      ≪ NK (1+H²/N) log(2H).

No assertion Q²≤N is needed; Q²≤N follows from H≤√N/8, and H≤√N still gives only a bounded factor. For H>√N retain (1+H²/N); this argument does NOT deliver the desired uniform band saving there. For H≤√N and bounded weight |W|≪1, the sum of absolute self-products Σ_{k∼K}|W(k/K)Y_{I₀}(k)²/k|≪N log(2H), totaling O(N log² N) over dyadic H. If all that is known for another layer is energy O(NK log² N), naïve Cauchy on cross products loses up to √log N after summing. Self control alone is not removal.

3. Cross products with different primes.

Let I₁ consist of primes 16√H<p≤P* with P*=N/(4 H^(3/2)L^8); ignore this interval if empty. The denominator ceilings are Q₀≤8H, Q₁≤N/(8HL^8). The singleton and Q≤N checks are automatic. By the prime label, every pair of retained centers from different layers has

    |Na/t−Na'/t'| ≥ N/(Q₀ Q₁) ≥ L^8.

At every k at least one of their F̂ arguments has magnitude ≥L^8/2, so the product is O_A(N^(−A)) even after all polynomial counting and weights. The entire cross term Y_{I₀}Y_{I₁}, with or without phase or conjugation, is therefore negligible. This disjoint prime range is nonempty numerically when H<√N/(8L⁴) (the presence of an actual prime is not needed). More generally the argument works whenever U² sup(I) sup(J)≤N/L^8 for disjoint sets I,J in the stated range.

4. What remains.

This does not control the cross term with p'>max(16√H,P*). Its cofactor n/p' is ≤6 H^(3/2)L^8 by n≤3N/2. Here prime labels still distinguish exact rational equality after reduction when the denominator conditions apply, but the separation need not exceed the Fourier width; singleton terms also reappear for p'>N/L². Neither is dropped. No conclusion for the full Λ layer, the higher-power interactions, or the full frozen triangle is claimed.

## 5. Stronger result in the small-H range: the cross with the *whole* centered X

This paragraph replaces the residual warning of §4 only for the first prime layer paired with the full centered X, not for arbitrary weights replacing X. No conjecture on primes in progressions is needed. Assume L²≤H≤N^(1/6), K=N/H, W a fixed smooth function compactly supported in (1,2), and write V(u)=W(u)/u extended by zero off (1,2). Let

    X_k=Σ_{n≥1} (Λ(n)−1) F(n/N) e(kn/(4N)),  Y_k=Y_{I₀}(k).

Then unconditionally

    |Σ_{k∈ℤ} (1/K) V(k/K) i^(−k) X_k Y_k| ≪ N log(2H).          (5.1)

In particular replacing X_k² by (X_k−Y_k)² in this signed smooth band costs O(N log(2H)) by (5.1) and §2. This is a statement about the full centered square; it does NOT bound the absolute sum of all separate long-prime interactions.

### 5a. An additive mean at small reduced numerators

For any real or complex G supported in [0,1], bounded in sup and total variation by an absolute constant, put

    S(a/t) = Σ_{n≥1}(Λ(n)−1) G(n/N)e(an/t).

For H≤t≤8H (integers), uniformly in reduced numerators,

    Σ_{H≤t≤8H} max_{(a,t)=1} |S(a/t)| ≪ N.                     (5.2)

Here H≥L² excludes t=1. The minus-one part is O(t) per modulus by partial summation of a geometric progression (distance to an integer ≥1/t), hence O(H²) total. The nonunit Λ terms are supported on powers of primes dividing t, and cost ≤ω(t)L≪L² per modulus. On units expand e(an/t) in Dirichlet characters. Each induced character χ modulo t has primitive conductor r|t and primitive source χ*. The Gauss coefficient has modulus at most √r/φ(t), since (a,t)=1. In detail if t=rm, inclusion-exclusion for coprimality with m, followed by summation over all lifts mod r, annihilates all divisors d|m except d=m: the inner lift sum contains Σ_{j mod m/d} e(aj/(m/d)). The surviving factor is μ(m) times a character value on m (zero if (m,r)>1) times a primitive Gauss sum of modulus √r. This formula includes r=1. Replacing χ by χ* in the n sum costs O(L²) per character since only prime powers on extra primes are removed. Even summing this error with the crude bound √t/φ(t) over all φ(t) characters costs O(H^(3/2)L²) overall.

For any Y>0, Σ_{Y≤m≤8Y}1/φ(m)≪1: if Y≥1 expand m/φ(m)=Σ_{d|m} μ²(d)/φ(d) and use Σ_d μ²(d)/(dφ(d))<∞ by the Euler product; if Y<1 the range has m≤8. As φ(rm)≥φ(r)φ(m), summing over all t divisible by r gives Σ_{t∼H,r|t}1/φ(t)≪1/φ(r). The primitive principal term r=1 thus contributes O(N) by Chebyshev, not O(N log H). Partial summation for the remaining terms reduces them to

    Σ_{2≤r≤8H} (√r/φ(r)) Σ*_{χ mod r} max_{y≤N} |ψ(y,χ)|.

For r≤L^20 use Siegel–Walfisz with exponent 40 on y≥√N (the power 40 absorbs the constant comparing log y and log N), and Chebyshev below √N. This portion is O(N), with an ineffective constant. For R<r≤2R, R≥L^20, use Akbary–Hambrook, Theorem 1.2, equation (1.1), https://arxiv.org/pdf/1309.2730, which states Vaughan's primitive character mean with logarithmic factor L^(7/2). On multiplying the estimate by R^(−1/2) one obtains

    ≪ L^(7/2) [N/√R + √N R^(3/2) + N^(2/3)R + N^(5/6)√R].

The first term sums geometrically to O(N), and all the others do as well for R≤8N^(1/6). This proves (5.2). All estimates are uniform in a, including the contribution of any possible exceptional real character. No GRH or distribution hypothesis on additive phases is assumed.

### 5b. Correct freezing of the discrete kernel and its endpoints

Use the unperiodized retained expression of §1 on the support of V. The discarded terms cost O_A(N^(−A)) in (5.1) by |X_k|≪N (Chebyshev). In this entire section c_t is the first-layer coefficient only. Since t≥H, it has at most 8 multiples and |a_q|≤log(16√H), giving |c_t|≪log(2H)/H. There are ≤8 numerators per t, and Σ_{a/t}|c_t|≪log(2H). Neither zero numerators nor t=1 are possible. For each retained center write x=Na/t and k₀=4x, not necessarily integral. Replace V(k/K) with V(k₀/K) inside the sum over *all* integer k. V is globally Lipschitz including both edges; if k₀ lies outside the support, the frozen coefficient is zero and the same error estimate applies. Uniformly in x,

    Σ_{k∈ℤ}|k−k₀| |F̂(x−k/4)| ≪ L⁴,

by ∥F∥₁≪1, ∥F'''∥₁≪L⁴ from the transition interval of length O(L^(−2)), and summing the resulting inverse-square tail. Therefore the entire freezing error is

    ≪ N² K^(−2) L⁴ Σ_{a/t}|c_t| ≪ H² L⁴ log(2H) ≪ N.

No extension of an unfrozen approximation outside its original k support is used: V(k/K) is already zero there, and the displayed difference estimate controls the new tails. There is no division by the potentially small k in those tails.

For v=n/N−1 on the support of F(n/N), discrete Fourier inversion at quarter spacing gives

    Σ_{k∈ℤ} F̂(x−k/4)e(kv/4)
      = 4 Σ_{j∈ℤ} F(4j−v)e(−x(4j−v))
      = 4F(1−n/N)e((n−N)a/t).

Indeed v∈[−1,1/2] and supp F⊆[0,3/2], so only j=0 can occur. Thus the frozen term is exactly

    −4H Σ_{a/t} c_t V(4Na/(tK)) e(−Na/t) S(a/t),

with G(u)=F(u)F(1−u). The cutoff product is supported in [0,1], has uniformly bounded sup and total variation because ∥F′∥₁≪1 (the scaled first derivative has bounded integral, not merely bounded pointwise size). By (5.2), the ≤8 numerators per t and H|c_t|≪log(2H), this proves (5.1). The original i^(−k) and the lack of conjugation of X are essential in the displayed inversion.

Only primes U<p≤16√H are peeled. Their reversal singleton is exactly zero as p≤16 N^(1/12)=o(N/L²). The remaining square retains all other frequencies and all singleton terms not covered by this support check. In particular the result does not eliminate the whole Type II prime tail.

## 6. Audited enlargement, with *one* sum over p,e, not a log per block

Keep the hypotheses of §5 (L²≤H≤N^(1/6)). For any P>U with T=UP≤N^(1/3)/L^12, put I=(U,P]∩{primes} and Y=Y_I. In fact the following estimates need only L²≤H, K≥L^8, and the displayed T bound. The signed cross with the whole X is O(N(1+log(P/U))). The absolute self budget is O(N(1+log²P−log²U+log P)). Thus an admissible explicit enlargement of the first layer is

    P=min(N^(1/3)/(U L^12), exp(sqrt((log U)²+10L))).

It is understood that an interval with upper end ≤U is empty. In the §5 range the choice contains the entire previous first layer for large N. This gives O(NL) per K, hence O(NL²) across all dyadic K. For H≤exp(√L) this reaches at least exp(√L). For log H comparable with L the upper/lower ratio supplied by this absolute self budget stays bounded. No claim is made that the remaining layers have small total.

Proof. As P≤T=o(N/L²) all reversal singletons here vanish. Retained t have the unique form p e, p∈I, e≤U<p, t≥H, and now each t can have many numerators. The coefficient is exactly

    c_{pe} = μ(e) log p / (pe) · B_e(U/e),  B_e(x)=Σ_{m≤x,(m,e)=1} μ(m)/m.

Indeed the only possible small cofactor is d=e m≤U. For uniform summation one has, for j=1,2,

    Σ_{e≤U} |B_e(U/e)|^j / φ(e) ≪ 1.                          (6.1)

Let M₁(x)=Σ_{n≤x} μ(n)/n, zero for x<1. The classical PNT with de la Vallée Poussin remainder and partial summation give M₁(x)≪(1+log x)^(−3) for x≥1. Finite Dirichlet convolution gives B_e(x)=Σ_{rad(d)|e} M₁(x/d)/d. For j=1 use the triangle inequality; for j=2 Cauchy gives |B_e(x)|² ≤ ζ(3/2) Σ_{rad(d)|e} d^(−1/2)|M₁(x/d)|². For fixed d restrict e to dyadic ranges U/(2^(b+1)d)<e≤U/(2^b d); the sum of 1/φ(e) there over rad(d)|e is O(1/φ(rad d)) by §5a, while the M₁ factor is O((1+b)^(−3j)). The sum over b converges, as do both Σ_d d^(−s)/φ(rad d) for s=1 and 1/2, by Euler factors 1+O(p^(−1−s)). This proves (6.1).

For the self budget periodize and use the large sieve as in §2; T²≤N. With at most t/H numerators, the coefficient square sum is at most

    H^(−1) Σ_{p∈I} (log p)²/p Σ_{e≤U} |B_e(U/e)|²/e
        ≪ H^(−1) (log²P−log²U+log P).

Here and below the prime sums use Chebyshev on dyadic intervals or partial summation. The claimed self estimate follows after dividing by K. In particular no pointwise bound for the coprime Möbius sum is charged per e or per t.

For the full cross use §5b. Crude |B_e|≤1+log U gives Σ_{a/t}|c_t|≪TL²/H, so the freezing error is O(THL⁶)=o(N), since T≤N^(1/3)/L^12 and U²≤T, H≪U². After freezing the absolute cost is at most a constant times

    Σ_{t=pe} (log p)|B_e(U/e)| max_{(a,t)=1}|S(a/t)|,

because at most t/H numerators cancel the factor H/t exactly in this upper bound. For the conductor-one term the cost is

    ≪ N Σ_{p∈I} log p/(p−1) Σ_{e≤U} |B_e(U/e)|/φ(e) ≪ N(1+log(P/U)).

For all other terms use the crude multiplier O(L²) once and sum over all t≤T. The minus-one, nonunits and character replacement errors then cost O(L²(T²+TL²+T^(3/2)L²))=o(N). For the induced nonprincipal terms use Σ_{t≤T,r|t}1/φ(t)≪L/φ(r), losing at most one logarithm relative to §5. The Vaughan mean bound in §5a now has total logarithmic exponent 13/2, not 7/2. To compensate at the top end impose T≤N^(1/3)/L^16 instead of L^12 if this crude full sum is used. Alternatively, and this proves the range as stated, keep the sharper factor 1+log(T/R) on each dyadic primitive conductor R<r≤2R. For the increasing three powers R^(3/2),R,R^(1/2), the factors (1+log(T/R)) sum geometrically against these powers with no extra log. Their cost is at most

    O(L^(11/2) [√N T^(3/2) + N^(2/3)T + N^(5/6)√T]) ≪ N.

The decreasing term N/√R, for R≥L^20, costs O(N L^(13/2−10)). Smaller nonprincipal conductors use Siegel–Walfisz as in §5. This establishes the cross estimate without any per-prime or per-denominator logarithmic multiplicity.

Limitation. If P is a fixed positive power of N far above U, the present estimate for Σ(log p)²/p can be as large as order L² on each band, whereas O(L) suffices. A bound on the cross with X alone does not remove that self term. Beyond the conductor range or this self-budget range we claim no reduction.

