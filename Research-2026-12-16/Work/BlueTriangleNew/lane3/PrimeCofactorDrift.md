# Prime-cofactor branch at all lengths: explicit drift and rectangular edge pulses

Paper proof under the already used prime Selberg variance. This concerns the fully completed denominator sum P with N/2<q≤U≤N, no coprimality between the two denominators. It does not claim that the separated drift is small. The endpoint correction here is a signed **rectangular** pulse of width 2h, not a triangular kernel.

## 1. True branch

Fix m≥2, N≥m² sufficiently large. Keep q with a prime p>N/m. It is unique and q=rp, r<m, p∤r. For 1≤n≤N, c_{rp}(n)=c_r(n)(p1_{p|n}−1) and μ(rp)=−μ(r). If n=bp then b<m and c_r(n)=c_r(b). Hence this branch of P(n) is exactly
    Z(n) − Σ_{r,b<m} c_{rb} · 1_{a<n≤e} 1_{b|n}1_{n/b prime} log(Nb/(rn)),
where the indices start at 1, c_{rb}=μ(r)c_r(b)/r (just a coefficient, not a Ramanujan sum with modulus rb),
    a=⌊max(bN/m,bN/(2r))⌋, e=⌊min(N,bU/r)⌋,
and terms with e≤a omitted. Here
    Z(n)=Σ_{r<m} μ(r)c_r(n)/r · Σ_{p>N/m, N/2<rp≤U} log(N/(rp))/p.
Z is periodic with fixed period depending on m, of bounded size O_m(1) by the harmonic sum. On i≥2h+1 the Haar difference of Z is O_m(1), by cancelling complete periods (including the constant component).

Set θ(j)=1_{j prime}log j, z(j)=θ(j)−1 for j≥1 and z(j)=0 otherwise. On 1≤n≤N put
    x_n=max(n/b,N/m),
    w(n)=log(N/(r x_n))/log x_n,
    g(n)=1_{b|n} z(n/b) w(n).
Extend g by zero below 1. On the indicated (a,e], the prime-weighted term is exactly g(n)+1_{b|n}w(n). Denote this last deterministic drift, with its interval cut, by V_{rb}(n). It is retained, not treated as an error.

## 2. Uniform variance before cutting

For a sequence extended by zero on nonpositive integers write
    W_t g(i)=Σ_{i−t<n≤i}g(n),    D_h g(i)=W_h g(i)−W_h g(i−h).
For every 1≤t≤N,
    Σ_{1≤i≤N} |W_t g(i)|² ≪_m N t.                                   (1)
Indeed the input is Σ_{1≤j≤N}|W_l z(j)|²≪Nl log²N for all 1≤l≤N, i.e. BlueCount.core_energy with SelbergInput. Before introducing w, the endpoint is ⌊i/b⌋ and the interval length is either ⌊t/b⌋ or ⌈t/b⌉. Each endpoint occurs at most b times; length zero contributes zero. Thus the same estimate, up to a constant depending on m, holds for the unweighted dilate. On [1,N], w has sup norm O_m(1/log N) and discrete increments O_m(1/(N log N)), by differentiating log(N/r)/log x−1 for x≥N/m. Extend w constantly below 1. Discrete summation by parts for the consecutive values i,i−1,…,i−t+1 gives the length-t unweighted sum times w(i−t+1), plus the shorter right-ended sums of lengths s<t times w(i−s+1)−w(i−s). The ℓ² norm is therefore
    ≪_m √(Nt) + Σ_{1≤s<t} √(Ns)/N ≪_m √(Nt).
This proves (1), with no h²≤N restriction.

## 3. Fixed endpoints without pointwise RH losses

For 0≤v<N and 1≤h≤N let L=min(h,N−v), F(i)=Σ_{1≤n≤i}g(n), and
    γ_{v,h}= L^(−1) Σ_{v<j≤v+L} (F(j)−F(v)).
For v=N put γ=0. Set R_{v,h}(i)=1_{v<i≤v+h}−1_{v+h<i≤v+2h}. Then
    Σ_{1≤i≤N}|D_h(g1_{n>v})(i) − γ_{v,h}R_{v,h}(i)|² ≪_m Nh.         (2)
First do a single length-h box and subtract γ_{v,h}1_{v<i≤v+h}. Below the cutoff both are zero; above v+h the original uncut estimate (1) applies. For v<i≤v+L, the centered expression is F(i) minus its average over that interval. Its total square is exactly
    (1/L) Σ_{1≤s<L} Σ_{v+s<i≤v+L} |F(i)−F(i−s)|²
        ≤ (1/L) Σ_{1≤s<L} O_m(Ns) ≪_m NL.
Thus no bound at the single fixed value F(v) has been assumed. Subtracting the h-shifted box doubles the norm at most and yields (2).

## 4. Consequence

On 2h<i≤N, define
    Drift_h(i)=−Σ_{r,b<m} c_{rb}
      [D_h V_{rb}(i)+γ_{a,h}R_{a,h}(i)−γ_{e,h}R_{e,h}(i)].
Each γ uses the corresponding g and h. With P_big the genuine prime-cofactor branch of §1,
    Σ_{2h<i≤N}|D_h P_big(i)−Drift_h(i)|² ≪_m Nh                       (3)
by (2), the bounded periodic term, and the finite number of branches. Hence two centered remainders in any reflected strip have absolute product sum O_m(Nh) by Cauchy, also after arbitrary row restrictions. One such remainder crossed with a known O(Nh log²N) power sequence costs O_m(Nh log N). This is useful at **all** lengths. The coefficients γ depend on actual primes, not solely on N by elementary functions. Neither the drift–drift nor the drift–remainder terms are removed by (3). In particular for m=2 the prime branch has a real step, which prevents dropping the drift before squaring (TopPowerMultiplicity §6), although reflection can annihilate that specific self-pair.

## 5. Signed reflection removes the random edge-pulse obstruction

Assume RH, N−U=D_top≤N^{3/4}, and 1≤h≤C N/log²N with fixed C. In the following all implied constants may depend on C,m. Put M=N−j h for j=0,1,2, and retain any subset of the rows 2h<i, 2h<M−i. Keep only the deterministic drift
    V(n)=−Σ_{r,b<m} c_{rb} V_{rb}(n),
and define Q_h(i)=D_h(P_big−V)(i). Then
    Σ_i |Q_h(i) Q_h(M−i)| ≪_{m,C} N h log N.                          (4)
This statement is stronger than (3) in the reflected setting because **no random pulse is subtracted in Q_h**.

Proof. Use the classical RH estimate Σ_{n≤x} z(n) ≪ √x log²(2x) (the usual bound for ψ minus x, with higher prime powers removed). Partial summation on an interval of the dilate, using the monotonicity of w, gives
    |γ_{v,h}| ≪_m √N log N
for every boundary. At an upper boundary e<N with e>a, n>e and n≤e+h imply n/b>U/r, so |log(Nb/(rn))| ≪_m (D_top+h)/N. Monotonicity gives the same gain for the variation of w and hence
    |γ_{e,h}| ≪_m √N log N · (D_top+h)/N ≪_{m,C} √N/log N.
At e=N the pulse vanishes. Each pulse has support size ≤2h. Thus pairings of any upper pulse with any pulse have absolute cost O_{m,C}(Nh). Every pulse with the centered remainder of (3) costs O_m(Nh log N) by Cauchy.

For two lower pulses the starts are a=⌊αN⌋ and a′=⌊α′N⌋, with α,α′ in a fixed finite set of rational numbers depending only on m. If α+α′≠1, then for large N every sum of two support indices differs from N by ≫_m N, impossible for M=N−jh. If α+α′=1, then a+a′≥N−1, while the least sum of two support indices is a+a′+2>N. Thus the lower–lower pairing vanishes exactly. Combining these cases with (3) proves (4).

After the three fixed shifts with weights 11,8,2 divided by 12h and O(log N) dyadic scales this contributes O_{m,C}(N log²N). The deterministic V–V and V–Q pairings, and interactions with the complement of the prime-cofactor branch, are not included in (4). Classical RH pointwise input is used only in this last section, not for (3).
