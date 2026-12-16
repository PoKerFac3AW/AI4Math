# Exact signed desmoothing deficit (paper check)

Let a(n)=Λ(n)−1 on n≥1 and c(n)=sum_{i+j=n} a(i)a(j). Define S(N)=sum_{n≤N} c(n), U(N)=sum_{n≤N}(1−n/N)c(n) at integer N≥2. The following endpoints are exact, including zero weight at the right edge:

  N U(N)=sum_{j=1}^{N−1} S(j),
  S(N)=(N+1)U(N+1)−N U(N)
      =U(N)+(N+1)(U(N+1)−U(N)).

Under RH one has U(N)=O(N): expand the accumulated convolution as sum_{i+j=N−1} E(i)E(j) with E(i)=ψ(i)−i, then apply Cauchy and the stage-2 RH_discrete_cramer. Thus the *necessary and sufficient* additional estimate is U(N+1)−U(N)=O(log²N), uniformly at every integer N≥2. Only this discrete derivative is needed; bounded variation in the mean is not the same estimate.

There is also an exact fixed-window relaxation using the elementary bound |c(n)|≪n log n (Chebyshev and max Λ≤log n). For H=floor(log N)≥1 one has
  ((N+H)U(N+H)−N U(N))/H = S(N)+O(H N log N).
Hence it suffices and is necessary to bound |U(N+H)−U(N)|≪H log²N on that one prescribed window, not each shift separately. This does not follow just by applying the absolute U bound twice. In particular, dividing O(N²) by H=floor(log N) still leaves O(N²/log N).

References checked against the original text:
* Goldston–Yang, https://arxiv.org/pdf/1601.06902 §2, Thms 1–2. The sharp cumulative r₂ result reports O(N log³N) under RH, while the O(N) remainder is specifically the weight 1−n/N. Neither is a Lipschitz estimate on the smoothed remainder. Note that the zero sum in the displayed (2.1) of v1 appears to omit the factor 2 relative to (1.4); no identity above relies on that display's coefficient.
* Billington–Cheng–Schettler–Suriajaya, https://arxiv.org/pdf/2306.09102 Prop. 1 (23)–(24), Thm 3. The main comparison for G(N) is against N²/2, prior to removing the secondary term; (23) yields O(N^(3/2)log²N) under RH. The exponential weight exp(−n/N) in Theorem 3 is a different kernel and gives O(N^(2−η(log N))) with 0<η≤1/2, not an estimate on the first difference above.
* No exact directly reusable desmoothing declaration was located in the four local repositories by source/reference names (Goldston–Yang, Languasco, Fujii, centered triangle or Goldbach/Cesaro); this limited search is not a nonexistence assertion.

