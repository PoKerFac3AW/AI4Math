# Prime-power divisor energy controls centered-triangle stability

A paper-level stability lemma, not a bound for the unperturbed true triangle. Write F_N(v)=sum_{a+b<=N}(v(a)-1)(v(b)-1). Suppose v=Lambda+b with b real, supported on prime powers n<=N. On integers 1<=r<=M, compute a single divisor defect D(r)=sum_{d|r}v(d)-log r, and let E_M be its empirical variance. Put W=sum_{p^k<=N}p^k. For M>=C W (absolute constant), the following all-scale estimate holds under ordinary RH:
|F_N(v)-F_N(Lambda)| << sqrt(N) log^2(2N) sqrt(W E_M) + W E_M.
In particular E_M=O(N/W) suffices for O(N log^2(2N)) stability. If a perturbation changes the triangle by at least cN log^3 N, it must have E_M >>_c N log^2 N/W for sufficiently large N. One may use W<<N^2/log(2N), by Chebyshev for primes and a count O(sqrt(N) log N) of higher powers.

## Arithmetic trace estimate
The exact divisor identity gives D(r)=sum_{n|r}b_n. For an ideal model let each independent geometric V_p have P(V_p=k)=(1-1/p)p^-k; set Y_p=sum_{i<=V_p} b_{p^i}. Its moments match ideal divisibility frequencies: E(1_{p^k divides r})=1/p^k, and E(1_{a|r}1_{b|r})=1/lcm(a,b). Empirical frequencies for uniform r in [1,M] differ from these by at most 1/M, since they equal floor(M/a)/M or floor(M/lcm(a,b))/M. Therefore |E_M-sum_p Var Y_p|<=3||b||_1^2/M (first and uncentered second moments differ by <=||b||_1/M and <=||b||_1^2/M, and both absolute means are <=||b||_1).

For a fixed p let x_k=sum_{1<=i<=k}b_{p^i}-E Y_p, including x_0. Since b_{p^k}=x_k-x_{k-1}, summing (x_k-x_{k-1})^2<=2x_k^2+2x_{k-1}^2 against p^-k gives
sum_{k>=1} b_{p^k}^2/p^k <= 2(1+1/p) sum_{k>=0} x_k^2/p^k <= 6 Var Y_p.
With V=sum_n b_n^2/n, Cauchy gives ||b||_1^2<=W V, hence E_M>=V/6-3WV/M>=V/12 for M>=36W.

## Triangle estimate and diagnosis
Put A(x)=sum_{n<=x}(Lambda(n)-1). Exact polarization gives
F_N(Lambda+b)-F_N(Lambda)=2 sum_{n<=N} b_n A(N-n)+sum_{a+b<=N} b_a b_b.
Ordinary RH gives max_{x<=N}|A(x)| <<sqrt(N) log^2(2N); the final term is bounded by ||b||_1^2. Substitute V<=12E_M. If the left side is at least c N log^3 N and E_M much smaller than N log^2 N/W, both terms on the right are smaller than that. Thus bulk divisor coherence is a sufficient condition for rejecting this category of spikes, even though complete AP, Selberg, and meromorphic-singularity profiles fail to do so for general weights.

For the reflected-shell construction, at its N comparable to 2X, a smallest positive window has total perturbation mass comparable to m=sqrt(X) log X. Brun–Titchmarsh bounds the number of primes there by O(H_min/log X). Cauchy within the window yields V >> m^2 log X/(X H_min) >> log^3 X/H_min. Different primes and earlier scales cannot cancel V. Since H_min=X^(1/2+o(1)), this is far above the rejection threshold N log^2 N/W. For the infinite fixture full untruncated divisor measurements up to M of size C W encounter no future stage at these N, because X_{j+1}=X_j^2 and W=O(X_j^2/log X_j).

Limit: the theorem measures perturbation relative to exact Lambda, and its divisor-energy test assumes no changed coefficients beyond N (or that such coefficients are excluded or absent up to M). It does not itself estimate F_N(Lambda), apply to arbitrary composite support, or claim a novel external literature result.

With W summed over all prime powers up to N, also W >> N^2/log N: by the prime number theorem there are >> N/log N primes in [N/2,N], each contributing >=N/2. This justifies the threshold comparison for the reflected shell and gives W comparable to N^2/log N.
