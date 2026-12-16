# Signed composite dilation: the common-large-prime sector (2026-12-14)

Paper-level unconditional estimate, not Lean checked. This treats a sector of the exact signed triangle in the moving middle band. It neither bounds the complete composite product nor establishes the full triangle conjecture.

Let e(t)=exp(2*pi*i*t), let w be a fixed smooth function supported on [a,b] contained in (0,1), take 1<=H<=X^(1/3), and let Y>=X/(4H). Put
C_p(theta)=(log p) sum_(m>=2) w(mp/X)e(mp theta),   C(theta)=sum_(p>Y, p prime) C_p(theta).
Only m<=4H contribute. For this H, the primes p>Y exceed sqrt(X) for all sufficiently large X, so the sector p=p' is precisely pairs sharing the same uniquely determined large prime. Let N be an integer comparable to X. For a fixed smooth band profile chi supported in a compact subset of R not meeting 0, prove
| integral_(-1/2)^(1/2) chi(X theta/H) K_N(-theta) sum_p C_p(theta)^2 dtheta | << X log X,
where K_N(-theta)=sum_(r=0)^N e(-r theta). Both signs of the band are permitted. In particular dyadic bands X^epsilon<=H<=X^(1/3) together cost O(X log^2 X) in this sector (for fixed profiles with bounded smooth seminorms). No estimate is made for the complementary frequencies.

## Exact triangle endpoints and localization

The exponential coefficient pairing with K_N(-theta) gives the sharp cutoff 0<=mp+m'p'<=N when integrated over the full torus, with ordered pairs. There is no endpoint averaging in the definition. The exact geometric identity is
K_N(-theta)=[1-e(-(N+1)theta)]/[1-e(-theta)].
Thus for the selected band there are independently two kernels at endpoint j=0 and endpoint j=N+1, with opposite signs. Put h=H/X. In the coefficient expansion, each endpoint gives
B_h(mp+m'p'-j),   B_h(s)=integral chi(theta/h)e(s theta)/[1-e(-theta)] dtheta.
For sufficiently large X, the support is interior to the torus segment. Substituting theta=h t makes the kernel the Fourier transform at -hs (under the conventional negative Fourier sign) of chi(t) h/[1-e(-h t)]. On the compact t-support away from 0 all fixed derivatives are bounded uniformly in h, since h/[1-e(-h t)] is a smooth nonvanishing multiple of 1/t there. Therefore, for every fixed A,
|B_h(s)| <<_(A,chi) (1+h|s|)^(-A).
This proves an estimate with both exact endpoints and a genuine moving band, not a bound on an unsigned full-frequency triangle or a replacement of the cutoff by a smooth cutoff.

The j=0 endpoint is negligible on growing bands: whenever both supports are nonzero, mp+m'p'>=2a X, so its total common-prime contribution is
<< H^(-A) sum_(p>Y)(log p)^2 (X/p)^2 << X H^(1-A) log X.
The last inequality follows by dyadic partial summation of the Chebyshev bound sum_(p<=t) log p << t, giving sum_(p>Y)(log p)^2/p^2 << log(2Y)/Y (the original sum has p<=X). Thus the same O(X log X) holds even when H=1.

## Prime-window estimate for the j=N+1 endpoint

For the same prime p and k=m+m' there are at most k ordered choices, and 4<=k<=8H. In the R-th physical shell |kp-(N+1)|<=R X/H, R=1,2,4,..., admissible p lie in an interval of length O(RX/(Hk)). Retain the weight bound (log p)^2<=log^2 X. The short-end condition is
RX/(Hk) >= X/(8H^2) >= X^(1/3)/8.
Therefore Brun--Titchmarsh for modulus 1 bounds the prime count by O(RX/(Hk log X)), uniformly in the interval location and in R. One can apply the bound to an interval of this length containing the intersection with positive reals even when its original left endpoint is negative. The reference is Montgomery--Vaughan, The large sieve, Mathematika 20 (1973), Theorem 2, DOI 10.1112/S0025579300004708. Thus each k receives O(R X log X/H) weighted pairs, and summing k gives O(R X log X). Multiplying by the kernel's O(R^(-A)) factor for the dyadic annulus (with separate R=1) and summing proves the result.

## Optional off-diagonal extension: a single affine prime carrier

Let coprime positive integers u,v satisfy M=max(u,v)<=X^eta for a fixed eta<1/3, let b0 be any integer, and retain only prime pairs on u p-v p'=b0. On either endpoint j, the same band bound is
<<_eta X log X [ min(u/phi(u),v/phi(v)) / M ] log(2+M/min(u,v)).
Indeed, write p=p0+v t and p'=p0'+u t, t integral. For fixed m,m' the same physical shell cuts t to a window of length O(R X/[H K]), K=v m+u m'. Since K<=8HM, the t-window length is >=const X^(1/3-eta), uniformly. Counting the prime t-coordinate via p or via p' makes the modulus respectively v or u and interval length respectively v or u times the stated t-window. The relevant reduced-residue condition holds whenever there is an admissible prime, because such a prime is larger than either modulus. Brun--Titchmarsh gives O_eta(R X/[H K log X] min(v/phi(v),u/phi(u))). Multiplying by log^2 X and summing the coefficient pairs proves the bound: for v>=u the elementary integral comparison gives
sum_(m,m'<=4H) 1/(v m+u m') << H log(2+v/u)/v.
The geometric R-sum is as before. The special lane u=v=1 and b0=0 recovers the same-prime result. Nonzero b0 or a nontrivial slope gives actual distinct-prime groups, but one cannot sum all offsets b0 using this estimate. The open issue is a signed bound across the large family of offsets, not suppression of one affine lane.

