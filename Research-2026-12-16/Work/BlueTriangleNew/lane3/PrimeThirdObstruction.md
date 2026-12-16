# An actual signed obstruction: p > N/3 cannot be peeled off by itself

Paper calculation under RH; not Lean. Only the **fully completed** top branch is considered here, with all ordered pairs of its reduced fractions included. No coprimality between q and r is imposed. This does not contradict the goal for the entire sum.

Take N integral large, L=log N, N−N^{3/4}≤U≤N, h an integer with h≍N/L². Take M=N−jh, j∈{0,1,2}, and any common clipping Y≥2h, Y=o(N). Let P₃ be the actual part of
    Σ_{N/2<q≤U} μ(q) log(N/q)c_q(n)/q
for which q has a prime factor p>N/3. Let D_h be the (+ then −) Haar sum over offsets 0,…,2h−1, without division by h. Uniformly in those parameters,
    Σ_{Y<i<M−Y} D_h P₃(i) D_h P₃(M−i)
      = [−log 2 − (3/2)log(3/2) + o(1)] h⁴/(N L²).                  (1)
Thus the three shifts with the actual same-sign coefficients 11,8,2 and normalization 12h do not eliminate this term: the result is asymptotic to −(7/4)(log 2 + (3/2)log(3/2)) h³/(N L²). In particular an O(Nh log N) estimate for this specific raw branch is false. One must recombine with other denominator branches or explicitly keep the coherent smooth drift.

## 1. Removing only the controllable errors

Use PrimeCofactorDrift.md §§1–3,5 at m=3. Here q=p or 2p. Since c₂(1)=−1 and μ(2)=−1, the deterministic drift with n=p is
    V(n)=A(n)+B(n),
    A(n)=−1_{N/2<n≤U} log(N/n)/log n,
    B(n)=−(1/2)1_{N/3<n≤U/2} log(N/(2n))/log n.
All other deterministic terms (from n=2p, q=2p) are supported above 2N/3. More strongly, the exact nonperiodic part of P₃ supported there can be dropped before squaring: each genuine prime-multiple term starts strictly above N/3 and a backward Haar window can only see it at an index >N/3, so the two indices with sum M≤N cannot meet if one is >2N/3. The periodic Z of §1 contributes O(1) per interior Haar value; cross terms with the exact nonperiodic sequence are O(Nh) in total since that sequence is bounded. Thus only the two terms n=p matter.

For those terms the difference E between actual Haar and D_h V has squared norm O(Nh L²) on the interior. Indeed (3) of PrimeCofactorDrift controls the centered remainder by O(Nh), and §5 bounds each rectangular pulse coefficient by O(√N L). These arguments apply term by term. The total variation of V extended by zero is O(1/L), so ‖D_h V‖₂≪ h^{3/2}/L: write the Haar as the sum of backward first differences convolved with the triangular kernel of ℓ² norm O(h^{3/2}). Cauchy therefore bounds every discarded mixed or error term by
    O(√N h² + Nh L² + Nh) = o(h⁴/(N L²))
since h≍N/L². This step uses only the prime Selberg variance and the classical RH pointwise estimate stated there. Both factors D_h V require index >N/3; the clipping is hence automatic for large N.

## 2. Exact finite difference calculation

Set v(n)=L V(n) with zero extension and δv(n)=v(n)−v(n−1). The polynomial identity
    (1−z^h)²/(1−z) = (1−z)(1+z+⋯+z^{h−1})²
gives the **exact** untruncated reflection
    L² Σ_i D_h V(i) D_h V(M−i)
       = Σ_{0≤a,b,c,d<h} (δv * δv)(M−a−b−c−d).                  (2)
For integers t=N−j h−a−b−c−d all arguments t/N tend uniformly to 1 from below. Put D=N−U and
    r=⌊N/3⌋+1,  s=⌊N/2⌋+1,  w=⌊U/2⌋+1.
There are two main start jumps of δv, from B at r and A at s, with sizes
    −(1/2)log(3/2)+o(1),   −log 2+o(1).
The A and B end jumps are O((D+1)/N), at ⌊U⌋+1 and w respectively. These are counted separately even if they coincide with another jump. All remaining nonzero differences are ordinary slopes, uniformly
    (1/N)(1/x + o(1))      on s<n≤⌊U⌋,
    (1/N)(1/(2x) + o(1))   on r<n≤⌊U/2⌋,
where x=n/N. This follows by differentiating −L log(N/(kn))/log n for k=1,2, with the extra factor 1/2 for k=2.

The slope–slope convolution is a Riemann sum, uniformly for N−6h≤t≤N. The shifts of interval endpoints are O((h+D+1)/N) in normalized coordinates and the slopes after multiplication by N are bounded and uniformly convergent on each interval. Only the two A–B orders have positive limiting overlap. Their contribution, after multiplying by N, tends to
    2∫_{1/3}^{1/2} dx/(2x(1−x)) = log 2.
For t≤N−2(D+2) the A start pairs with a B slope at normalized position 1/2−o(1), and the B start pairs with an A slope at 2/3−o(1). Including both orders, multiplying by N gives
    −2 log 2 − (3/2)log(3/2) + o(1).
For the exceptional t>N−2(D+2) those start–slope terms are still O(1/N) before multiplication; there are O((D+1)h³)=o(h⁴) exceptional quadruples because three indices determine the fourth once t is fixed. End–slope terms are O((D+1)/N²) uniformly.

No pair of main starts has sum in [N−6h,N]: r+r and r+s are too small, while s+s>N. Each pair involving an end has product O((D+1)/N), hits just one t, and costs O((D+1)h³/N)=o(h⁴/N) over the four shifts in (2). This also handles w=s. Thus (2) equals
    [log 2−2 log 2−(3/2)log(3/2)+o(1)] h⁴/N.
Dividing by L² proves (1). The argument is for one dyadic scale (and the three M at that scale), not a claim that different branches or all scales of the original problem fail to cancel.
