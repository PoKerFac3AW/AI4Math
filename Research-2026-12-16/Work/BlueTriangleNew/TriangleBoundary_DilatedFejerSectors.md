# Fejér–Selberg sectors in the original centered triangle

This is a direct consequence of the classical Fejér sliding-window identity and Selberg’s RH short-interval bound, not a new analytic inequality or a proof of the whole triangle. It includes a dilation-covariant version that leaves the cutoff a+b≤N unchanged.

Let f(n)=Λ(n)-1 for positive integers, zero for n≤0. For integers k,l,H with 1≤k,l≤H≤N define
[
Q=sum_{a,bge1, a+ble N}f(a)f(b)(1-|ka-lb|/H)_+.
]
Under ordinary RH,
[
 |Q|ll igl(Nsqrt{kl}/(k+l)+ H^2/(kl)igr)log^2(2N).
]
In particular H≤sqrt(N) makes a single soft sector removable with O(N log² N). For k=l=1 this is the ordinary soft diagonal. For l=1 and k≥1, choosing k≤H≤sqrt(Nk) gives O(N log² N/sqrt(k)+N log² N), or O(N log² N/sqrt(k)) if H≤sqrt(N sqrt(k)).

## Exact location of the edge errors

Put M=Nkl/(k+l), A=floor(M/k), B=floor(M/l). The low rectangle a≤A, b≤B lies inside the original triangle. For any point of the triangle beyond one low edge with the tent nonzero, both ka and lb lie within H of M: for instance ka>M implies lb<M by the triangle inequality written as (ka)/k+(lb)/l≤N, and |ka-lb|<H finishes. The difference between triangle and low rectangle is therefore O(H²/(kl) log²(2N)) by counting lattice points and |f(n)|≤log(2N). There is no replacement of the cutoff a+b≤N.

On the low rectangle the exact tent identity gives
[
 Q_{m low}={1over H}sum_{tinmathbb Z}
 left(sum_{t<kale t+H, ale A} f(a)ight)
 left(sum_{t<lble t+H, ble B} f(b)ight).
]
A pair (ka,lb) is counted H-|ka-lb| times if this is positive. Discrete windows cut by either top boundary or by zero have O(H+k+l)=O(H) possible t; this uses kA and lB being within k and l, respectively, of M. For every such t, the two window sums are trivially O((H/k)log(2N)), O((H/l)log(2N)), so the total contribution to the normalized product is O(H²/(kl) log²(2N)). These near-end windows are exactly the support of the discrepancy when commuting the cutoffs past sliding summation.

## Interior transport under dilation

For the remaining t, each window is complete on both dilated lattices. In the first window, t≡r mod k with 0≤r<k converts the sum into a consecutive block of f of length floor((H+r)/k); there are at most two possible positive lengths. The second window does the same modulo l. Selberg’s bound under RH for integer windows of length h around starts at most X is O(Xh log²(2X/h)) for h≤X; it follows directly from the continuous bound because the centered sums for integer h are constant between consecutive integers. Apply it to each progression of starts after undoing dilation. The total squared sum in the first channel is O(MH/k log²(2N)), and in the second O(MH/l log²(2N)); since for any full window t+H≤min(kA,lB), the case H>M has no such t. Cauchy–Schwarz and division by H give M/sqrt(kl), as required.

Reference for the RH Selberg estimate, stated with its classical sources: Goldston et al., Math. Res. Lett., 2016, https://www.intlpress.com/site/pub/files/_fulltext/journals/mrl/2016/0023/0001/MRL-2016-0023-0001-a010.pdf#page=6 .

## Scope and obstacle

The reduction is exact: subtract the soft angular sector from the original triangle and add the bound above as an error. It is not a bound for the hard angular indicator. To recover an entire angular region from these estimates by simple triangle inequality, the cost of the number of needed slices must be paid. For ratios b/a ≍ k with a ≍ N/k and b ≍ N, a k-slope tent of projected width H covers a slope interval of width ≍ Hk/N; a dyadic aspect-ratio range needs ≍ N/H such slices. Even ignoring boundary cost, the sum of these single-slice bounds in the case l=1 is on the scale N²/(H√k) times log²(2N). This is a limitation of the direct covering estimate, not a lower bound on the actual combined sector. A new inter-slice cancellation or closure law would be needed to make the wide central range cheap. The half-semiprime log-energy test from the earlier note does not provide this inter-slice cancellation.

## An exact lower bound on the direct covering budget

Let R=[N/8,N/4]^2 in the integer lattice. Suppose any finite real linear combination of the above tents is exactly 1 on R. Discard tents that do not meet R. For any remaining tent, k,l are comparable up to a factor 10: for instance kN/8≤lN/4+H and H≤N give k≤2l+8. Write h=H/max(k,l)≥1. Summing first over the variable with larger dilation gives sum_R W≪Nh, simply by counting the number of points within projected distance H. Hence the coefficients c_j must fulfill
[
 sum_j |c_j|h_jgg N .
]
The absolute-sum budget obtained by plugging in the single-tent estimate, recorded without its common logarithm, satisfies
[
 sum_j |c_j|{Nsqrt{k_jl_j}/(k_j+l_j)+H_j^2/(k_jl_j)}
 ggsum_j |c_j|(N+h_j^2)
 ge 2sqrt Nsum_j |c_j|h_jgg N^{3/2}.
]
Thus arbitrary choices of scales and signed coefficients do not, by themselves, repair the direct covering argument. This is a lower bound on this absolute-sum *budget*, not on the underlying Goldbach sum or on other possible estimates for the same tents.
