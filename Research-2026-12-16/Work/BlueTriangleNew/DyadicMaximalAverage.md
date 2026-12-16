# Real-zero control averaged over dyadic blocks, with a supremum inside each block

This is a paper proof under RH, using only the proved low-frequency
Montgomery input from DyadicPairTriangle.md and the window reduction
there. It does not use PCC, GUE, or a conjectural model. It does not
exclude exceptional individual dyadic scales. This note is not a
complete Lean proof or a submission.

## 1. Result

Let S(N) be the ordered inclusive centered triangle
 sum_{a,b>=1, a+b<=N} (Lambda(a)-1)(Lambda(b)-1).
For every integer J>=1,
 sum_{k=1}^J max_{2^(k-1)<N<=2^k} |S(N)|/(N k^2) << J.             (1)
The maximum ranges over all integers N in its block. In particular
for every lambda>0 at most C J/lambda of the first J blocks contain
even a single N violating |S(N)| <= lambda N k^2. The estimate
is on logarithmic scales, not natural density of integers.

## 2. Actual zero estimate

Use the setting and notation of DyadicPairTriangle.md. Put
 P_t(y)=sum_{T<gamma<=2T} exp(i gamma y), T=2^t, with multiplicities,
 D_{j,t}=integral_{-2}^2 |P_t(j log 2+v)|^2 dv,
 E_j=sum_{0<=t<=j} D_{j,t}/2^t.
Under RH, uniformly for 0<=t<=J, J>=1, we have
 sum_{j=t}^J D_{j,t} << J T (t+1).                                 (2)
Indeed the intervals [j log 2-2,j log 2+2] have bounded overlap and
lie in [-4J,4J], where the triangular weight (1-|y|/(8J))_+ is at
least 1/2. Integration with that majorant gives
 sum_{j=t}^J D_{j,t}
   << J sum_{gamma,gamma' in (T,2T]} sinc(4J(gamma-gamma'))^2,
where sinc(v)=sin(v)/v, and sinc(0)=1. All pairs are ordered.
Divide the ordinate line into half-open bins of length 1/(4J),
and let b_m be the counts in each bin. For points in bins m,n
the kernel is O((1+|m-n|)^(-2)), including adjacent or equal bins.
By 2b_m b_n <= b_m^2 + b_n^2 and summability the sum is O(sum b_m^2).
Points in the same bin have distance <=1/(4J)<=1/log(2T).
Hence sum b_m^2 << T log(2T), including multiplicities, by the
microscopic estimate in section 2 of DyadicPairTriangle.md:
integrate the proved Montgomery range against the triangular
weight on [-1,1]. See Goldston and Suriajaya, equation (23),
https://catalog.lib.kyushu-u.ac.jp/opac_download_md/7377441/7377441.pdf .
All finite low heights are absorbed into absolute constants.
This proves (2) and, by summing over t,
 sum_{j=0}^J E_j << J^3.                                               (3)
This argument controls the local zero energy averaged over the
actual center exponents j, not an ensemble expectation. The same
estimate works for a translate of the frequency integration interval
of length O(J), since its transform only acquires unit phases.

## 3. Pass to all sharp N within each block

In sections 3-4 of DyadicPairTriangle.md take L=k and N<=2^k.
The construction before using (C) gives the nonnegative matrix
A_{jn}, independent of N, with
 sum_{n=0}^k A_{jn}^2 << 2^j (E_j+(j+1)^2), 0<=j<=k.
The two powers of j+1 cover the endpoint and geometric tails.
The same window estimate and the finite Schur inequality in
BluePair.lean therefore give, for every N in the k-th block,
 |S(N)| << sum_{j=0}^k 2^j (E_j+(j+1)^2).
The sharp inequality is uniform in N, so its right side still
bounds the maximum; we do not commute a maximum with an average
without a common majorant. Since N>2^(k-1), it follows that
 max |S(N)|/(N k^2) << 1 + sum_{j=0}^k 2^(j-k) E_j/k^2.
Summing over k<=J and exchanging nonnegative sums bounds the
right side by O(J)+O(sum_{j=0}^J E_j/(j+1)^2).
For each dyadic H<=J, (3) bounds the terms with H<=j<2H after
division by H^2 by O(H); sum geometrically to get (1).

## 4. Why this is not the frozen conclusion

A bound on the mean of these block maxima still allows isolated
large block maxima. In particular a set of k with arbitrarily small
positive upper density is not the same as an empty exceptional set.
No conclusion that every fixed X has its required local zero energy
follows solely from (2). The uniform-input problem remains.
