# Odd total removal for the actual long-prime discrepancy (paper theorem)

Notation and dependencies: lane4/Shifted28.md, FullBand6.md, LongPairLocal.md, AllNoncoprime.md, and the original TriangleDec12/CompletedCross.md. As there, F is smooth, zero outside [1/L²,3/2], uniformly bounded with uniformly bounded variation and the derivative bounds of Shifted28, V is fixed smooth supported inside (1,2), H in [N^eps,N^(1/6)/L^18], L=log N. Take P=P6 throughout this range or P=P28 for H<=N^(1/32). The following concerns a signed smooth band, not an estimate for an isolated Goldbach value.

Write r=N+h, B=floor(N^(1/4)), w(h)=Vhat(-h/(4H)). Then

  sum_{|h|<=B, r odd} w(h) sum_{m,n>=2} [ T_mn(r;P) - I_mn(r;P) S_mn(r) ] = O_eps(N L).  (O)

No hypothesis on prime-pair distribution is used. The proof bounds the model and actual part separately at this tolerance. Thus in the smooth-band problem the full discrepancy can be replaced by its even-r part at cost O_eps(N L). Importantly, this is an aggregate restriction: a claim about intersecting (O) with an independently removable set needs its own justification. Section 5 supplies it for the gcd and wheel tests.

## 1. A parity-projected local term

Put J_k^o=sum_{h in Z,r odd} w(h)c_k(r), J_k without the odd restriction. By multiplying all reduced characters by e(r/2), we obtain

  2 J_k^o = J_k - J_{2k}  if k odd,
              J_k - J_{k/2} if k=2 mod 4,
              0             if 4|k.

Indeed, adding 1/2 to a reduced numerator over an odd denominator produces each unit at twice that denominator exactly once, with inverse in the second case; in the third it permutes the units. By Poisson as in LongPairLocal (8), J_k^o=0 for k<=H and |J_k^o|<<k for larger k. For odd primes p>H we have the stronger estimate

  |J_p^o| << p min(1, H/(p ||N/p||)).

For J_p this is LongPairLocal (8) followed by partial summation. For J_{2p} only odd positive numerators a<p/H<p occur; the step 2 in a gives phase increment -N/p, so the same geometric-sum bound applies. In particular no new distribution assertion at half-integral frequencies is needed.

Consequently, both for b_k=Lambda(k) and b_k=Lambda(k)+mu(k),

  sum_{2<=k<=Y} |J_k^o| b_k²/phi(k)² <<_eps L                      (1)

for Y<=N^(1/4) (it suffices below to use Y=H N^(1/24)). For the square of mu this follows by summing k/phi(k)². For higher powers use O(L³/sqrt H) by dyadic counting. For odd primes apply LongPairLocal (9) (for its stated Y=H N^(1/24)); on a block p~R compare ||N/p|| with sqrt(H/R), using Chebyshev when this exceeds 1/2. The contribution is O_eps(L(sqrt(H/R)+N^(-c_eps))). For the optional larger Y<=N^(1/4) the identical derivative argument there has N/R>=N^(3/4) in place of N^(19/24), so c_eps may be reduced. Alternatively truncate at H N^(1/24) before summing in h using LongPairLocal (7), which is sufficient in all applications here.

All absolute errors in LongPairLocal (2) are unchanged by the odd projection, and its k=1 constant vanishes by J_1^o=0. Applying (1) with b=Lambda+mu therefore bounds the model part in (O). One first truncates the series with r>0, then extends h in the finitely many terms by rapid decay, never evaluates the infinite series at zero.

## 2. Reduction of the actual part to a mixed term

For any positive u put A(u)=sum_{p>P,p|u} log p and theta(u)=1_{u prime,u>P}log u. The actual coefficient with cofactor at least two is A(u)-theta(u). On odd r the two theta factors cannot both be nonzero. Hence only A*A and -2 theta*A remain, with the two F weights understood throughout.

For A*A, AllNoncoprime (5) applies at s=1 because here the a=b=1 endpoints are included by definition. Its proof needs only Q=max(P,N^(3/8)), X=N, Q²/X<=N^(-eps/20), all valid here. The constant integral has change O(L^4 |h|) by translation, hence total O(H² L^4) because J_1^o=0. Freeze the integral multiplying the nonconstant series at h=0 with another O(H² N^o(1)) error by the same argument and LongPairLocal (7). Equation (1) with b=Lambda gives O_eps(N L); the higher-power truncation and CRT errors cost O(NH N^(-3/16+o(1)))=o(N).

For the remaining theta*A replace theta by Lambda. On the support u>=N/L²>P they differ only on prime powers of degree >=2, so by counting the total cost is O(H sqrt(N) L³)=o(N). By unique factorization

  A(u)=log u - sum_{d=p^j<=P} log p 1_{d|u}
               - sum_{d=p^j>P,j>=2} log p 1_{d|u}.

The latter tail costs O(NH L²/sqrt P)=o(N): use the multiples estimate of AllNoncoprime with P>=P0=floor(sqrt N/(H L^16)) and H/sqrt(P0)<<L^(-19). In the log term, freeze the u-side at N-v for v the Lambda variable, extending F(y/N)log y by zero for y<=0. Its derivative is O(L^C/N) by the smooth cutoff, so this term is O(H² L^C) by odd zero mean and Chebyshev. In the small-divisor sum freeze only F, not the congruences. The same bound applies with one extra log because the total divisor weight for each u is <=log u. Retain G(x)=F(x)F(1-x). After extending h to all integers, it remains to bound

  sum_{p^j<=P} log p sum_v Lambda(v) G(v/N)
           sum_{h:r odd, v=r mod p^j} w(h).                          (2)

## 3. Small moduli and parity completion

The powers of 2 up to 2H give zero by Poisson on the single class h=v−N modulo 2^j when v is odd (even v gives none); larger powers of 2 cost O(L H sum_{2^j>2H,2^j<=P}(N/2^j+1))=O(NL), simply counting v for each h. Higher powers p^j>P0, j>=2 can be dropped at cost O(NH L²/sqrt(P0) + H P L²)=o(N) by the same multiples estimate (or an interval of that length plus one endpoint).

For odd q=p^j<=P0, the terms p|v have v a power of p. Bound them trivially by O(P0 H L²)=o(N). On units use multiplicative orthogonality. The principal part costs O(NL): by Chebyshev the v sum is O(N), while the odd h sum restricted to p not dividing r is minus the odd h sum on p|r. This latter sum vanishes if p<=H by Poisson on modulus 2p, and is O(1) if p>H by spacing. Sum log p/phi(p^j) over prime powers <=P by Chebyshev and geometric summation.

Each nonprincipal character is induced by a primitive character chi of conductor b=p^i with 1<=i<=j. They agree even at nonunits. The total coefficient over all j>=i is O(L/phi(b)). We claim

  |sum_{h:r odd} w(h) conjugate(chi(r))| << min(H,sqrt b).           (3)

The H bound is immediate. Write h=2a+e with fixed parity e. The DFT of a ↦ conjugate(chi(N+e+2a)) mod b is bounded by sqrt b at every frequency since 2 is a unit and the primitive Gauss sum vanishes at nonunits. In normalized Fourier inversion the sum of absolute values of the b weight transforms is O(b): Poisson on a shows each is bounded by O(H) times a periodization of the absolute V at scale 1/(2H); the b samples hit at most O(1+b/H) translates counting multiplicity, and hit none for b<=H since the support is strictly in (1,2) after scaling by 2H. This proves (3).

Partial summation reduces the v sum to Psi(chi)=max_{y<=N}|psi(y,chi)| since G is BV. On b~R, (3) and Akbary–Hambrook Theorem 1.2 (1.1), https://arxiv.org/pdf/1309.2730, bound the total by

  O(L^(9/2)[ N/sqrt R + H(sqrt N R + N^(2/3)sqrt R + N^(5/6)) ]).

No b<=H contribute by the Poisson support just proved, so the first term saves a power. For R<=P0 all other terms together are O(N/L^16) inside the brackets by the two bounds on P0,H. Summing O(L) blocks gives o(N). This step uses no Siegel–Walfisz input.

## 4. Above P0

Only prime moduli P0<p<=P remain, and the unit decomposition of Section 3 has the same O(NL) principal and negligible nonunit costs. Apply FullBand6 §§2–4 for P6, or Shifted28 §§2–5 for P28, directly to their physical expression with the weights replaced by w(h)1_{N+h odd}. This modification is exact, not an assumption that the odd projection is smooth as a function of h. After the principal part has been removed, every remaining argument there uses only (i) sum |w|=O(H), sum |w|²=O(H), rapid decay for the respective truncations, (ii) the congruence kernel on each fixed h, and (iii) upper bounds on sums of products of absolute weights after character orthogonality. All are unchanged under restriction. In particular each multiset argument can use the original permitted shifts, and the large sieve for the two long factors is unchanged. No Poisson formula for a modified smooth V is used here. The nonprincipal cost is o(N), completing (2) and (O).

## 5. Intersection with the wheel

The ALL-noncoprime discrepancy is still negligible with odd shifts. Revisit AllNoncoprime at each Mobius divisor s: even s yields nothing; for odd s require t odd. In CoprimeWheel the same applies for each d,e,s. Every absolute error remains valid. In the frozen constant difference replace c_k(t) by its odd projection, i.e. half its difference with c_{2k}, c_{k/2}, or itself as in Section 1. Poisson on t still kills sk<=H, instead of sk<=2H. For sk>H use the original absolute bound on odd t by enlarging to all t: H/s<k suffices in CoprimeWheel (7), changing constants only. Likewise for k=1 in AllNoncoprime. Thus both previously proved discrepancy bounds continue to hold on odd shifts and by subtraction on even shifts. No claim is needed for arbitrary subsets of cofactors.

It follows that after removing the union in CoprimeWheel, the signed discrepancy still needing a bound may be restricted simultaneously to r EVEN, gcd(m,n)=1, and at least one side avoiding the wheel. At even r and P>2, an actual pair with coprime cofactors must have both m,n odd, since both large primes are odd. The local model also vanishes for opposite-parity cofactors by the factor at 2, and two even cofactors are not coprime. So both m,n can be restricted to odd integers >=3. This is not by itself a proof of the bound on the remaining even discrepancy, nor does it treat other scale ranges.

