# AH: simultaneous spectral probes and a three-prime sign reversal

Paper-level necessary condition, not a disproof; no added RH, GRH,
Hardy–Littlewood or pair-correlation hypothesis. Use strong positive
half-gap AH (Lagarias–Rodgers, https://arxiv.org/pdf/1905.12123,
Conj. 2.2), and the local explicit-formula transfer in Stage102 §§2–3.
This is different from the near-2 four-factor residual of Stage102.
The largest prime probe here has exponent 1.077. No scan over T is needed.

## 1. An entire family of rational-frequency coefficients

Write L=log T, u_m=(log m)/L. Fix nonnegative smooth A,B supported
respectively in (.022,.024), (.075,.077), positive near .023,.076.
Let W be even, smooth, nonnegative, supported in 1<|x|<2, integral 1;
F(y)=∫W(x)exp(−ixy)dx. Thus F(0)=1 and ∫F=0.
For U=A or B form the high/low prime sums

 H_U(t)=Σ_p log p U(u_p−1) p^(−it)/(L√p),
 L_U(t)=Σ_p log p U(1−u_p) p^(−it)/(L√p).

Under strong AH, H_U=χ(t) conjugate(L_U)+o_{L²}(1) in normalized mean square on the
time window, with the SAME unit χ for both U. Indeed, on a fixed
normalized radius the ordinates are uniformly separated and lie within
o(1) of a single translated half-grid; shifting frequency by 2 multiplies
all their phases by χ up to o(1), and the Schwartz tails are uniformly
summable. A window with no nearby zero costs only the tail. Off-line
zeros have bounded height under this AH, and prime powers are negligible in mean square
on this fixed time window as in Stage102. The four sums are bounded.
Hence D=H_A conjugate(L_B)−H_B conjugate(L_A)=o_{L²}(1) by boundedness.

Define actual coefficients (p,q prime)

 Q_n(U,V)=Σ_{p,q} log p log q U(u_p−1)V(1−u_q)
               F(T log(p/(qn))) / (L²√(pq)).

For any fixed β<1 strong AH implies

 Σ_{n≤T^β} |Q_n(A,B)−Q_n(B,A)|²=o(1).                         (1)

Indeed these are coefficients ∫D(t)n^(it)W(t/T)dt/T.
The Gram entries of the n^(−it) are F(T log(m/n)); the absolute
off-diagonal row sums are O_R(T^(−R(1−β))) for R>1 by
|log(m/n)|≥|m−n|/T^β. Bessel with norm 1+o(1) gives (1).
This also supplies an unconditional lower frame test: a positive limsup
on the left forces a positive limsup for ∫|D|² W(t/T)dt/T.
Unlike a single prime-weighted average this works simultaneously for
arbitrary unit coefficient vectors, even ones chosen after seeing Q.

## 2. Three-prime moduli and the signed difference

Choose N(T) consisting of n=r1 r2 r3 with r_j prime and u_{r_j}
within η of .031,.033,.035, respectively, with fixed 0<η<.0001
small enough that A(v)B(s−v)>0 near v=.023 for every allowed s=u_n.
These boxes are disjoint. Put

 S(h)=2 C₂ 1_{2|h} ∏_{ℓ|h, ℓ>2}(ℓ−1)/(ℓ−2),   h≠0,
 C₂=∏_{ℓ>2 prime}(1−1/(ℓ−1)²),
 S_n(h)=1_{gcd(h,n)=1} S(h) ∏_{r|n prime}(r−1)/(r−2),  S_n(0)=0.

The local factor at r|n counts the allowed q in q,nq+h; there is
one forbidden class for r∤h, and no allowed class for r|h.
Define M_n(U,V) exactly as Q_n, except sum over all positive integers p
and replace log p there by S_n(p−nq). The q sum is still over primes.
R_n=Q_n−M_n is an actual signed discrepancy, not an assumed error term.

Uniformly for n∈N(T), s=u_n, with c(s)=∫ v A(v)B(s−v)dv>0,

 √n M_n(A,B)=−c(s)+o(1),       √n M_n(B,A)=+c(s)+o(1).        (2)

Consequently (1) forces the direction as well as the size:

 Σ_{n∈N(T)} |√n[R_n(A,B)−R_n(B,A)]−2c(u_n)|² / n → 0.          (3)

The harmonic mass tends to ∏_j ∫_{I_j} dx/x >0 by prime Mertens,
where I_j are the three indicated boxes. Thus on any unbounded
sequence a fixed positive harmonic mass of moduli below the target
by a fixed margin would disprove strong AH. Equivalently AH entails
Σ |R_n(A,B)−R_n(B,A)|² → 4∫∫∫ c(x+y+z)² dx dy dz/(xyz)>0
over the three boxes. This proves a strictly positive necessary
discrepancy against the local model, not a contradiction on true primes.

## 3. Proof of (2), with repeated divisibility accounted for

For H>0 let J(H)=Σ_{h≠0} S(h)F(h/H). Then J(H)=−log⁺H+O(1).
Indeed expand the product using squarefree odd d with
g(d)=∏_{ℓ|d}1/(ℓ−2). For d≤H, Poisson gives
Σ_{k≠0}F(2dk/H)=−1+O((d/H)²), since ∫F=0. For d>H it is
O((H/d)²) by Schwartz decay. The needed
Σ_{d≤X}g(d)=(2C₂)^(−1)log X+O(1) follows by writing g=(1/n)*b:
the Euler factors of b are (1+z/(ℓ−2))(1−z/ℓ) for odd ℓ,
1−z/2 at 2, so Σ |b(d)|d^.25<∞ and Σ b(d)=1/(2C₂).
Dyadic summation controls both errors; H<1 follows by decay.

For each r|n put t_r=1/(r−2). At r the generating series for the
local weights of S is (1+t_r z)/(1−z). Removing multiples of r
multiplies by its inverse, with coefficients
b_r(0)=1, b_r(k)=−(1+t_r)(−t_r)^(k−1) for k≥1.
Therefore for log⁺H=O(L),

 Σ_{h≠0}S_n(h) F(h/H)=−Σ_{d|n} μ(d) log⁺(H/d)+O(1).            (4)

Indeed the exact convolution uses all integers supported on r|n;
its coefficient sequence differs from μ(d)1_{d|n} in ℓ¹ by
O(Σ_{r|n}1/r), also absorbing the prefactor in S_n. Multiply by
sup_{d≥1}|J(H/d)|≪1+L. Merely truncating multiples without this
step would not justify (4).

For q in the V support put H=nq/T and v=log H/L=s−(1−u_q).
Replacing p=nq+h by nq in the smooth prefactor and linearizing
T log(1+h/(nq)) to h/H yields

 √n M_n(U,V) = L^(−2) Σ_q (log q)/q V(1−u_q) U(v)
                Σ_{h≠0} S_n(h) F(h/H) + o(1).

To see uniformity, T^.02 < H < T^.08. On |h|≤HT^.01 each
prefactor after removing 1/(q√n) changes by O(T^(−.99)), and
the F argument by O(T^(−.98)); Σ_{0<|h|≤Y} S_n(h)≪Y by the
divisor expansion. Outside, the original compact p range and the
linearized tail both cost o(1) by arbitrary Schwartz decay, since
T|log(p/(nq))|≫T^.01 there. This works even across a support edge.

For v in support A all r have u_r>v, so the divisor sum in (4)
before the minus sign is Lv. For v in support B every singleton
and pair of factors has smaller exponent than v, but s>v. The sum
is L[v−(3v−s)+(3v−2s)]=L(v−s), of opposite sign.
Mertens summation against the smooth weights now proves (2).
With TWO factors both strictly between v and s−v, the corresponding
sum at s−v equals Lv, explaining why that choice gives zero difference.

## 4. Scope and source checks

The same Gram strategy is motivated by the compression viewpoint of
Alpöge–Furman https://arxiv.org/abs/2608.13637v2; their simplicity
theorem is not an AH contradiction. Checked local GitHub trees
anthropics/formal-math zeta23/Zeta23/MV.lean (bilinear separated
frequencies) and openai/math lean/OAI/NumberTheory/OrdinaryCorrelations/
HighTrace. Here direct Schwartz row sums suffice; no Lean theorem
from those projects is asserted to close the discrepancy.
The remaining task is to bound the true prime residual in (3) on
a positive-mass family. RH alone is not substituted for that estimate.


